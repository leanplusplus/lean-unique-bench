/-
Copyright (c) 2026 Alex Newman.
Licensed under the Apache License, Version 2.0.

`Init.Data.MutByteSlice` + linear `@* DmaBuf` in-place Ethernet/IPv4/UDP NAT44 packet header
rewrite benchmark (`v4.38.0-lnpp.4`).

Compares two packet-forwarding fast paths over a 64-slot × 64-byte ring:
- `copy` mode: pre-`lnpp.4` bounce-copy path extracting an RX `ByteArray`, building a rewritten
  64-byte TX `ByteArray` (MAC swap, WAN source IPv4 + UDP port rewrite, TTL decrement, incremental
  IPv4/UDP checksum update), and reading out the TX bytes.
- `dmabuf` mode: wraps the slot address as a compile-time linear `@* DmaBuf` (`0` heap allocs,
  bare `uint64_t`), borrows a `MutByteSlice` view via `DmaBuf.asSlice`, rewrites the Ethernet,
  IPv4, and UDP headers in place with `__builtin_bswap*` loads/stores, and transfers linear
  ownership to TX via `DmaBuf.intoPa`, returning unboxed `Option (UInt64 × UInt16)`.
-/
import Init.Data.MutByteSlice

namespace DmaPacketBench

@[extern c inline "(uint64_t)(uintptr_t)lean_sarray_cptr(#1)"]
opaque byteArrayDataAddr (b : @& ByteArray) : BaseIO UInt64

def pktLen : Nat := 64
def ringSlots : Nat := 64

/-- Builds one realistic 64-byte Ethernet + IPv4 + UDP packet template. -/
def templatePacket (slot : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 64
  -- 0..6: dst MAC (02:00:5e:10:00:01), 6..12: src MAC (02:11:22:33:44:slot)
  b := b.push 0x02 |>.push 0x00 |>.push 0x5E |>.push 0x10 |>.push 0x00 |>.push 0x01
  b := b.push 0x02 |>.push 0x11 |>.push 0x22 |>.push 0x33 |>.push 0x44 |>.push slot.toUInt8
  -- 12..14: EtherType IPv4 (0x0800)
  b := b.push 0x08 |>.push 0x00
  -- 14..34: IPv4 header (20 bytes)
  -- ver/ihl=0x45, dscp=0x00, totalLen=50 (0x0032), id=0x1234, flags/frag=0x4000
  b := b.push 0x45 |>.push 0x00 |>.push 0x00 |>.push 0x32
  b := b.push 0x12 |>.push 0x34 |>.push 0x40 |>.push 0x00
  -- ttl=64 (0x40), proto=UDP (17 = 0x11), hdrChecksum=0xA5B6
  b := b.push 0x40 |>.push 0x11 |>.push 0xA5 |>.push 0xB6
  -- srcIp = 10.0.0.(10 + slot)
  b := b.push 10 |>.push 0 |>.push 0 |>.push (10 + slot).toUInt8
  -- dstIp = 198.51.100.7
  b := b.push 198 |>.push 51 |>.push 100 |>.push 7
  -- 34..42: UDP header (srcPort = 12000 + slot, dstPort = 51820, len = 30, csum = 0x7C11)
  let sp := 12000 + slot
  b := b.push ((sp >>> 8).toUInt8) |>.push sp.toUInt8
  b := b.push 0xCA |>.push 0x6C
  b := b.push 0x00 |>.push 0x1E
  b := b.push 0x7C |>.push 0x11
  -- 42..64: 22-byte UDP payload
  for k in [:22] do
    b := b.push ((slot + k * 5 + 0x21).toUInt8)
  return b

def buildRingArena : ByteArray := Id.run do
  let mut arena := ByteArray.emptyWithCapacity (pktLen * ringSlots)
  for s in [:ringSlots] do
    arena := arena ++ templatePacket s
  return arena

@[inline] private def fold16 (x : UInt32) : UInt16 :=
  let m : UInt32 := 0xFFFF
  let s1 := (x &&& m) + (x >>> 16)
  let s2 := (s1 &&& m) + (s1 >>> 16)
  s2.toUInt16

@[inline] private def csumUpdate16 (oldCsum oldVal newVal : UInt16) : UInt16 :=
  let m : UInt32 := 0xFFFF
  let c := (~~~oldCsum).toUInt32 &&& m
  let o := (~~~oldVal).toUInt32 &&& m
  let n := newVal.toUInt32 &&& m
  ~~~(fold16 (c + o + n))

@[inline] private def csumUpdate32 (oldCsum : UInt16) (oldVal newVal : UInt32) : UInt16 :=
  let c1 := csumUpdate16 oldCsum (oldVal >>> 16).toUInt16 (newVal >>> 16).toUInt16
  csumUpdate16 c1 oldVal.toUInt16 newVal.toUInt16

@[inline] private def baGetU16BE (b : @& ByteArray) (o : Nat) : UInt16 :=
  (b[o]!.toUInt16 <<< 8) ||| b[o + 1]!.toUInt16

@[inline] private def baGetU32BE (b : @& ByteArray) (o : Nat) : UInt32 :=
  (b[o]!.toUInt32 <<< 24) ||| (b[o + 1]!.toUInt32 <<< 16) |||
  (b[o + 2]!.toUInt32 <<< 8) ||| b[o + 3]!.toUInt32

@[inline] private def baSetU16BE (b : ByteArray) (o : Nat) (v : UInt16) : ByteArray :=
  let b := b.set! o (v >>> 8).toUInt8
  b.set! (o + 1) v.toUInt8

@[inline] private def baSetU32BE (b : ByteArray) (o : Nat) (v : UInt32) : ByteArray :=
  let b := b.set! o (v >>> 24).toUInt8
  let b := b.set! (o + 1) (v >>> 16).toUInt8
  let b := b.set! (o + 2) (v >>> 8).toUInt8
  b.set! (o + 3) v.toUInt8

/-- Pre-`lnpp.4` allocating bounce-copy NAT44 rewrite: extracts RX `ByteArray`, clones and mutates
    header fields into a fresh TX `ByteArray`, and boxes `Option (ByteArray × UInt16)`. -/
@[noinline] def rewritePacketCopy (arena : @& ByteArray) (slotOff : Nat)
    (wanIp : UInt32) (natPort : UInt16) : Option (ByteArray × UInt16) :=
  let rx := arena.extract slotOff (slotOff + 64)
  let ethType := baGetU16BE rx 12
  let ttlProto := baGetU16BE rx 22
  let ttl := (ttlProto >>> 8).toUInt8
  let proto := ttlProto.toUInt8
  if ethType != 0x0800 || ttl ≤ 1 || proto != 17 then
    none
  else
    -- Copy byte-by-byte into fresh TX frame (mirroring pre-lnpp.4 `baCopy` in `Nat44.lean`)
    let tx := Id.run do
      let mut out := ByteArray.emptyWithCapacity 64
      for k in [:64] do
        out := out.push rx[k]!
      return out
    let newTtlProto : UInt16 := ((ttl - 1).toUInt16 <<< 8) ||| proto.toUInt16
    let oldIpCsum := baGetU16BE tx 24
    let oldSrcIp := baGetU32BE tx 26
    let ipCsum1 := csumUpdate16 oldIpCsum ttlProto newTtlProto
    let newIpCsum := csumUpdate32 ipCsum1 oldSrcIp wanIp
    let oldSrcPort := baGetU16BE tx 34
    let oldUdpCsum := baGetU16BE tx 40
    let udpCsum1 := csumUpdate32 oldUdpCsum oldSrcIp wanIp
    let newUdpCsum := csumUpdate16 udpCsum1 oldSrcPort natPort
    -- Rewrite WAN next-hop dst MAC (00:90:0b:AA:BB:CC) and router WAN src MAC (02:51:10:00:00:01)
    let tx := baSetU32BE tx 0 0x00900BAA
    let tx := baSetU16BE tx 4 0xBBCC
    let tx := baSetU32BE tx 6 0x02511000
    let tx := baSetU16BE tx 10 0x0001
    let tx := baSetU16BE tx 22 newTtlProto
    let tx := baSetU16BE tx 24 newIpCsum
    let tx := baSetU32BE tx 26 wanIp
    let tx := baSetU16BE tx 34 natPort
    let tx := baSetU16BE tx 40 newUdpCsum
    some (tx, newUdpCsum)

/-- Zero-copy `@* DmaBuf` + `MutByteSlice` in-place NAT44 rewrite:
    `0` `lean_alloc_ctor`, `0` packet copies, unboxed `Option (UInt64 × UInt16)` return. -/
@[noinline] def rewritePacketDma (rxBuf : @* DmaBuf) (wanIp : UInt32) (natPort : UInt16) :
    BaseIO (Option (UInt64 × UInt16)) := do
  let s := DmaBuf.asSlice rxBuf 64
  let ethType ← s.getU16BE 12
  let ttlProto ← s.getU16BE 22
  let ttl := (ttlProto >>> 8).toUInt8
  let proto := ttlProto.toUInt8
  if ethType != 0x0800 || ttl ≤ 1 || proto != 17 then
    let _ := DmaBuf.intoPa rxBuf
    return none
  else
    let newTtlProto : UInt16 := ((ttl - 1).toUInt16 <<< 8) ||| proto.toUInt16
    let oldIpCsum ← s.getU16BE 24
    let oldSrcIp ← s.getU32BE 26
    let ipCsum1 := csumUpdate16 oldIpCsum ttlProto newTtlProto
    let newIpCsum := csumUpdate32 ipCsum1 oldSrcIp wanIp
    let oldSrcPort ← s.getU16BE 34
    let oldUdpCsum ← s.getU16BE 40
    let udpCsum1 := csumUpdate32 oldUdpCsum oldSrcIp wanIp
    let newUdpCsum := csumUpdate16 udpCsum1 oldSrcPort natPort
    s.setU32BE 0 0x00900BAA
    s.setU16BE 4 0xBBCC
    s.setU32BE 6 0x02511000
    s.setU16BE 10 0x0001
    s.setU16BE 22 newTtlProto
    s.setU16BE 24 newIpCsum
    s.setU32BE 26 wanIp
    s.setU16BE 34 natPort
    s.setU16BE 40 newUdpCsum
    let txPa := DmaBuf.intoPa rxBuf
    return some (txPa, newUdpCsum)

/-- Resets TTL to 64 on the in-place DMA slot every wrap so all `iters` packets are translated. -/
@[inline] def refreshSlotTtl (slotPa : UInt64) : BaseIO Unit := do
  let s := MutByteSlice.fromRawAddr slotPa 64
  let tp ← s.getU16BE 22
  if (tp >>> 8) ≤ 2 then
    s.setU16BE 22 0x4011

@[noinline] def runCopyLoop (arena : @& ByteArray) (iters : USize) : UInt64 := Id.run do
  let mut i : USize := 0
  let mut acc : UInt64 := 0
  while i < iters do
    let slotOff := ((i &&& 63) <<< 6).toNat
    let wanIp : UInt32 := 0xCB007101 + (i &&& 15).toUInt32
    let natPort : UInt16 := (40000 : UInt16) + (i &&& 0x3FFF).toUInt16
    match rewritePacketCopy arena slotOff wanIp natPort with
    | none => pure ()
    | some (tx, csum) =>
      acc := (acc * 1315423911) ^^^ csum.toUInt64 ^^^ (baGetU32BE tx 26).toUInt64
    i := i + 1
  return acc

@[noinline] def runDmaLoop (basePa : UInt64) (iters : USize) : BaseIO UInt64 := do
  let mut i : USize := 0
  let mut acc : UInt64 := 0
  while i < iters do
    let slotPa := basePa + (((i &&& 63).toUInt64) <<< 6)
    refreshSlotTtl slotPa
    let wanIp : UInt32 := 0xCB007101 + (i &&& 15).toUInt32
    let natPort : UInt16 := (40000 : UInt16) + (i &&& 0x3FFF).toUInt16
    let rx ← DmaBuf.fromPa slotPa
    match ← rewritePacketDma rx wanIp natPort with
    | none => pure ()
    | some (txPa, csum) =>
      let txSlice := MutByteSlice.fromRawAddr txPa 64
      let outIp ← txSlice.getU32BE 26
      acc := (acc * 1315423911) ^^^ csum.toUInt64 ^^^ outIp.toUInt64
    i := i + 1
  return acc

/-- Byte-for-byte functional equivalence test between `rewritePacketCopy` and `rewritePacketDma`. -/
def verifyOnePacketEquiv : IO Unit := do
  let pktCopySrc := templatePacket 3
  let pktDmaBuf := ByteArray.copySlice pktCopySrc 0 ByteArray.empty 0 64 true
  let wanIp : UInt32 := 0xCB00712A
  let natPort : UInt16 := 49152
  let some (expectedTx, expectedCsum) := rewritePacketCopy pktCopySrc 0 wanIp natPort
    | throw (IO.userError "rewritePacketCopy unexpectedly dropped valid template packet")
  let pa ← byteArrayDataAddr pktDmaBuf
  let dma ← DmaBuf.fromPa pa
  let some (txPa, gotCsum) ← rewritePacketDma dma wanIp natPort
    | throw (IO.userError "rewritePacketDma unexpectedly dropped valid template packet")
  if txPa != pa || gotCsum != expectedCsum then
    throw (IO.userError s!"DmaPacketBench header mismatch: csum {gotCsum} vs {expectedCsum}")
  for k in [:64] do
    let got ← (MutByteSlice.fromRawAddr txPa 64).getU8 k.toUInt32
    let exp := expectedTx[k]!
    if got != exp then
      throw (IO.userError s!"DmaPacketBench byte[{k}] mismatch: got {got}, expected {exp}")
  -- Keep `pktDmaBuf` live past raw-address operations
  if pktDmaBuf.size != 64 then
    throw (IO.userError "unreachable size mismatch")

end DmaPacketBench

open DmaPacketBench in
def main (args : List String) : IO Unit := do
  let mode := args.headD "dmabuf"
  let itersNat := (args.getD 1 "5000000").toNat!
  let iters := itersNat.toUSize
  verifyOnePacketEquiv
  let arena := buildRingArena
  let t0 ← IO.monoNanosNow
  let res ←
    if mode == "copy" then
      pure (runCopyLoop arena iters)
    else
      let basePa ← byteArrayDataAddr arena
      let r ← runDmaLoop basePa iters
      -- Keep `arena` live across the entire `runDmaLoop` raw-address window
      pure (r ^^^ (arena.size.toUInt64 &&& 0))
  let t1 ← IO.monoNanosNow
  let dt := (t1 - t0).toFloat / 1e9
  IO.println s!"iters={itersNat} result={res} time={dt}s ns_per_iter={(t1 - t0).toFloat / itersNat.toFloat}"
