/-
Copyright (c) 2026 Alex Newman.
Licensed under the Apache License, Version 2.0.

`Init.Data.ByteSpan` vs `ByteArray.extract` zero-copy wire-frame parser benchmark (`v4.38.0-lnpp.4`).

Parses a 1 MiB buffer of `16,384` 64-byte framed wire records across `rounds` passes:
- `extract` mode: pre-`lnpp.4` cursor idiom slicing each 64B frame and payload sub-slice via
  `ByteArray.extract` (allocating + copying 2 transient `ByteArray`s per record).
- `span` mode: borrowed `(@& ByteArray)` + `ByteSpan` (`take?`, `readU32BE?`, `readU16BE?`,
  `readU64LE?`, `slice`, `getU32LE`, `eqBytes`) unboxed by `compiler.unboxScalars` and
  scalarized by `compiler.scalarizeLoops` (`0` `lean_alloc_ctor`, `0` `ByteArray` copies).
-/
import Init.Data.ByteSpan

namespace ByteSpanBench

def frameSize : Nat := 64
def framesPerBuf : Nat := 16384
def magicTag : UInt32 := 0x564F5543 -- "VOUC"

def expectedTag : ByteArray :=
  ByteArray.mk #[0x4F, 0x4B, 0x30, 0x31] -- "OK01"

def buildWireBuffer : ByteArray := Id.run do
  let total := frameSize * framesPerBuf
  let mut b := ByteArray.emptyWithCapacity total
  for idx in [:framesPerBuf] do
    let plen : Nat := 16 + (idx % 25) -- 16..40 bytes inside 40B payload window
    let seq : UInt64 := idx.toUInt64 * 0x9E3779B97F4A7C15 + 1
    let ts : UInt64 := 1700000000 + idx.toUInt64
    -- 0..4: magic BE ("VOUC")
    b := b.push ((magicTag >>> 24).toUInt8)
    b := b.push ((magicTag >>> 16).toUInt8)
    b := b.push ((magicTag >>> 8).toUInt8)
    b := b.push magicTag.toUInt8
    -- 4..6: version/flags BE (0x0102)
    b := b.push 0x01
    b := b.push 0x02
    -- 6..8: payload len BE
    b := b.push ((plen >>> 8).toUInt8)
    b := b.push plen.toUInt8
    -- 8..16: seq LE
    for sh in [:8] do
      b := b.push ((seq >>> (sh * 8).toUInt64).toUInt8)
    -- 16..24: ts LE
    for sh in [:8] do
      b := b.push ((ts >>> (sh * 8).toUInt64).toUInt8)
    -- 24..28: "OK01" tag
    b := b.push 0x4F |>.push 0x4B |>.push 0x30 |>.push 0x31
    -- 28..64: deterministic payload bytes (36 bytes)
    for k in [:36] do
      b := b.push ((idx + k * 7 + 3).toUInt8)
  return b

@[inline] private def rdU16BE (b : @& ByteArray) (o : Nat) : UInt16 :=
  (b[o]!.toUInt16 <<< 8) ||| b[o + 1]!.toUInt16

@[inline] private def rdU32BE (b : @& ByteArray) (o : Nat) : UInt32 :=
  (b[o]!.toUInt32 <<< 24) ||| (b[o + 1]!.toUInt32 <<< 16) |||
  (b[o + 2]!.toUInt32 <<< 8) ||| b[o + 3]!.toUInt32

@[inline] private def rdU32LE (b : @& ByteArray) (o : Nat) : UInt32 :=
  b[o]!.toUInt32 ||| (b[o + 1]!.toUInt32 <<< 8) |||
  (b[o + 2]!.toUInt32 <<< 16) ||| (b[o + 3]!.toUInt32 <<< 24)

@[inline] private def rdU64LE (b : @& ByteArray) (o : Nat) : UInt64 :=
  (rdU32LE b o).toUInt64 ||| ((rdU32LE b (o + 4)).toUInt64 <<< 32)

/-- Baseline parser using `ByteArray.extract` per frame + payload sub-slice. -/
@[noinline] def parseFramesExtract (buf : @& ByteArray) (tag : @& ByteArray) : UInt64 := Id.run do
  let mut pos : Nat := 0
  let mut acc : UInt64 := 0
  while pos + 64 ≤ buf.size do
    let frame := buf.extract pos (pos + 64)
    pos := pos + 64
    let magic := rdU32BE frame 0
    let ver := rdU16BE frame 4
    let plen := (rdU16BE frame 6).toNat
    let seq := rdU64LE frame 8
    let ts := rdU64LE frame 16
    if magic == magicTag && ver == 0x0102 && plen ≥ 8 && plen ≤ 40 then
      let payload := frame.extract 24 (24 + plen)
      let pTag := payload.extract 0 4
      if pTag == tag then
        let tailWord := rdU32LE payload (plen - 4)
        acc := (acc ^^^ seq) + ts + tailWord.toUInt64
  return acc

/-- Zero-copy `ByteSpan` parser: `0` `ByteArray.extract` copies and `0` `lean_alloc_ctor`. -/
@[noinline] def parseFramesByteSpan (buf : @& ByteArray) (tag : @& ByteArray) : UInt64 := Id.run do
  let whole := ByteSpan.whole buf
  let tagSpan := ByteSpan.whole tag
  let n := whole.size
  let mut pos : USize := 0
  let mut acc : UInt64 := 0
  while pos + 64 ≤ n do
    let frame := whole.slice pos 64
    pos := pos + 64
    match ByteSpan.readU32BEAt? buf frame 0 with
    | none => break
    | some (magic, o1) =>
      match ByteSpan.readU16BEAt? buf frame o1 with
      | none => break
      | some (ver, o2) =>
        match ByteSpan.readU16BEAt? buf frame o2 with
        | none => break
        | some (plen16, o3) =>
          match ByteSpan.readU64LEAt? buf frame o3 with
          | none => break
          | some (seq, o4) =>
            match ByteSpan.readU64LEAt? buf frame o4 with
            | none => break
            | some (ts, o5) =>
              let plen : USize := plen16.toUSize
              if magic == magicTag && ver == 0x0102 && plen ≥ 8 && plen ≤ 40 then
                let payload := frame.slice o5 plen
                let pTag := payload.take 4
                if ByteSpan.eqBytes buf pTag tag tagSpan then
                  let tailWord := ByteSpan.getU32LE buf payload (plen - 4)
                  acc := (acc ^^^ seq) + ts + tailWord.toUInt64
  return acc

@[noinline] def runExtractRounds (buf tag : @& ByteArray) (rounds : USize) : UInt64 := Id.run do
  let mut r : USize := 0
  let mut total : UInt64 := 0
  while r < rounds do
    total := total ^^^ (parseFramesExtract buf tag + r.toUInt64)
    r := r + 1
  return total

@[noinline] def runSpanRounds (buf tag : @& ByteArray) (rounds : USize) : UInt64 := Id.run do
  let mut r : USize := 0
  let mut total : UInt64 := 0
  while r < rounds do
    total := total ^^^ (parseFramesByteSpan buf tag + r.toUInt64)
    r := r + 1
  return total

end ByteSpanBench

open ByteSpanBench in
def main (args : List String) : IO Unit := do
  let mode := args.headD "span"
  let roundsNat := (args.getD 1 "300").toNat!
  let rounds := roundsNat.toUSize
  let buf := buildWireBuffer
  let tag := expectedTag
  let cExt := parseFramesExtract buf tag
  let cSpn := parseFramesByteSpan buf tag
  if cExt != cSpn then
    throw (IO.userError s!"ByteSpanBench mismatch: extract={cExt} vs span={cSpn}")
  let totalFrames := framesPerBuf * roundsNat
  let t0 ← IO.monoNanosNow
  let res :=
    if mode == "extract" then runExtractRounds buf tag rounds
    else runSpanRounds buf tag rounds
  let t1 ← IO.monoNanosNow
  let dt := (t1 - t0).toFloat / 1e9
  IO.println s!"iters={totalFrames} rounds={roundsNat} result={res} time={dt}s ns_per_iter={(t1 - t0).toFloat / totalFrames.toFloat}"
