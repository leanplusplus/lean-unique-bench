/-
Copyright (c) 2026 Tengji Zhang (odysseus0/lean-model-checker-perf)
Modifications for leanplusplus/lean4 benchmark suite (issue #22).
Licensed under the Apache License, Version 2.0.

Direct `#19` microbenchmark comparing stock `Task.spawn` (calls `lean_mark_mt`, forcing
full-buffer copies on every hop) vs `UniqueTask.spawn` + `UniqueTask.take` (keeps
`m_rc == 1`, zero copies, verified via `ByteArray.markLinear` + `dbgTraceIfShared`).
-/
import LnppCompat

partial def hopsStock (rounds : Nat) (b : ByteArray) : ByteArray :=
  match rounds with
  | 0 => b
  | r + 1 =>
    let t := Task.spawn (prio := .dedicated) fun _ =>
      if h : 0 < b.size then b.uset 0 r.toUInt8 h else b
    hopsStock r t.get

partial def hopsUnique (rounds : Nat) (b : @* ByteArray) : @* ByteArray :=
  match rounds with
  | 0 => b
  | r + 1 =>
    let t := UniqueTask.spawn (prio := .dedicated) b fun buf =>
      let buf := dbgTraceIfShared "hopsUnique_in" buf
      let buf := if h : 0 < buf.size then buf.uset 0 r.toUInt8 h else buf
      dbgTraceIfShared "hopsUnique_out" buf
    hopsUnique r t.take

@[noinline] def runBench (mode : String) (capBytes rounds : Nat) : IO (UInt8 × Nat) := do
  if mode == "unique" then
    let b : @* ByteArray := (LnppCompat.zerosUnique capBytes).markLinear
    let t0 ← IO.monoNanosNow
    let b' := hopsUnique rounds b
    let t1 ← IO.monoNanosNow
    return (b'.get! 0, t1 - t0)
  else
    let b : ByteArray := LnppCompat.zeros capBytes
    let t0 ← IO.monoNanosNow
    let b' := hopsStock rounds b
    let t1 ← IO.monoNanosNow
    return (b'.get! 0, t1 - t0)

def main (args : List String) : IO Unit := do
  let mode := args.headD "unique"
  let capMB := (args.getD 1 "32").toNat!
  let rounds := (args.getD 2 "20").toNat!
  let (byte0, elapsedNs) ← runBench mode (capMB * 1024 * 1024) rounds
  let dt := elapsedNs.toFloat / 1e9
  IO.println s!"mode={mode} size_mb={capMB} rounds={rounds} byte0={byte0} time={dt}s ns_per_iter={elapsedNs.toFloat / rounds.toFloat}"
