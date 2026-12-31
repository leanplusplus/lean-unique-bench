/-
Copyright (c) 2026 Tengji Zhang (odysseus0/lean-model-checker-perf)
Modifications for leanplusplus/lean4 benchmark suite (v4.38.0-lnpp.4 zero-copy & unboxing).
Licensed under the Apache License, Version 2.0.

Idiomatic `v4.38.0-lnpp.4` counterpart to `PackedPairStep.lean`:
demonstrates `compiler.unboxScalars` returning pure-scalar structs (`Pair64`) in registers
(`_lean_ur_u64_u64`) combined with `compiler.scalarizeLoops` over fixed-width `UInt64`
`while` + `let mut` accumulators (`0` `lean_alloc_ctor` in `stepPairReturn___unbox` and
`loopPairScalar`, eliminating `Std.Legacy.Range` `Nat` boxing as well as `MProd` loop boxes).
-/

structure Pair64 where
  bits : UInt64
  victims : UInt64

@[noinline] def scorePair (p : @& Pair64) : UInt64 :=
  (p.bits * (0x9E3779B97F4A7C15 : UInt64)) ^^^ (p.victims >>> 17)

@[noinline] def stepPairReturn (x y : UInt64) : Pair64 :=
  let h := (x * (0x9E3779B97F4A7C15 : UInt64)) ^^^ (y >>> 17)
  { bits := x ^^^ h, victims := y + (h >>> 11) }

@[noinline] def loopPairScalar (n : UInt64) (seed : UInt64) : UInt64 := Id.run do
  let mut acc : UInt64 := seed
  let mut aux : UInt64 := seed ^^^ 0x517CC1B727220A95
  let mut i : UInt64 := 0
  while i < n do
    let next := stepPairReturn (acc + i) aux
    acc := acc ^^^ (next.bits ^^^ (acc + i))
    aux := next.victims
    i := i + 1
  return acc ^^^ aux

@[noinline] def loopPairForNat (n : UInt64) (seed : UInt64) : UInt64 := Id.run do
  let mut acc : UInt64 := seed
  let mut aux : UInt64 := seed ^^^ 0x517CC1B727220A95
  for i in [:n.toNat] do
    let p : Pair64 := ⟨acc + i.toUInt64, aux⟩
    let h := scorePair p
    acc := acc ^^^ h
    aux := aux + (h >>> 11)
  return acc ^^^ aux

def main (args : List String) : IO Unit := do
  let mode := args.headD "scalar"
  let iters := (args.getD 1 "5000000").toNat!.toUInt64
  let checkA := loopPairScalar 1024 1
  let checkB := loopPairForNat 1024 1
  if checkA != checkB then
    throw (IO.userError s!"checksum mismatch: scalar={checkA} vs for_nat={checkB}")
  let t0 ← IO.monoNanosNow
  let res :=
    if mode == "for_nat" then loopPairForNat iters 1
    else loopPairScalar iters 1
  let t1 ← IO.monoNanosNow
  let dt := (t1 - t0).toFloat / 1e9
  IO.println s!"iters={iters} result={res} time={dt}s ns_per_iter={(t1 - t0).toFloat / iters.toFloat}"
