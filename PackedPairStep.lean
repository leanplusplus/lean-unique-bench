/-
Copyright (c) 2026 Tengji Zhang (odysseus0/lean-model-checker-perf)
Modifications for leanplusplus/lean4 benchmark suite (issue #22).
Licensed under the Apache License, Version 2.0.

Non-escaping 2-field `UInt64` struct (`Pair64`, matching `lean/Layout.lean`'s
`PackedStatePair` / `two_fields_boxed.txt`) and non-escaping `for`/`let mut`
accumulator loop microbenchmark for measuring `.stackLocal` SROA (`#20`).
-/

structure Pair64 where
  bits : UInt64
  victims : UInt64

@[noinline] def scorePair (p : @& Pair64) : UInt64 :=
  (p.bits * (0x9E3779B97F4A7C15 : UInt64)) ^^^ (p.victims >>> 17)

@[noinline] def stepPairNonEscaping (x y : UInt64) : UInt64 :=
  let p : Pair64 := ⟨x, y⟩
  let s1 := scorePair p
  let q : Pair64 := ⟨p.bits ^^^ s1, p.victims + s1⟩
  scorePair q + q.bits

@[noinline] def loopPairNonEscaping (n : UInt64) (seed : UInt64) : UInt64 := Id.run do
  let mut acc : UInt64 := seed
  let mut aux : UInt64 := seed ^^^ 0x517CC1B727220A95
  for i in [:n.toNat] do
    let p : Pair64 := ⟨acc + i.toUInt64, aux⟩
    let h := scorePair p
    acc := acc ^^^ h
    aux := aux + (h >>> 11)
  return acc ^^^ aux

def main (args : List String) : IO Unit := do
  let iters := (args.headD "5000000").toNat!.toUInt64
  let t0 ← IO.monoNanosNow
  let res := loopPairNonEscaping iters 1
  let t1 ← IO.monoNanosNow
  let dt := (t1 - t0).toFloat / 1e9
  IO.println s!"iters={iters} result={res} time={dt}s ns_per_iter={(t1 - t0).toFloat / iters.toFloat}"
