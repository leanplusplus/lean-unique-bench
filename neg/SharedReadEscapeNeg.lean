/-
Copyright (c) 2026 Tengji Zhang (odysseus0/lean-model-checker-perf)
Modifications for leanplusplus/lean4 benchmark suite (issue #22).
Licensed under the Apache License, Version 2.0.

Negative test for `#21` (`@&` borrow escape diagnostic on `SharedRead.lean` pattern):
exact `export shared_read_step_owned` from `SharedRead.lean` forces `stepOwned` to take
an owned `ByteArray` parameter; calling it from an explicit `@& ByteArray` function
silently inserts hidden `inc`/`dec` in stock Lean (30-50x MT atomic RC cache-line bounce),
and capturing `@& ByteArray` into a closure/Task triggers `inc`/`lean_mark_mt`.
-/
import LnppCompat

@[inline] def mix (x : UInt64) : UInt64 :=
  let h := x * 0x9E3779B97F4A7C15
  h ^^^ (h >>> 29)

@[inline] def probe (t : @& ByteArray) (key : UInt64) : UInt64 :=
  let i := ((mix key).toUSize &&& ((t.usize >>> 3) - 1)) <<< 3
  if h : i.toNat + 8 ≤ t.size ∧ i.toNat + 8 ≤ 2 ^ 32 then
    LnppCompat.ugetUInt64LE t i h.1 h.2
  else 0

@[noinline, export shared_read_step_owned] def stepOwned (t : ByteArray) (acc i : UInt64) : UInt64 :=
  acc ^^^ probe t (i + acc)

/-- Explicit `@& ByteArray` escapes into owned callee `stepOwned`, inserting hidden `inc`/`dec`. -/
partial def loopBorrowEscapesToOwned (t : @& ByteArray) (acc i n : UInt64) : UInt64 :=
  if i == n then acc else loopBorrowEscapesToOwned t (stepOwned t acc i) (i + 1) n

/-- Explicit `@& ByteArray` escapes into a returned pair constructor. -/
@[noinline] def borrowEscapesToPair (t : @& ByteArray) : ByteArray × Nat :=
  (t, t.size)

/-- Explicit `@& ByteArray` captured into `Task.spawn` (triggers `lean_mark_mt` + `inc`/`dec`). -/
@[noinline] def borrowEscapesToTask (t : @& ByteArray) (iters : UInt64) : Task UInt64 :=
  Task.spawn (prio := .dedicated) fun _ => probe t iters
