/-
Copyright (c) 2026 Tengji Zhang (odysseus0/lean-model-checker-perf)
Modifications for leanplusplus/lean4 benchmark suite (issue #22).
Licensed under the Apache License, Version 2.0.

Compile-time negative test: exact `PackedProvedShared.lean` stray-reference bug
annotated with `@*`. Must be REJECTED at compile time by leanplusplus/lean4's
uniqueness / ownership checker!
-/
import PackedLoopUnique

open LnppPLoop (PackedState)
open LnppPLoopUnique

structure SearchPlain where
  table : Tbl
  next : Array PackedState
  count : Nat
  transitions : Nat

instance : Inhabited SearchPlain := ⟨⟨Tbl.empty 1, #[], 0, 0⟩⟩

/-- Exact `PackedProvedShared.lean` bug: `a` is not destructured, so `a.table` is
    passed to `Tbl.insert (t : @* Tbl)` while `a` remains live across the call.
    Rejected at compile time by `@*`! -/
@[noinline] def visitSharedBug (t : PackedState) (a : SearchPlain) : SearchPlain :=
  let ⟨table, status⟩ := a.table.insert t
  if status == 1 then
    { table, next := a.next.push t, count := a.count + 1, transitions := a.transitions + 1 }
  else if status == 0 then
    { table, next := a.next, count := a.count, transitions := a.transitions + 1 }
  else
    panic! "table full"

structure SearchU where
  table : @* Tbl
  next : Array PackedState
  count : Nat
  transitions : Nat
  deriving Nonempty

instance : Inhabited SearchU := ⟨⟨Tbl.empty 1, #[], 0, 0⟩⟩

/-- Even if `SearchU` itself is `@*`, keeping a stray reference to `a` (e.g. passing
    `a` to `a.table.insert` while keeping `a.count` / `a` live across a `panic!`
    branch or secondary use) is rejected at compile time. -/
@[noinline] def visitSharedBugUnique (t : PackedState) (a : @* SearchU) : @* SearchU × Nat :=
  let ⟨table, status⟩ := a.table.insert t
  let res : @* SearchU :=
    if status == 1 then
      { table, next := a.next.push t, count := a.count + 1, transitions := a.transitions + 1 }
    else
      { table, next := a.next, count := a.count, transitions := a.transitions + 1 }
  (res, a.count)
