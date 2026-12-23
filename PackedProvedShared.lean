/-
Copyright (c) 2026 Tengji Zhang (odysseus0/lean-model-checker-perf)
Modifications for leanplusplus/lean4 benchmark suite (issue #22).
Licensed under the Apache License, Version 2.0.

Baseline reproduction of `lean/proved/PackedProvedShared.lean`:
stray record reference `a` across `a.table.insert t` causes rc=2 and full ByteArray
copies on every insert (the 8,500x silent-copy bug from odysseus0/lean-model-checker-perf).
-/
import PackedLoopCompat

open LnppPLoop

partial def conflict (n : UInt64) (s : PackedState) (i l k : UInt64) : Bool :=
  if k == n then false
  else if k != i && s.level k >= l then true
  else conflict n s i l (k + 1)

partial def critCount (n : UInt64) (s : PackedState) (i acc : UInt64) : UInt64 :=
  if i == n then acc else critCount n s (i + 1) (if s.pc i == 3 then acc + 1 else acc)

structure Search where
  table : Tbl
  next : Array PackedState
  count : Nat
  transitions : Nat
  deriving Inhabited

@[inline] def visit (t : PackedState) (a : Search) : Search :=
  match a.table.insert t with
  | some (table, true) =>
    { table, next := a.next.push t, count := a.count + 1, transitions := a.transitions + 1 }
  | some (table, false) =>
    { table, next := a.next, count := a.count, transitions := a.transitions + 1 }
  | none => panic! "table full"

partial def expand (n : UInt64) (s : PackedState) (i : UInt64) (a : Search) : Search :=
  if i == n then a else
  let pc := s.pc i
  let a :=
    if pc == 0 then visit ((s.setLevel i 1).setPc i 1) a
    else if pc == 1 then
      let l := s.level i
      visit ((s.setVictim n l i).setPc i 2) a
    else if pc == 2 then
      let l := s.level i
      if conflict n s i l 0 && s.victim n l == i then a
      else if l == n - 1 then visit (s.setPc i 3) a
      else visit ((s.setLevel i (l + 1)).setPc i 1) a
    else visit ((s.setLevel i 0).setPc i 0) a
  expand n s (i + 1) a

partial def level (n : UInt64) (frontier : Array PackedState) (j : Nat) (a : Search) (viol : Nat) : Search × Nat :=
  if h : j < frontier.size then
    let s := frontier[j]
    let viol := if critCount n s 0 0 > 1 then viol + 1 else viol
    level n frontier (j + 1) (expand n s 0 a) viol
  else (a, viol)

partial def bfs (n : UInt64) (frontier : Array PackedState) (a : Search) (viol : Nat) : Search × Nat :=
  if frontier.isEmpty then (a, viol) else
  let (a, viol) := level n frontier 0 { a with next := #[] } viol
  bfs n a.next a viol

def main (args : List String) : IO Unit := do
  let n := (args.headD "4").toNat!.toUInt64
  let capBits := (args.getD 1 "20").toNat!
  let cap := 1 <<< capBits
  let init : PackedState := ⟨0⟩
  let table := (Tbl.empty cap).insert init |>.get!.1
  let t0 ← IO.monoNanosNow
  let (a, viol) := bfs n #[init] { table, next := #[], count := 1, transitions := 0 } 0
  let t1 ← IO.monoNanosNow
  let dt := (t1 - t0).toFloat / 1e9
  IO.println s!"n={n} states={a.count} transitions={a.transitions} violations={viol} time={dt}s ns_per_state={dt * 1e9 / a.count.toFloat}"
