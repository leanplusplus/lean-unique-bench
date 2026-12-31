/-
Copyright (c) 2026 Tengji Zhang (odysseus0/lean-model-checker-perf)
Modifications for leanplusplus/lean4 benchmark suite (v4.38.0-lnpp.4 zero-copy & unboxing).
Licensed under the Apache License, Version 2.0.

Idiomatic `v4.38.0-lnpp.4` counterpart to `PackedProvedInPlaceUnique.lean`:
replaces `mask + 1` / `mask + 2` sentinels and inner `partial def` helper loops (`probeU`,
`conflict`, `critCount`) with readable `while` + `let mut` loops and `Option (Bool × USize)`
returns lowered to `0` `lean_alloc_ctor` by `compiler.scalarizeLoops` + `compiler.unboxScalars`.
-/
import LnppCompat
import PackedLoopCompat

open LnppPLoop (PackedState hashState and_le offUsed offUsed_le offSlot offSlot32)

def probeUnboxed (k : PackedState) (data used : @& ByteArray) (mask : USize)
    (hsz : (mask.toNat + 1) * 8 ≤ data.size)
    (husz : mask.toNat + 1 ≤ used.size)
    (hcap : (mask.toNat + 1) * 8 ≤ 2 ^ 32)
    (start : USize) : Option (Bool × USize) := Id.run do
  let mut fuel : USize := mask + 1
  let mut i : USize := start
  while fuel > 0 do
    let j := i &&& mask
    if used.uget j (offUsed husz i) == 0 then
      return some (false, j)
    if LnppCompat.ugetUInt64LE data (j <<< 3) (offSlot hsz hcap (and_le i mask)) (offSlot32 hcap (and_le i mask)) == k.bits then
      return some (true, j)
    fuel := fuel - 1
    i := i + 1
  return none

def conflict (n : UInt64) (s : PackedState) (i l : UInt64) : Bool := Id.run do
  let mut k : UInt64 := 0
  while k < n do
    if k != i && s.level k >= l then
      return true
    k := k + 1
  return false

def critCount (n : UInt64) (s : PackedState) : UInt64 := Id.run do
  let mut i : UInt64 := 0
  let mut acc : UInt64 := 0
  while i < n do
    if s.pc i == 3 then
      acc := acc + 1
    i := i + 1
  return acc

structure Search where
  data : @* ByteArray
  used : @* ByteArray
  next : @* Array PackedState
  mask : USize
  tcount : USize
  count : UInt64
  transitions : UInt64
  hsz : (mask.toNat + 1) * 8 ≤ data.size
  husz : mask.toNat + 1 ≤ used.size
  hcap : (mask.toNat + 1) * 8 ≤ 2 ^ 32

def Search.empty (cap : Nat) : @* Search :=
  let c := if 0 < cap ∧ cap * 8 ≤ 2 ^ 32 then cap else 1
  have hc : 0 < c ∧ c * 8 ≤ 2 ^ 32 := by
    dsimp [c]; split
    · assumption
    · exact ⟨by omega, by omega⟩
  have hlt : c - 1 < USize.size := by
    have := USize.le_size; omega
  let mask : USize := USize.ofNat (c - 1)
  have hm : mask.toNat + 1 = c := by
    have := USize.toNat_ofNat_of_lt' hlt
    dsimp [mask]; omega
  { data := LnppCompat.zerosUnique (c * 8)
    used := LnppCompat.zerosUnique c
    next := Array.emptyWithCapacity 0
    mask
    tcount := 0
    count := 0
    transitions := 0
    hsz := by rw [LnppCompat.zerosUnique_size, hm]; exact Nat.le_refl _
    husz := by rw [LnppCompat.zerosUnique_size, hm]; exact Nat.le_refl _
    hcap := by rw [hm]; exact hc.2 }

instance : Nonempty Search := ⟨Search.empty 1⟩

@[inline] def visit (t : PackedState) (a : @* Search) : @* Search :=
  let ⟨data, used, next, mask, tcount, count, transitions, hsz0, husz0, hcap0⟩ := a
  match probeUnboxed t data used mask hsz0 husz0 hcap0 (hashState t).toUSize with
  | some (true, _) =>
    { data, used, next, mask, tcount, count, transitions := transitions + 1,
      hsz := hsz0, husz := husz0, hcap := hcap0 }
  | some (false, r) =>
    if hle : r ≤ mask then
      have hr : r.toNat ≤ mask.toNat := USize.le_iff_toNat_le.mp hle
      let data' := LnppCompat.usetUInt64LEUnique data (r <<< 3) t.bits (offSlot hsz0 hcap0 hr) (offSlot32 hcap0 hr)
      let used' := used.uset r 1 (offUsed_le husz0 hr)
      { data := data', used := used', next := next.push t, mask, tcount := tcount + 1,
        count := count + 1, transitions := transitions + 1,
        hsz := by rw [LnppCompat.size_usetUInt64LEUnique]; exact hsz0,
        husz := by rw [LnppCompat.size_uset_ba]; exact husz0,
        hcap := hcap0 }
    else
      { data, used, next, mask, tcount, count, transitions,
        hsz := hsz0, husz := husz0, hcap := hcap0 }
  | none =>
    { data, used, next, mask, tcount, count, transitions,
      hsz := hsz0, husz := husz0, hcap := hcap0 }

partial def expand (n : UInt64) (s : PackedState) (i : UInt64) (a : @* Search) : @* Search :=
  if i == n then a else
  let pc := s.pc i
  let a :=
    if pc == 0 then visit ((s.setLevel i 1).setPc i 1) a
    else if pc == 1 then
      let l := s.level i
      visit ((s.setVictim n l i).setPc i 2) a
    else if pc == 2 then
      let l := s.level i
      if conflict n s i l && s.victim n l == i then a
      else if l == n - 1 then visit (s.setPc i 3) a
      else visit ((s.setLevel i (l + 1)).setPc i 1) a
    else visit ((s.setLevel i 0).setPc i 0) a
  expand n s (i + 1) a

structure LevelRes where
  search : @* Search
  viol : UInt64
  deriving Nonempty

partial def level (n : UInt64) (frontier : @& Array PackedState) (j : Nat) (a : @* Search) (viol : UInt64) : @* LevelRes :=
  if h : j < frontier.size then
    let s := frontier[j]
    let viol := if critCount n s > 1 then viol + 1 else viol
    level n frontier (j + 1) (expand n s 0 a) viol
  else ⟨a, viol⟩

partial def bfs (n : UInt64) (frontier : Array PackedState) (a : @* Search) (viol : UInt64) : UInt64 × UInt64 × UInt64 :=
  if frontier.isEmpty then
    let ⟨_, _, _, _, _, count, transitions, _, _, _⟩ := a
    (count, transitions, viol)
  else
    let ⟨data, used, _oldNext, mask, tcount, count, transitions, hsz0, husz0, hcap0⟩ := a
    let ⟨a', viol'⟩ := level n frontier 0
      ⟨data, used, Array.emptyWithCapacity 1024, mask, tcount, count, transitions, hsz0, husz0, hcap0⟩ viol
    let ⟨data', used', next', mask', tcount', count', transitions', hsz1, husz1, hcap1⟩ := a'
    let frontier' : Array PackedState := next'
    bfs n frontier' ⟨data', used', Array.emptyWithCapacity 0, mask', tcount', count', transitions', hsz1, husz1, hcap1⟩ viol'

@[noinline] def runSearchIO (n : UInt64) (cap : Nat) : IO (UInt64 × UInt64 × UInt64 × Nat) := do
  let init : PackedState := ⟨0⟩
  let a0 := visit init (Search.empty cap)
  let ⟨data, used, _, mask, tcount, _, _, hsz0, husz0, hcap0⟩ := a0
  let t0 ← IO.monoNanosNow
  let (states, transitions, viol) := bfs n #[init]
    ⟨data, used, Array.emptyWithCapacity 0, mask, tcount, 1, 0, hsz0, husz0, hcap0⟩ 0
  let t1 ← IO.monoNanosNow
  return (states, transitions, viol, t1 - t0)

def main (args : List String) : IO Unit := do
  let n := (args.headD "6").toNat!.toUInt64
  let capBits := (args.getD 1 "22").toNat!
  let cap := 1 <<< capBits
  let (states, transitions, viol, elapsedNs) ← runSearchIO n cap
  let dt := elapsedNs.toFloat / 1e9
  IO.println s!"n={n} states={states} transitions={transitions} violations={viol} time={dt}s ns_per_state={dt * 1e9 / states.toNat.toFloat}"
