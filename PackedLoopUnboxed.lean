/-
Copyright (c) 2026 Tengji Zhang (odysseus0/lean-model-checker-perf)
Modifications for leanplusplus/lean4 benchmark suite (v4.38.0-lnpp.4 zero-copy & unboxing).
Licensed under the Apache License, Version 2.0.

Idiomatic `v4.38.0-lnpp.4` counterpart to `PackedLoopUnique.lean`:
replaces hand-rolled `partial def probeUUnique` and its in-band `mask + 1` / `mask + 2`
`USize` sentinels with a readable `while`/`let mut` loop returning `Option (Bool × USize)`.
Under `compiler.scalarizeLoops` + `compiler.unboxScalars`, `probeUnboxed___redArg___unbox`
lowers to a flat `goto _start` register loop returning `_lean_ur_u8_u8_usize` with
`0` `lean_alloc_ctor`.
-/
import LnppCompat
import PackedLoopCompat

namespace LnppPLoopUnboxed

open LnppPLoop

structure Tbl where
  data : @* ByteArray
  used : @* ByteArray
  mask : USize
  count : USize
  hsz : (mask.toNat + 1) * 8 ≤ data.size
  husz : mask.toNat + 1 ≤ used.size
  hcap : (mask.toNat + 1) * 8 ≤ 2 ^ 32

def Tbl.empty (cap : Nat) : @* Tbl :=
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
    mask
    count := 0
    hsz := by rw [LnppCompat.zerosUnique_size, hm]; exact Nat.le_refl _
    husz := by rw [LnppCompat.zerosUnique_size, hm]; exact Nat.le_refl _
    hcap := by rw [hm]; exact hc.2 }

instance : Nonempty Tbl := ⟨Tbl.empty 1⟩

/-- Probes for `k` without `mask + 1` / `mask + 2` sentinels:
    - `some (false, slot)` => empty slot `slot`
    - `some (true, slot)`  => existing key at `slot`
    - `none`               => table full -/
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

structure InsertRes where
  table : @* Tbl
  status : UInt8 -- 0 = existing, 1 = inserted, 2 = full

def Tbl.insert (t : @* Tbl) (k : PackedState) : @* InsertRes :=
  let ⟨data, used, mask, count, hsz0, husz0, hcap0⟩ := t
  match probeUnboxed k data used mask hsz0 husz0 hcap0 (hashState k).toUSize with
  | some (true, _) =>
    ⟨⟨data, used, mask, count, hsz0, husz0, hcap0⟩, 0⟩
  | some (false, r) =>
    if hle : r ≤ mask then
      have hr : r.toNat ≤ mask.toNat := USize.le_iff_toNat_le.mp hle
      let data' := LnppCompat.usetUInt64LEUnique data (r <<< 3) k.bits (offSlot hsz0 hcap0 hr) (offSlot32 hcap0 hr)
      let used' := used.uset r 1 (offUsed_le husz0 hr)
      ⟨{ data := data', used := used', mask, count := count + 1,
         hsz := by rw [LnppCompat.size_usetUInt64LEUnique]; exact hsz0,
         husz := by rw [LnppCompat.size_uset_ba]; exact husz0,
         hcap := hcap0 }, 1⟩
    else
      ⟨⟨data, used, mask, count, hsz0, husz0, hcap0⟩, 2⟩
  | none =>
    ⟨⟨data, used, mask, count, hsz0, husz0, hcap0⟩, 2⟩

end LnppPLoopUnboxed
