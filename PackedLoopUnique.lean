/-
Copyright (c) 2026 Tengji Zhang (odysseus0/lean-model-checker-perf)
Modifications for leanplusplus/lean4 benchmark suite (issue #22).
Licensed under the Apache License, Version 2.0.

`@*`-annotated flat open-addressing `ByteArray` table for compile-time uniqueness
checking and `#18` `lean_is_exclusive` elision.
-/
import LnppCompat
import PackedLoopCompat

namespace LnppPLoopUnique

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

partial def probeUUnique (k : PackedState) (data used : @& ByteArray) (mask : USize)
    (hsz : (mask.toNat + 1) * 8 ≤ data.size)
    (husz : mask.toNat + 1 ≤ used.size)
    (hcap : (mask.toNat + 1) * 8 ≤ 2 ^ 32)
    (fuel i : USize) : USize :=
  if fuel == 0 then mask + 2
  else
    let j := i &&& mask
    if used.uget j (offUsed husz i) == 0 then j
    else if LnppCompat.ugetUInt64LE data (j <<< 3) (offSlot hsz hcap (and_le i mask)) (offSlot32 hcap (and_le i mask)) == k.bits then mask + 1
    else probeUUnique k data used mask hsz husz hcap (fuel - 1) (i + 1)

structure InsertRes where
  table : @* Tbl
  status : UInt8 -- 0 = existing, 1 = inserted, 2 = full

def Tbl.insert (t : @* Tbl) (k : PackedState) : @* InsertRes :=
  let ⟨data, used, mask, count, hsz0, husz0, hcap0⟩ := t
  let r := probeUUnique k data used mask hsz0 husz0 hcap0 (mask + 1) (hashState k).toUSize
  if r == mask + 1 then
    ⟨⟨data, used, mask, count, hsz0, husz0, hcap0⟩, 0⟩
  else if hle : r ≤ mask then
    have hr : r.toNat ≤ mask.toNat := USize.le_iff_toNat_le.mp hle
    let data' := LnppCompat.usetUInt64LEUnique data (r <<< 3) k.bits (offSlot hsz0 hcap0 hr) (offSlot32 hcap0 hr)
    let used' := used.uset r 1 (offUsed_le husz0 hr)
    ⟨{ data := data', used := used', mask, count := count + 1,
       hsz := by rw [LnppCompat.size_usetUInt64LEUnique]; exact hsz0,
       husz := by rw [LnppCompat.size_uset_ba]; exact husz0,
       hcap := hcap0 }, 1⟩
  else
    ⟨⟨data, used, mask, count, hsz0, husz0, hcap0⟩, 2⟩

end LnppPLoopUnique
