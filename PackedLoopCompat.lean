/-
Copyright (c) 2026 Tengji Zhang (odysseus0/lean-model-checker-perf)
Modifications for leanplusplus/lean4 benchmark suite (issue #22).
Licensed under the Apache License, Version 2.0.

Flat open-addressing `ByteArray` table adapted from `lean/proved/PackedLoop.lean`.
-/
import LnppCompat

namespace LnppPLoop

structure PackedState where
  bits : UInt64
  deriving BEq, DecidableEq, Inhabited

@[inline] def PackedState.pc (s : PackedState) (i : UInt64) : UInt64 := (s.bits >>> (5 * i)) &&& 3
@[inline] def PackedState.level (s : PackedState) (i : UInt64) : UInt64 := (s.bits >>> (5 * i + 2)) &&& 7
@[inline] def PackedState.victim (s : PackedState) (n l : UInt64) : UInt64 := (s.bits >>> (5 * n + 3 * (l - 1))) &&& 7
@[inline] def PackedState.setPc (s : PackedState) (i v : UInt64) : PackedState :=
  ⟨(s.bits &&& ~~~(3 <<< (5 * i))) ||| (v <<< (5 * i))⟩
@[inline] def PackedState.setLevel (s : PackedState) (i v : UInt64) : PackedState :=
  ⟨(s.bits &&& ~~~(7 <<< (5 * i + 2))) ||| (v <<< (5 * i + 2))⟩
@[inline] def PackedState.setVictim (s : PackedState) (n l v : UInt64) : PackedState :=
  let sh := 5 * n + 3 * (l - 1)
  ⟨(s.bits &&& ~~~(7 <<< sh)) ||| (v <<< sh)⟩

@[inline] def hstep (h w : UInt64) : UInt64 :=
  let h := (h ^^^ w) * 0x9E3779B97F4A7C15
  h ^^^ (h >>> 29)

@[inline] def hfin (h : UInt64) : UInt64 :=
  let h := (h ^^^ (h >>> 32)) * 0xBF58476D1CE4E5B9
  h ^^^ (h >>> 29)

@[inline] def hashState (k : PackedState) : UInt64 :=
  hfin (hstep 0xcbf29ce484222325 k.bits)

theorem and_le (x m : USize) : (x &&& m).toNat ≤ m.toNat := by
  rw [USize.toNat_and]; exact Nat.and_le_right

theorem offUsed {u : ByteArray} {m : USize} (husz : m.toNat + 1 ≤ u.size) (x : USize) :
    (x &&& m).toNat < u.size := by
  have h1 := and_le x m; omega

theorem offUsed_le {u : ByteArray} {m : USize} (husz : m.toNat + 1 ≤ u.size) {j : USize}
    (hj : j.toNat ≤ m.toNat) : j.toNat < u.size := by
  omega

theorem offSlot {b : ByteArray} {m : USize}
    (hsz : (m.toNat + 1) * 8 ≤ b.size)
    (hcap : (m.toNat + 1) * 8 ≤ 2 ^ 32)
    {j : USize} (hj : j.toNat ≤ m.toNat) :
    (j <<< 3).toNat + 8 ≤ b.size := by
  have hs := USize.le_size
  rw [LnppCompat.shiftLeft3_toNat j (by omega)]
  omega

theorem offSlot32 {m : USize}
    (hcap : (m.toNat + 1) * 8 ≤ 2 ^ 32)
    {j : USize} (hj : j.toNat ≤ m.toNat) :
    (j <<< 3).toNat + 8 ≤ 2 ^ 32 := by
  have hs := USize.le_size
  rw [LnppCompat.shiftLeft3_toNat j (by omega)]
  omega

theorem usize_sub_one_toNat_lt {f : USize} (h : (f == 0) = false) : (f - 1).toNat < f.toNat := by
  have hne : f ≠ 0 := by intro heq; subst heq; simp at h
  have hpos : 0 < f.toNat := Nat.pos_of_ne_zero (fun h0 => hne (USize.toNat_inj.mp h0))
  have h1 : (1 : USize) ≤ f := USize.le_iff_toNat_le.mpr (by simp; omega)
  rw [USize.toNat_sub_of_le f 1 h1]
  simp; omega

structure Tbl where
  data : ByteArray
  used : ByteArray
  mask : USize
  count : USize
  hsz : (mask.toNat + 1) * 8 ≤ data.size
  husz : mask.toNat + 1 ≤ used.size
  hcap : (mask.toNat + 1) * 8 ≤ 2 ^ 32

def Tbl.empty (cap : Nat) : Tbl :=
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
  { data := LnppCompat.zeros (c * 8)
    used := LnppCompat.zeros c
    mask
    count := 0
    hsz := by rw [LnppCompat.zeros_size, hm]; exact Nat.le_refl _
    husz := by rw [LnppCompat.zeros_size, hm]; exact Nat.le_refl _
    hcap := by rw [hm]; exact hc.2 }

instance : Inhabited Tbl := ⟨Tbl.empty 1⟩

def probeU (k : PackedState) (data used : @& ByteArray) (mask : USize)
    (hsz : (mask.toNat + 1) * 8 ≤ data.size)
    (husz : mask.toNat + 1 ≤ used.size)
    (hcap : (mask.toNat + 1) * 8 ≤ 2 ^ 32)
    (fuel i : USize) : USize :=
  if h : fuel == 0 then mask + 2
  else
    let j := i &&& mask
    if used.uget j (offUsed husz i) == 0 then j
    else if LnppCompat.ugetUInt64LE data (j <<< 3) (offSlot hsz hcap (and_le i mask)) (offSlot32 hcap (and_le i mask)) == k.bits then mask + 1
    else probeU k data used mask hsz husz hcap (fuel - 1) (i + 1)
termination_by fuel.toNat
decreasing_by exact usize_sub_one_toNat_lt (by simpa using h)

@[noinline] def Tbl.growStub (t : Tbl) : Option Tbl :=
  some t

@[inline] def Tbl.place (t : Tbl) (k : PackedState) : Option (Tbl × Bool) :=
  let r := probeU k t.data t.used t.mask t.hsz t.husz t.hcap (t.mask + 1) (hashState k).toUSize
  if r == t.mask + 1 then some (t, false)
  else if hle : r ≤ t.mask then
    let ⟨data, used, mask, count, hsz0, husz0, hcap0⟩ := t
    have hr : r.toNat ≤ mask.toNat := USize.le_iff_toNat_le.mp hle
    let data' := LnppCompat.usetUInt64LE data (r <<< 3) k.bits (offSlot hsz0 hcap0 hr) (offSlot32 hcap0 hr)
    let used' := used.uset r 1 (offUsed_le husz0 hr)
    some ({ data := data', used := used', mask, count := count + 1,
            hsz := by rw [LnppCompat.size_usetUInt64LE]; exact hsz0,
            husz := by rw [LnppCompat.size_uset_ba]; exact husz0,
            hcap := hcap0 }, true)
  else none

@[inline] def Tbl.insert (t : Tbl) (k : PackedState) : Option (Tbl × Bool) :=
  if t.count ≥ (t.mask + 1) >>> 1 then
    match Tbl.growStub t with
    | none => none
    | some t' => Tbl.place t' k
  else Tbl.place t k

end LnppPLoop
