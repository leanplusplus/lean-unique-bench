/-
Copyright (c) 2026 Tengji Zhang (odysseus0/lean-model-checker-perf)
Modifications for leanplusplus/lean4 benchmark suite (issue #22).
Licensed under the Apache License, Version 2.0.

Pure-Lean bounds-proved 64-bit little-endian ByteArray accessors compatible with
leanplusplus/lean4 (v4.38.0-lnpp.2 and stage1 PR branches) using `ByteArray.uget`
and `ByteArray.uset` with zero runtime bounds checks.
-/

namespace LnppCompat

theorem size_uset_ba (a : ByteArray) (i : USize) (v : UInt8) (h : i.toNat < a.size) :
    (a.uset i v h).size = a.size := by
  cases a; simp [ByteArray.uset, ByteArray.size]

theorem shiftLeft3_toNat (x : USize) (hx : x.toNat * 8 < USize.size) :
    (x <<< 3).toNat = x.toNat * 8 := by
  rw [USize.toNat_shiftLeft]
  have hnb : System.Platform.numBits = 32 ∨ System.Platform.numBits = 64 := System.Platform.numBits_eq
  have hsz : USize.size = 2 ^ System.Platform.numBits := rfl
  have h3 : (3 : USize).toNat = 3 := by
    change (USize.ofNat 3).toNat = 3
    rw [USize.toNat_ofNat_of_lt' (by have := USize.le_size; omega)]
  have hmod : 3 % System.Platform.numBits = 3 := by rcases hnb with h | h <;> simp [h]
  rw [h3, hmod, Nat.shiftLeft_eq]
  have h23 : 2 ^ 3 = 8 := by decide
  rw [h23, ← hsz]
  exact Nat.mod_eq_of_lt hx

theorem uadd_lt {off : USize} {k : Nat} {sz : Nat}
    (hk : k < 8) (h : off.toNat + 8 ≤ sz) (h32 : off.toNat + 8 ≤ 2 ^ 32) :
    (off + USize.ofNat k).toNat < sz := by
  have hs : 2 ^ 32 ≤ USize.size := USize.le_size
  have hsz : USize.size = 2 ^ System.Platform.numBits := rfl
  have hk_lt : k < USize.size := by omega
  rw [USize.toNat_add, USize.toNat_ofNat_of_lt' hk_lt, ← hsz, Nat.mod_eq_of_lt (by omega)]
  omega

@[inline] def ugetUInt64LE (b : @& ByteArray) (off : USize)
    (h : off.toNat + 8 ≤ b.size) (h32 : off.toNat + 8 ≤ 2 ^ 32) : UInt64 :=
  let b0 := (b.uget off (by omega)).toUInt64
  let b1 := (b.uget (off + 1) (uadd_lt (k := 1) (by omega) h h32)).toUInt64
  let b2 := (b.uget (off + 2) (uadd_lt (k := 2) (by omega) h h32)).toUInt64
  let b3 := (b.uget (off + 3) (uadd_lt (k := 3) (by omega) h h32)).toUInt64
  let b4 := (b.uget (off + 4) (uadd_lt (k := 4) (by omega) h h32)).toUInt64
  let b5 := (b.uget (off + 5) (uadd_lt (k := 5) (by omega) h h32)).toUInt64
  let b6 := (b.uget (off + 6) (uadd_lt (k := 6) (by omega) h h32)).toUInt64
  let b7 := (b.uget (off + 7) (uadd_lt (k := 7) (by omega) h h32)).toUInt64
  b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24) |||
  (b4 <<< 32) ||| (b5 <<< 40) ||| (b6 <<< 48) ||| (b7 <<< 56)

@[inline] def usetUInt64LE (b : @*? ByteArray) (off : USize) (v : UInt64)
    (h : off.toNat + 8 ≤ b.size) (h32 : off.toNat + 8 ≤ 2 ^ 32) : @*? ByteArray :=
  let b0 := b.uset off v.toUInt8 (by omega)
  have h0 : off.toNat + 8 ≤ b0.size := by rw [size_uset_ba]; exact h
  let b1 := b0.uset (off + 1) (v >>> 8).toUInt8 (uadd_lt (k := 1) (by omega) h0 h32)
  have h1 : off.toNat + 8 ≤ b1.size := by rw [size_uset_ba]; exact h0
  let b2 := b1.uset (off + 2) (v >>> 16).toUInt8 (uadd_lt (k := 2) (by omega) h1 h32)
  have h2 : off.toNat + 8 ≤ b2.size := by rw [size_uset_ba]; exact h1
  let b3 := b2.uset (off + 3) (v >>> 24).toUInt8 (uadd_lt (k := 3) (by omega) h2 h32)
  have h3 : off.toNat + 8 ≤ b3.size := by rw [size_uset_ba]; exact h2
  let b4 := b3.uset (off + 4) (v >>> 32).toUInt8 (uadd_lt (k := 4) (by omega) h3 h32)
  have h4 : off.toNat + 8 ≤ b4.size := by rw [size_uset_ba]; exact h3
  let b5 := b4.uset (off + 5) (v >>> 40).toUInt8 (uadd_lt (k := 5) (by omega) h4 h32)
  have h5 : off.toNat + 8 ≤ b5.size := by rw [size_uset_ba]; exact h4
  let b6 := b5.uset (off + 6) (v >>> 48).toUInt8 (uadd_lt (k := 6) (by omega) h5 h32)
  have h6 : off.toNat + 8 ≤ b6.size := by rw [size_uset_ba]; exact h5
  b6.uset (off + 7) (v >>> 56).toUInt8 (uadd_lt (k := 7) (by omega) h6 h32)

theorem size_usetUInt64LE (b : ByteArray) (off : USize) (v : UInt64)
    (h : off.toNat + 8 ≤ b.size) (h32 : off.toNat + 8 ≤ 2 ^ 32) :
    (usetUInt64LE b off v h h32).size = b.size := by
  simp only [usetUInt64LE, size_uset_ba]

/-- Strictly unique `@*` variant for direct `@*` exclusivity elision benchmarking (`#18`). -/
@[inline] def usetUInt64LEUnique (b : @* ByteArray) (off : USize) (v : UInt64)
    (h : off.toNat + 8 ≤ b.size) (h32 : off.toNat + 8 ≤ 2 ^ 32) : @* ByteArray :=
  let b0 := b.uset off v.toUInt8 (by omega)
  have h0 : off.toNat + 8 ≤ b0.size := by rw [size_uset_ba]; exact h
  let b1 := b0.uset (off + 1) (v >>> 8).toUInt8 (uadd_lt (k := 1) (by omega) h0 h32)
  have h1 : off.toNat + 8 ≤ b1.size := by rw [size_uset_ba]; exact h0
  let b2 := b1.uset (off + 2) (v >>> 16).toUInt8 (uadd_lt (k := 2) (by omega) h1 h32)
  have h2 : off.toNat + 8 ≤ b2.size := by rw [size_uset_ba]; exact h1
  let b3 := b2.uset (off + 3) (v >>> 24).toUInt8 (uadd_lt (k := 3) (by omega) h2 h32)
  have h3 : off.toNat + 8 ≤ b3.size := by rw [size_uset_ba]; exact h2
  let b4 := b3.uset (off + 4) (v >>> 32).toUInt8 (uadd_lt (k := 4) (by omega) h3 h32)
  have h4 : off.toNat + 8 ≤ b4.size := by rw [size_uset_ba]; exact h3
  let b5 := b4.uset (off + 5) (v >>> 40).toUInt8 (uadd_lt (k := 5) (by omega) h4 h32)
  have h5 : off.toNat + 8 ≤ b5.size := by rw [size_uset_ba]; exact h4
  let b6 := b5.uset (off + 6) (v >>> 48).toUInt8 (uadd_lt (k := 6) (by omega) h5 h32)
  have h6 : off.toNat + 8 ≤ b6.size := by rw [size_uset_ba]; exact h5
  b6.uset (off + 7) (v >>> 56).toUInt8 (uadd_lt (k := 7) (by omega) h6 h32)

theorem size_usetUInt64LEUnique (b : ByteArray) (off : USize) (v : UInt64)
    (h : off.toNat + 8 ≤ b.size) (h32 : off.toNat + 8 ≤ 2 ^ 32) :
    (usetUInt64LEUnique b off v h h32).size = b.size := by
  simp only [usetUInt64LEUnique, size_uset_ba]

/-- `n` zero bytes, by doubling (matching `odysseus0/lean-model-checker-perf`). -/
def zeros (n : Nat) : ByteArray :=
  if n ≤ 1 then (if n = 0 then ByteArray.empty else ByteArray.empty.push 0)
  else
    let a := zeros (n / 2)
    let b := a ++ a
    if n % 2 = 1 then b.push 0 else b
termination_by n
decreasing_by omega

theorem zeros_size (n : Nat) : (zeros n).size = n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [zeros]
    split
    · split
      · rename_i h0; subst h0; rfl
      · rename_i h0
        have hn : n = 1 := by omega
        subst hn; simp
    · rename_i h
      have hs := ih (n / 2) (by omega)
      split <;> simp [hs] <;> omega

/-- Unique `@*` allocation of `n` zero bytes using linear `ByteArray.push`. -/
def zerosUniqueAux : Nat → @* ByteArray → @* ByteArray
  | 0, acc => acc
  | k + 1, acc => zerosUniqueAux k (acc.push 0)

theorem zerosUniqueAux_size (k : Nat) (acc : ByteArray) :
    (zerosUniqueAux k acc).size = acc.size + k := by
  induction k generalizing acc with
  | zero => simp [zerosUniqueAux]
  | succ k ih =>
    simp only [zerosUniqueAux, ih, ByteArray.size_push]
    omega

def zerosUnique (n : Nat) : @* ByteArray :=
  zerosUniqueAux n (ByteArray.emptyWithCapacity n)

theorem zerosUnique_size (n : Nat) : (zerosUnique n).size = n := by
  rw [zerosUnique, zerosUniqueAux_size]
  have h : (ByteArray.emptyWithCapacity n).size = 0 := rfl
  omega

end LnppCompat
