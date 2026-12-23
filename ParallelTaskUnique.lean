/-
Copyright (c) 2026 Tengji Zhang (odysseus0/lean-model-checker-perf)
Modifications for leanplusplus/lean4 benchmark suite (issue #22).
Licensed under the Apache License, Version 2.0.

`#19` (`UniqueTask.spawn` + `UniqueTask.take`) version of `ParallelU64.lean`:
transfers `@*` sharded hash tables across dedicated tasks between BFS levels
WITHOUT `lean_mark_mt` — keeping `m_rc == 1` (single-threaded RC, zero copies)
across all levels and all `k = 1, 2, 4` threads (verified with `ByteArray.markLinear`
under `LEAN_ABORT_ON_NONLINEAR=1`!).
-/
import LnppCompat

structure PackedState where
  bits : UInt64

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

@[inline] def mix (x : UInt64) : UInt64 :=
  let h := x * 0x9E3779B97F4A7C15
  h ^^^ (h >>> 29)

theorem and_le (x m : USize) : (x &&& m).toNat ≤ m.toNat := by
  rw [USize.toNat_and]; exact Nat.and_le_right

structure UTbl where
  bytes : @* ByteArray
  mask : USize
  hsz : bytes.size = (mask.toNat + 1) * 8
  hcap : (mask.toNat + 1) * 8 ≤ 2 ^ 32

theorem off (bytes : ByteArray) (mask : USize)
    (hsz : bytes.size = (mask.toNat + 1) * 8) (hcap : (mask.toNat + 1) * 8 ≤ 2 ^ 32)
    (x : USize) : ((x &&& mask) <<< 3).toNat + 8 ≤ bytes.size := by
  have h1 := and_le x mask
  have hs : 2 ^ 32 ≤ USize.size := USize.le_size
  rw [LnppCompat.shiftLeft3_toNat _ (by omega)]
  omega

theorem off32 (mask : USize) (hcap : (mask.toNat + 1) * 8 ≤ 2 ^ 32)
    (x : USize) : ((x &&& mask) <<< 3).toNat + 8 ≤ 2 ^ 32 := by
  have h1 := and_le x mask
  have hs : 2 ^ 32 ≤ USize.size := USize.le_size
  rw [LnppCompat.shiftLeft3_toNat _ (by omega)]
  omega

def mkShard (cap : Nat) : @* UTbl :=
  let c := if 0 < cap ∧ cap * 8 ≤ 2 ^ 32 then cap else 1
  have hc : 0 < c ∧ c * 8 ≤ 2 ^ 32 := by
    dsimp [c]; split
    · assumption
    · exact ⟨by omega, by omega⟩
  have hlt : c - 1 < USize.size := by have := USize.le_size; omega
  let m : USize := USize.ofNat (c - 1)
  have hm : m.toNat + 1 = c := by
    have := USize.toNat_ofNat_of_lt' hlt; dsimp [m]; omega
  -- `markLinear` guarantees at runtime (with LEAN_ABORT_ON_NONLINEAR=1) that `bytes`
  -- NEVER becomes shared or MT-copied across `UniqueTask.spawn`/`UniqueTask.take`!
  let raw : @* ByteArray := (LnppCompat.zerosUnique (c * 8)).markLinear
  have hraw : raw.size = (m.toNat + 1) * 8 := by
    change ((LnppCompat.zerosUnique (c * 8)).markLinear).size = (m.toNat + 1) * 8
    rw [ByteArray.markLinear_eq, LnppCompat.zerosUnique_size, hm]
  ⟨raw, m, hraw, by rw [hm]; exact hc.2⟩

instance : Nonempty UTbl := ⟨mkShard 1⟩

partial def probeSlot (bytes : @& ByteArray) (mask : USize)
    (hsz : bytes.size = (mask.toNat + 1) * 8) (hcap : (mask.toNat + 1) * 8 ≤ 2 ^ 32)
    (key : UInt64) (i : USize) : USize :=
  let v := LnppCompat.ugetUInt64LE bytes ((i &&& mask) <<< 3) (off bytes mask hsz hcap i) (off32 mask hcap i)
  if v == 0 then i
  else if v == key then mask + 1
  else probeSlot bytes mask hsz hcap key ((i + 1) &&& mask)

structure InsertRes where
  table : @* UTbl
  fresh : Bool
  deriving Nonempty

@[inline] def insertUnique (table : @* UTbl) (s : PackedState) : @* InsertRes :=
  let ⟨bytes, mask, hsz, hcap⟩ := table
  let key := s.bits + 1
  let start := (mix s.bits).toUSize &&& mask
  let slot := probeSlot bytes mask hsz hcap key start
  if slot == mask + 1 then
    ⟨⟨bytes, mask, hsz, hcap⟩, false⟩
  else
    let bytes' := LnppCompat.usetUInt64LEUnique bytes ((slot &&& mask) <<< 3) key
      (off bytes mask hsz hcap slot) (off32 mask hcap slot)
    ⟨⟨bytes', mask, by rw [LnppCompat.size_usetUInt64LEUnique]; exact hsz, hcap⟩, true⟩

partial def conflict (n : UInt64) (s : PackedState) (i l k : UInt64) : Bool :=
  if k == n then false
  else if k != i && s.level k >= l then true
  else conflict n s i l (k + 1)

partial def critCount (n : UInt64) (s : PackedState) (i acc : UInt64) : UInt64 :=
  if i == n then acc else critCount n s (i + 1) (if s.pc i == 3 then acc + 1 else acc)

@[inline] def shardOf (k : Nat) (s : PackedState) : Nat := ((mix s.bits) >>> 40).toNat % k

structure Out where
  bufs : Array (Array PackedState)
  transitions : Nat
  viol : Nat

@[inline] def route (k : Nat) (t : PackedState) (o : Out) : Out :=
  let ⟨bufs, tr, v⟩ := o
  let j := shardOf k t
  ⟨bufs.modify j (·.push t), tr + 1, v⟩

partial def expand (k : Nat) (n : UInt64) (s : PackedState) (i : UInt64) (o : Out) : Out :=
  if i == n then o else
  let pc := s.pc i
  let o :=
    if pc == 0 then route k ((s.setLevel i 1).setPc i 1) o
    else if pc == 1 then
      let l := s.level i
      route k ((s.setVictim n l i).setPc i 2) o
    else if pc == 2 then
      let l := s.level i
      if conflict n s i l 0 && s.victim n l == i then o
      else if l == n - 1 then route k (s.setPc i 3) o
      else route k ((s.setLevel i (l + 1)).setPc i 1) o
    else route k ((s.setLevel i 0).setPc i 0) o
  expand k n s (i + 1) o

partial def expandSlice (k : Nat) (n : UInt64) (frontier : @& Array PackedState) (j hi : Nat) (o : Out) : Out :=
  if h : j < hi ∧ j < frontier.size then
    let s := frontier[j]
    let o := if critCount n s 0 0 > 1 then { o with viol := o.viol + 1 } else o
    expandSlice k n frontier (j + 1) hi (expand k n s 0 o)
  else o

def phase1 (k : Nat) (n : UInt64) (frontier : Array PackedState) (lo hi : Nat) : Out :=
  expandSlice k n frontier lo hi ⟨Array.replicate k #[], 0, 0⟩

structure Phase2Res where
  table : @* UTbl
  next : Array PackedState
  deriving Nonempty

partial def insertAllUnique (cands : @& Array PackedState) (i : Nat) (table : @* UTbl) (next : Array PackedState) : @* Phase2Res :=
  if h : i < cands.size then
    let s := cands[i]
    let ⟨bytes, mask, hsz, hcap⟩ := table
    let key := s.bits + 1
    let start := (mix s.bits).toUSize &&& mask
    let slot := probeSlot bytes mask hsz hcap key start
    if slot == mask + 1 then
      insertAllUnique cands (i + 1) ⟨bytes, mask, hsz, hcap⟩ next
    else
      let bytes' := LnppCompat.usetUInt64LEUnique bytes ((slot &&& mask) <<< 3) key
        (off bytes mask hsz hcap slot) (off32 mask hcap slot)
      insertAllUnique cands (i + 1) ⟨bytes', mask, by rw [LnppCompat.size_usetUInt64LEUnique]; exact hsz, hcap⟩ (next.push s)
  else ⟨table, next⟩

partial def phase2Loop (j : Nat) (outs : @& Array Out) (idx : Nat) (table : @* UTbl) (next : Array PackedState) : @* Phase2Res :=
  if h : idx < outs.size then
    let ⟨table', next'⟩ := insertAllUnique (outs[idx].bufs[j]!) 0 table next
    phase2Loop j outs (idx + 1) table' next'
  else ⟨table, next⟩

@[noinline] def phase2Unique (j : Nat) (outs : Array Out) (table : @* UTbl) : @* Phase2Res :=
  phase2Loop j outs 0 table #[]

def runPhase1Tasks (k : Nat) (n : UInt64) (frontier : Array PackedState) : Array Out :=
  let sz := frontier.size
  let slice := (sz + k - 1) / k
  let ts := (Array.range k).map fun i =>
    Task.spawn fun _ =>
      phase1 k n frontier (i * slice) (min sz ((i + 1) * slice))
  ts.map Task.get

partial def bfs1 (n : UInt64) (frontier : Array PackedState) (t0 : @* UTbl)
    (count transitions viol : Nat) : Nat × Nat × Nat :=
  if frontier.isEmpty then (count, transitions, viol) else
  let outs := runPhase1Tasks 1 n frontier
  let transitions := outs.foldl (· + ·.transitions) transitions
  let viol := outs.foldl (· + ·.viol) viol
  let u0 := UniqueTask.spawn t0 fun tbl => phase2Unique 0 outs tbl
  let ⟨t0', next0⟩ := u0.take
  bfs1 n next0 t0' (count + next0.size) transitions viol

structure Joined2 where
  t0 : @* UTbl
  t1 : @* UTbl
  next : Array PackedState
  deriving Nonempty

structure Joined4 where
  t0 : @* UTbl
  t1 : @* UTbl
  t2 : @* UTbl
  t3 : @* UTbl
  next : Array PackedState
  deriving Nonempty

@[noinline] def join2 (u0 u1 : @* UniqueTask (@* Phase2Res)) : @* Joined2 :=
  let ⟨t0', next0⟩ := u0.take
  let ⟨t1', next1⟩ := u1.take
  ⟨t0', t1', next0 ++ next1⟩

@[noinline] def join4 (u0 u1 u2 u3 : @* UniqueTask (@* Phase2Res)) : @* Joined4 :=
  let ⟨t0', next0⟩ := u0.take
  let ⟨t1', next1⟩ := u1.take
  let ⟨t2', next2⟩ := u2.take
  let ⟨t3', next3⟩ := u3.take
  ⟨t0', t1', t2', t3', next0 ++ next1 ++ next2 ++ next3⟩

partial def bfs2 (n : UInt64) (frontier : Array PackedState) (t0 t1 : @* UTbl)
    (count transitions viol : Nat) : Nat × Nat × Nat :=
  if frontier.isEmpty then (count, transitions, viol) else
  let outs := runPhase1Tasks 2 n frontier
  let transitions := outs.foldl (· + ·.transitions) transitions
  let viol := outs.foldl (· + ·.viol) viol
  let u0 := UniqueTask.spawn t0 fun tbl => phase2Unique 0 outs tbl
  let u1 := UniqueTask.spawn t1 fun tbl => phase2Unique 1 outs tbl
  let ⟨t0', t1', next⟩ := join2 u0 u1
  bfs2 n next t0' t1' (count + next.size) transitions viol

partial def bfs4 (n : UInt64) (frontier : Array PackedState) (t0 t1 t2 t3 : @* UTbl)
    (count transitions viol : Nat) : Nat × Nat × Nat :=
  if frontier.isEmpty then (count, transitions, viol) else
  let outs := runPhase1Tasks 4 n frontier
  let transitions := outs.foldl (· + ·.transitions) transitions
  let viol := outs.foldl (· + ·.viol) viol
  let u0 := UniqueTask.spawn t0 fun tbl => phase2Unique 0 outs tbl
  let u1 := UniqueTask.spawn t1 fun tbl => phase2Unique 1 outs tbl
  let u2 := UniqueTask.spawn t2 fun tbl => phase2Unique 2 outs tbl
  let u3 := UniqueTask.spawn t3 fun tbl => phase2Unique 3 outs tbl
  let ⟨t0', t1', t2', t3', next⟩ := join4 u0 u1 u2 u3
  bfs4 n next t0' t1' t2' t3' (count + next.size) transitions viol

@[noinline] def runUnique (n : UInt64) (capBits k : Nat) : IO (Nat × Nat × Nat × Nat) := do
  let shardCap := (1 <<< capBits) / k
  let shardBits := Nat.log2 shardCap
  let cap := 1 <<< shardBits
  let init : PackedState := ⟨0⟩
  let j0 := shardOf k init
  if k == 1 then
    let ⟨s0, _⟩ := insertUnique (mkShard cap) init
    let t0 ← IO.monoNanosNow
    let (c, tr, v) := bfs1 n #[init] s0 1 0 0
    let t1 ← IO.monoNanosNow
    return (c, tr, v, t1 - t0)
  else if k == 2 then
    let s0 := if j0 == 0 then (insertUnique (mkShard cap) init).table else mkShard cap
    let s1 := if j0 == 1 then (insertUnique (mkShard cap) init).table else mkShard cap
    let t0 ← IO.monoNanosNow
    let (c, tr, v) := bfs2 n #[init] s0 s1 1 0 0
    let t1 ← IO.monoNanosNow
    return (c, tr, v, t1 - t0)
  else
    let s0 := if j0 == 0 then (insertUnique (mkShard cap) init).table else mkShard cap
    let s1 := if j0 == 1 then (insertUnique (mkShard cap) init).table else mkShard cap
    let s2 := if j0 == 2 then (insertUnique (mkShard cap) init).table else mkShard cap
    let s3 := if j0 == 3 then (insertUnique (mkShard cap) init).table else mkShard cap
    let t0 ← IO.monoNanosNow
    let (c, tr, v) := bfs4 n #[init] s0 s1 s2 s3 1 0 0
    let t1 ← IO.monoNanosNow
    return (c, tr, v, t1 - t0)

def main (args : List String) : IO Unit := do
  let n := (args.headD "6").toNat!.toUInt64
  let capBits := (args.getD 1 "22").toNat!
  let k := (args.getD 2 "4").toNat!
  let (count, transitions, viol, elapsedNs) ← runUnique n capBits k
  let dt := elapsedNs.toFloat / 1e9
  IO.println s!"n={n} states={count} transitions={transitions} violations={viol} k={k} mode=unique_task time={dt}s ns_per_state={dt * 1e9 / count.toFloat}"
