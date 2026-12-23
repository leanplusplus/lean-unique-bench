/-
Copyright (c) 2026 Tengji Zhang (odysseus0/lean-model-checker-perf)
Modifications for leanplusplus/lean4 benchmark suite (issue #22).
Licensed under the Apache License, Version 2.0.

Standalone reproduction of `steelman/Peterson/Packed.lean` (`tuple_loop_boxes.txt`):
`for _ in [:n]` with `let mut` counters that box into nested `Prod` tuples on every
iteration in stock Lean (and target `.stackLocal` loop-tuple elimination in `#20`).
-/

namespace TupleLoop

@[inline] def mix64 (x : UInt64) : UInt64 :=
  let x := (x ^^^ (x >>> 30)) * 0xbf58476d1ce4e5b9
  let x := (x ^^^ (x >>> 27)) * 0x94d049bb133111eb
  x ^^^ (x >>> 31)

structure FlatStateSet where
  slots : Array Nat
  count : Nat

namespace FlatStateSet

private def nextPow2 (n : Nat) : Nat :=
  let rec go (p : Nat) (fuel : Nat) : Nat :=
    match fuel with
    | 0 => p
    | fuel + 1 => if p >= n then p else go (p * 2) fuel
  go 16 64

def empty (minCap : Nat := 1024) : FlatStateSet :=
  let cap := nextPow2 minCap
  { slots := Array.replicate cap 0, count := 0 }

private def probeRehash (slots : Array Nat) (mask : USize) (encoded : Nat)
    (idx : USize) (fuel : Nat) : Array Nat :=
  match fuel with
  | 0 => slots
  | fuel + 1 =>
    if h : idx.toNat < slots.size then
      if slots.uget idx h == 0 then
        slots.uset idx encoded h
      else
        probeRehash slots mask encoded ((idx + 1) &&& mask) fuel
    else
      slots

private def rehash (oldSlots : Array Nat) (newCap : Nat) : Array Nat := Id.run do
  let mut newSlots := Array.replicate newCap 0
  let mask : USize := (newCap - 1).toUSize
  for entry in oldSlots do
    if entry != 0 then
      let state : UInt64 := (entry - 1).toUInt64
      let idx : USize := (mix64 state).toUSize &&& mask
      newSlots := probeRehash newSlots mask entry idx newCap
  return newSlots

private def probeInsert (slots : Array Nat) (mask : USize) (encoded : Nat)
    (idx : USize) (fuel : Nat) : Array Nat × Bool :=
  match fuel with
  | 0 => (slots, false)
  | fuel + 1 =>
    if h : idx.toNat < slots.size then
      let cur := slots.uget idx h
      if cur == 0 then
        (slots.uset idx encoded h, true)
      else if cur == encoded then
        (slots, false)
      else
        probeInsert slots mask encoded ((idx + 1) &&& mask) fuel
    else
      (slots, false)

@[inline] def insertNew (set : FlatStateSet) (state : UInt64) : FlatStateSet × Bool :=
  let ⟨slots, count⟩ := set
  let cap := slots.size
  let slots :=
    if (count + 1) * 2 > cap then
      rehash slots (cap * 2)
    else
      slots
  let cap := slots.size
  let mask : USize := (cap - 1).toUSize
  let encoded : Nat := state.toNat + 1
  let idx : USize := (mix64 state).toUSize &&& mask
  let (slots, inserted) := probeInsert slots mask encoded idx cap
  let count := if inserted then count + 1 else count
  (⟨slots, count⟩, inserted)

end FlatStateSet

structure CheckResult where
  n : Nat
  states : Nat
  transitions : Nat
  violations : Nat

structure PackedLayout where
  n : Nat
  nMinus1 : UInt64
  bitsPerVal : UInt64
  valMask : UInt64
  levelBase : UInt64
  victimBase : UInt64
  totalBits : Nat

namespace PackedLayout

def ofNat? (n : Nat) : Option PackedLayout :=
  if n < 2 then none
  else
    let b := Nat.log2 (n - 1) + 1
    let totalBits := 2 * n + 2 * b * n
    if totalBits <= 62 then
      let b64 := b.toUInt64
      some {
        n := n
        nMinus1 := (n - 1).toUInt64
        bitsPerVal := b64
        valMask := ((1 : UInt64) <<< b64) - 1
        levelBase := (2 * n).toUInt64
        victimBase := (2 * n + b * n).toUInt64
        totalBits := totalBits
      }
    else none

@[inline] private def setField (s shift mask val : UInt64) : UInt64 :=
  (s &&& ~~~(mask <<< shift)) ||| (val <<< shift)

@[inline] private def getVictim (layout : PackedLayout) (s l : UInt64) : UInt64 :=
  let shift := layout.victimBase + l * layout.bitsPerVal
  (s >>> shift) &&& layout.valMask

@[inline] private def setVictim (layout : PackedLayout) (s l v : UInt64) : UInt64 :=
  let shift := layout.victimBase + l * layout.bitsPerVal
  setField s shift layout.valMask v

def checkBFS (layout : PackedLayout) : CheckResult := Id.run do
  let n := layout.n
  let b := layout.bitsPerVal
  let valMask := layout.valMask
  let levelBase := layout.levelBase
  let nMinus1 := layout.nMinus1

  let initialCap := if n >= 6 then 1 <<< 20 else if n == 5 then 1 <<< 18 else 1 <<< 14
  let mut visited := FlatStateSet.empty initialCap
  let (v0, _) := visited.insertNew 0
  visited := v0

  let mut frontier : Array Nat := #[0]
  let mut nextFrontier : Array Nat := Array.mkEmpty 1024
  let mut transitions : Nat := 0
  let mut violations : Nat := 0

  while !frontier.isEmpty do
    for rawState in frontier do
      let s : UInt64 := rawState.toUInt64

      let mut maxLevel : UInt64 := 0
      let mut maxCount : UInt64 := 0
      let mut lvlShift : UInt64 := levelBase
      for _ in [:n] do
        let lvl := (s >>> lvlShift) &&& valMask
        if lvl > maxLevel then
          maxLevel := lvl
          maxCount := 1
        else if lvl == maxLevel then
          maxCount := maxCount + 1
        lvlShift := lvlShift + b

      let mut critCount : UInt64 := 0
      let mut pcShift : UInt64 := 0
      let mut i64 : UInt64 := 0
      lvlShift := levelBase

      for _ in [:n] do
        let pc := (s >>> pcShift) &&& 3
        let mut stepped := false
        let mut s' : UInt64 := 0

        if pc == 0 then
          s' := setField (setField s lvlShift valMask 1) pcShift 3 1
          stepped := true
        else if pc == 1 then
          let l := (s >>> lvlShift) &&& valMask
          s' := setField (layout.setVictim s l i64) pcShift 3 2
          stepped := true
        else if pc == 2 then
          let l := (s >>> lvlShift) &&& valMask
          let blocked :=
            layout.getVictim s l == i64 && (l < maxLevel || maxCount >= 2)
          if !blocked then
            if l == nMinus1 then
              s' := setField s pcShift 3 3
            else
              s' := setField (setField s lvlShift valMask (l + 1)) pcShift 3 1
            stepped := true
        else
          critCount := critCount + 1
          s' := setField (setField s lvlShift valMask 0) pcShift 3 0
          stepped := true

        if stepped then
          transitions := transitions + 1
          let (v', isNew) := visited.insertNew s'
          visited := v'
          if isNew then
            nextFrontier := nextFrontier.push s'.toNat

        pcShift := pcShift + 2
        lvlShift := lvlShift + b
        i64 := i64 + 1

      if critCount >= 2 then
        violations := violations + 1

    let recycled := frontier.shrink 0
    frontier := nextFrontier
    nextFrontier := recycled

  return {
    n := n
    states := visited.count
    transitions := transitions
    violations := violations
  }

end PackedLayout
end TupleLoop

def main (args : List String) : IO Unit := do
  let n := (args.headD "6").toNat!
  let some layout := TupleLoop.PackedLayout.ofNat? n
    | IO.println s!"unsupported n={n}"
  let t0 ← IO.monoNanosNow
  let res := layout.checkBFS
  let t1 ← IO.monoNanosNow
  let dt := (t1 - t0).toFloat / 1e9
  IO.println s!"n={res.n} states={res.states} transitions={res.transitions} violations={res.violations} time={dt}s ns_per_state={dt * 1e9 / res.states.toFloat}"
