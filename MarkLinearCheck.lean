/-
Copyright (c) 2026 Tengji Zhang (odysseus0/lean-model-checker-perf)
Modifications for leanplusplus/lean4 benchmark suite (issue #22).
Licensed under the Apache License, Version 2.0.

Verifies `ByteArray.markLinear` + `LEAN_ABORT_ON_NONLINEAR=1` runtime exclusivity trap
on in-place vs accidentally-shared `ByteArray` updates.
-/
import LnppCompat

@[noinline] def updateInPlace (b : ByteArray) : ByteArray :=
  if h : 0 < b.size then b.uset 0 42 h else b

@[noinline] def updateShared (b : ByteArray) : ByteArray × ByteArray :=
  if h : 0 < b.size then (b.uset 0 42 h, b) else (b, b)

def main (args : List String) : IO Unit := do
  let mode := args.headD "inplace"
  let b := (LnppCompat.zeros 64).markLinear
  if mode == "shared" then
    let (b1, b2) := updateShared b
    IO.println s!"shared ok b1[0]={b1.get! 0} b2[0]={b2.get! 0}"
  else
    let b1 := updateInPlace b
    IO.println s!"inplace ok b1[0]={b1.get! 0}"
