/-
Copyright (c) 2026 Tengji Zhang (odysseus0/lean-model-checker-perf)
Modifications for leanplusplus/lean4 benchmark suite (issue #22).
Licensed under the Apache License, Version 2.0.

Compile-time negative test for `#19`: using a transferred `@* ByteArray` on the
sender thread AFTER `Task.spawnUnique` / `UniqueTask.spawn` must be rejected at
compile time.
-/
import LnppCompat

def useAfterSpawnUnique (cap : Nat) : Nat :=
  let b : @* ByteArray := LnppCompat.zerosUnique cap
  let t := Task.spawnUnique (prio := .dedicated) b fun buf =>
    (buf.push 1).size
  -- BUG: sender thread still reads `b` after transferring `@*` ownership!
  t.get + b.size
