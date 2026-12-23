/-
Copyright (c) 2026 Alex Newman (leanplusplus)
Licensed under the Apache License, Version 2.0.

Soundness regression check for `leanplusplus/lean4#25`:
`ExpandResetReuse.collectUniqueResets` must downgrade/invalidate a `@*` struct
binding passed to a non-lending `.fap` borrow (`retainBox`) before any subsequent
struct update (`{ p with ... }`), so the retained copy `a` is never mutated in place.
-/

structure PlainBox where
  x : Nat
  y : Nat
  deriving Repr, BEq

@[noinline] def mkBox (x y : Nat) : @* PlainBox :=
  ⟨x, y⟩

@[noinline] def retainBox (p : @& PlainBox) : PlainBox :=
  p

@[noinline] def sneakBoxReset (p : @* PlainBox) : PlainBox × PlainBox :=
  let a := retainBox p
  (a, { p with x := p.x + 10 })

def main : IO Unit := do
  let (a, b) := sneakBoxReset (mkBox 5 99)
  IO.println s!"pa=({a.x},{b.x}) py=({a.y},{b.y})"
  if a.x != 5 || b.x != 15 || a.y != 99 || b.y != 99 then
    IO.eprintln s!"FAIL: aliasing corruption detected: a={repr a}, b={repr b}"
    IO.Process.exit 1
