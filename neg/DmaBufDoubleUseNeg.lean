/-
Compile-time negative control for `@* DmaBuf` linear ownership (`v4.38.0-lnpp.4`):
consuming a `@* DmaBuf` via `DmaBuf.intoPa` (handing ownership to a TX descriptor ring)
and then attempting to touch or re-enqueue the same `DmaBuf` MUST be rejected at compile time.
-/
import Init.Data.MutByteSlice

def doubleEnqueueDmaBug (pa : UInt64) : BaseIO (UInt64 × UInt64) := do
  let buf ← DmaBuf.fromPa pa
  let tx0 := DmaBuf.intoPa buf
  let tx1 := DmaBuf.intoPa buf
  return (tx0, tx1)
