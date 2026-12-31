# `leanplusplus/lean4#22` Benchmark Report (`odysseus0/lean-model-checker-perf`)

Attribution: Derived from [`odysseus0/lean-model-checker-perf`](https://github.com/odysseus0/lean-model-checker-perf) (Copyright Tengji Zhang, Apache-2.0). All extensions preserve Apache-2.0 licensing (see [LICENSE](LICENSE) and [NOTICE](NOTICE)).

## Hardware & Toolchains

- **Hardware (`sysctl`):** `Apple M5 Max`, 18 physical/logical CPUs (`hw.perflevel0`: 6 `Super`, `hw.perflevel1`: 12 `Performance`), `hw.memsize = 137438953472` (128 GiB), macOS `27.3.1` (Build `26C91`).
- **Baseline:** `leanplusplus/lean4:v4.38.0-lnpp.2` (`Lean version 4.38.0-lnpp.2, arm64-apple-darwin24.6.0, commit 18178a9bec181778a94853331aa30a1fca6712af, Release`, `-O3 -DNDEBUG`).
- **PR C (`#18` + `#20`):** branch `perf/elide-exclusive-and-stacklocal`, commit `edb7dc81a7b2fdfa2c7ee153e3fe6fbd4bafe5da`, `Apple clang 21.0.0`, `-O3 -DNDEBUG`.
- **PR D (`#19` + `#21`):** branch `feat/unique-task-and-borrow-diag`, commit `088d93a9c46acca538fb423dc79fcd4dac95f45f`, `Apple clang 21.0.0`, `-O3 -DNDEBUG`.
- **Unified Release (`v4.38.0-lnpp.3`):** `leanplusplus/lean4:v4.38.0-lnpp.3` (`Lean version 4.38.0-lnpp.3, arm64-apple-darwin27.3.0, commit 3a726320f43ebca1b93894487d33bc5839a5d03f, Release`, `-O3 -DNDEBUG`, combining `#18`, `#19`, `#20`, `#21`, and `#25`).
- **Zero-Copy Systems Release (`v4.38.0-lnpp.4`):** `leanplusplus/lean4:v4.38.0-lnpp.4` (`Lean version 4.38.0-lnpp.4, arm64-apple-darwin27.3.0, commit 9b2651ff6b5e6502bbad4bca69b1a54e37799b71, Release`, `-O3 -DNDEBUG`, adding `compiler.unboxScalars`, `compiler.scalarizeLoops`, transitive join-point `StackAlloc`, `Init.Data.ByteSpan`, `Init.Data.MutByteSlice` + `@* DmaBuf`, and `Init.System.Volatile` via `#28`).
- **API compatibility note:** `v4.38.0-lnpp.2` (branched pre-`nightly-2026-12-15`) does not include upstream `ByteArray.{uget,uset}UInt64LE`, so `LnppCompat.lean` implements bounds-proved 8-byte `ByteArray.uget`/`uset` accessors (`usetUInt64LE` `@*?` and `usetUInt64LEUnique` `@*`), directly exercising `#18`'s `lean_byte_array_uset` -> `lean_byte_array_uset_unique` lowering across all toolchains.

## Unified Release Verification (`leanplusplus/lean4:v4.38.0-lnpp.3`)

Recorded in [`results/v4.38.0-lnpp.3.json`](results/v4.38.0-lnpp.3.json) (3-round median, `-O3 -DNDEBUG`, clean `lake build` with 85 jobs / 0 errors):

| Benchmark / Check | Result (`v4.38.0-lnpp.3`) | Codegen / Verification |
|---|---|---|
| `PackedProvedInPlaceUnique` vs `PackedProvedInPlace` (`N=4, c=18`) | **48.57** vs 57.73 ns/state (-15.9%) | `expand`: `is_excl=0`, `ba_uset_unique=45`, `ba_uset=0`, `arr_push_unique=5`, `alloc_ctor=0` |
| `PackedProvedInPlaceUnique` vs `PackedProvedInPlace` (`N=6, c=22`) | **100.36** vs 116.02 ns/state (-13.5%) | 1,827,936 states, 6,803,688 transitions, 0 violations |
| `PackedProvedShared` (`N=4, c=22`, rc=2 bug) | 232,237.09 ns/state (**3,430×** vs Unique) | Rejected at compile time by `neg/PackedProvedSharedUniqueNeg.lean` (`EXIT=1`) |
| `PackedPairStep` (`5M` iters) | **3.75 ns/iter** | `stepPairNonEscaping`: `lean_alloc_ctor=0`, `LEAN_STACK_CTOR=2` |
| `SharedRead` (`k=4`, `5M` iters) | `owned` 226.11 vs `@&` **4.73 ns/iter** (**47.9×**) | `neg/SharedReadEscapeNeg.lean`: 3 warnings / 3 errors; `SharedRead.lean` clean (`EXIT=0`) |
| `TaskTransferBench` (32 MB × 20 hops) | `stock` 531.92 vs `unique` **23.95 µs/hop** (**22.2×**) | `LEAN_ABORT_ON_NONLINEAR=1` clean; `neg/TaskTransferNeg.lean` rejected (`EXIT=1`) |
| `ParallelTaskUnique` vs `ParallelU64` (`N=6, c=22`, `k=1/2/4`) | **175.4 / 96.2 / 76.6** vs 267.3 / 142.5 / 99.5 ns/state | `-34.4% / -32.5% / -23.0%`; `phase2Unique`: `is_excl=0`, `ba_uset_unique=8`, `mark_mt=0`, `LEAN_ABORT_ON_NONLINEAR=1` |
| `MarkLinearCheck` (`LEAN_ABORT_ON_NONLINEAR=1`) | `inplace` `EXIT=0`; `shared` aborts `EXIT=1` | Runtime non-linear scalar array trap verified |
| `SneakBoxCheck` (`#25` soundness regression) | `pa=(5,15) py=(99,99)` (`EXIT=0`) | `ExpandResetReuse` preserves non-lending `.fap` borrow soundness |

## Controlled Baseline vs PR C / PR D Comparison (5-round median, `-O3 -DNDEBUG`, idle Apple M5 Max)

Raw JSON data: [`results/baseline_v4.38.0-lnpp.2.json`](results/baseline_v4.38.0-lnpp.2.json), [`results/prc_elide_stack.json`](results/prc_elide_stack.json), [`results/prd_unique_task.json`](results/prd_unique_task.json).

### 1. Silent Copy (`PackedProvedShared`) & `@*` Exclusivity Elision (`#18`)

| Benchmark | Params / States | Baseline (`clang 21`) | PR C (`edb7dc81`, `clang 21`) | Delta |
|---|---|---:|---:|---:|
| `PackedProvedShared` (rc=2 bug) | `N=4, capBits=18` (2 MB, 4,752) | 19,317.1 ns/state | — | **364×** vs InPlace |
| `PackedProvedShared` (rc=2 bug) | `N=4, capBits=22` (32 MB, 4,752) | 187,851.3 ns/state | — | **2,792×** vs InPlace |
| `PackedProvedInPlace` (non-`@*`) | `N=4, capBits=18` (2 MB, 4,752) | 71.33 ns/state | 58.29 ns/state | -18.28% |
| `PackedProvedInPlaceUnique` (`@*`) | `N=4, capBits=18` (2 MB, 4,752) | 55.96 ns/state | **43.40 ns/state** | **-22.44%** (-39.2% vs non-`@*` base) |
| `PackedProvedInPlace` (non-`@*`) | `N=6, capBits=22` (32 MB, 1,827,936) | 93.73 ns/state | 92.09 ns/state | -1.75% |
| `PackedProvedInPlaceUnique` (`@*`) | `N=6, capBits=22` (32 MB, 1,827,936) | 85.91 ns/state | **81.63 ns/state** | **-4.99%** (-12.9% vs non-`@*` base) |

- **Compile-time rejection (`neg/PackedProvedSharedUniqueNeg.lean`):** Rejected (`EXIT=1`): `` `LnppPLoopUnique.Tbl.insert` needs `t` unique (`@*`), but in `visitSharedBug` the value passed may have another reference ``.
- **Runtime exclusivity trap (`MarkLinearCheck`, `LEAN_ABORT_ON_NONLINEAR=1`):** `inplace` exits `0`; `shared` aborts (`EXIT=1`, `INTERNAL PANIC: scalar array marked by \`markLinear\` was used non-linearly`).
- **Generated C & ARM64 disassembly (`PackedProvedInPlaceUnique:expand`):**
  - Baseline: `is_excl=0`, `ba_uset=45`, `ba_uset_uniq=0`, `arr_push=5`, `arr_push_uniq=0`; ARM64 `_l_expand`: **1,013 insns**, **42** `_lean_copy_sarray_nonlinear` calls, **4** `_lean_array_push` calls.
  - PR C: `is_excl=0`, **`ba_uset=0`, `ba_uset_uniq=45`, `arr_push=0`, `arr_push_uniq=5`**; ARM64 `_l_expand`: **684 insns (-32.5%)**, **0** `_lean_copy_sarray_nonlinear` calls, **0** `_lean_array_push` calls.
  - Non-`@*` control (`PackedProvedInPlace:expand` on PR C): retains `is_excl=13`, `ba_uset=90`, `ba_uset_uniq=0`, `alloc_ctor=20`, 2,066 ARM64 insns, 10 `_lean_copy_sarray_nonlinear` calls (COW safety intact).

### 2. Generalized `.stackLocal` & `for`/`let mut` Loop SROA (`#20`)

| Benchmark | Params / States | Baseline (`clang 21`) | PR C (`edb7dc81`, `clang 21`) | Delta | Generated C (`is_excl` / `alloc_ctor`) |
|---|---|---:|---:|---:|---|
| `PackedPairStep` (`for`/`let mut` + 2-field `UInt64`) | `5,000,000` iters | 10.45 ns/iter | **2.85 ns/iter** | **-72.69% (3.66×)** | `1 / 4` -> **`0 / 0`** (`___sroa`, `LEAN_STACK_CTOR=1`) |
| `TupleLoopBoxes` (`steelman/Peterson/Packed.lean`) | `N=6` (1,827,936 states) | 398.93 ns/state | **203.78 ns/state** | **-48.92% (1.96×)** | `spec__0`: `2/2` -> **`0/0`**; `spec__1`: `8/8` -> **`2/2`** (`___sroa`) |
| `PackedU64` (1-word control) | `N=6, capBits=22` | 115.79 ns/state (`c23`) | 114.23 ns/state (`c21`) | -1.35% | — |
| `PackedPair` (escaping `Array St`) | `N=6, capBits=22` | 122.91 ns/state (`c23`) | 120.68 ns/state (`c21`) | -1.82% | `St` escapes into `Array St` |

### 3. `@&` Borrow-Escape Diagnostics & `SharedRead` (`#21`)

- **`SharedRead` (5M iters, `-O3 -DNDEBUG`, 5-round median):**
  - `k=1`: `owned` `6.05` / `persistent` `5.01` / `@&` `3.34 ns/iter`
  - `k=2`: `owned` `88.63` / `persistent` `5.32` / `@&` `3.55 ns/iter` (**25.0×** owned vs `@&`)
  - `k=4`: `owned` **`153.64`** / `persistent` `5.37` / `@&` **`3.59 ns/iter`** (**42.8×** owned vs `@&`)
- **`neg/SharedReadEscapeNeg.lean`:**
  - Baseline `v4.38.0-lnpp.2`: compiles silently (`EXIT=0`).
  - PR D `-Dcompiler.ownership.checkBorrowEscape=true`: **3 warnings** (`stepOwned` owned-callee escape, `Prod.mk` ctor escape, `Task.spawn` `lean_mark_mt` escape).
  - PR D `-Dcompiler.ownership.borrowEscapeAsError=true`: **3 hard errors (`EXIT=1`)**, while clean `SharedRead.lean` passes (`EXIT=0`).

### 4. Unique `@*` `Task` Transfer Without `lean_mark_mt` (`#19`)

| Benchmark | Params | Stock `Task.spawn` | PR D `UniqueTask` (`LEAN_ABORT_ON_NONLINEAR=1`) | Speedup / Notes |
|---|---|---:|---:|---|
| `TaskTransferBench` | 32 MB, 20 dedicated hops | 497.05 µs/hop | **24.16 µs/hop** | **20.58× faster**, 0 copies, `m_rc == 1` |
| `ParallelU64` vs `ParallelTaskUnique` | `N=6, capBits=22, k=1` | 198.31 ns/state | **133.59 ns/state** | **-32.6%** (beats `seq` 157.9 & `ParallelOwned k1` 150.4) |
| `ParallelU64` vs `ParallelTaskUnique` | `N=6, capBits=22, k=2` | 136.03 ns/state | **99.15 ns/state** | **-27.1%**, 0 copies (`m_rc == 1`) |
| `ParallelU64` vs `ParallelTaskUnique` | `N=6, capBits=22, k=4` | 95.39 ns/state | **76.78 ns/state** | **-19.5%**, 0 copies (`ParallelOwned k4`: 39.85 fused pass) |
| `ParallelU64` vs `ParallelTaskUnique` | `N=5, capBits=25, k=4` (256 MB) | 1,052.90 ns/state | **86.40 ns/state** (search-only) | **12.2×** total (**~9×** pure search; `seq` = 342.87) |

- **Compile-time rejection (`neg/TaskTransferNeg.lean`):** Rejected (`EXIT=1`): `` `Task.spawnUnique` needs `arg` unique (`@*`), but in `useAfterSpawnUnique` the value passed may have another reference ``.

### 5. Zero-Copy Systems & Unboxed Scalars (`leanplusplus/lean4:v4.38.0-lnpp.4`, `#28`)

Recorded in [`results/v4.38.0-lnpp.4.json`](results/v4.38.0-lnpp.4.json) (3-round median, `-O3 -DNDEBUG`, clean `lake build` with 109 jobs / 0 errors):

| Benchmark | Allocating / Sentinel Baseline | Idiomatic `v4.38.0-lnpp.4` | Speedup | Verified C-IR Counts |
|---|---:|---:|---:|---|
| `ByteSpanBench` (`16,384 × 300` 64B wire frames) | `extract`: 54.00 ns/frame (`lean_alloc_ctor=1`) | `span` (`ByteSpan`): **7.07 ns/frame** | **7.64×** | `lean_alloc_ctor=0`, `l_ByteArray_extract=0`, `LEAN_STACK_CTOR=3` |
| `DmaPacketBench` (`5,000,000` 64B NAT44 packets) | `copy`: 150.30 ns/pkt (`lean_alloc_ctor=2`, `extract=1`) | `dmabuf` (`MutByteSlice` + `@* DmaBuf`): **5.23 ns/pkt** | **28.7×** | `lean_alloc_ctor=0`, `l_ByteArray_extract=0`, `lean_inc/dec=0` |
| `PackedProvedUnboxed` (`N=4, c=18`, 4,752 states) | `Unique` (`mask+1`/`+2`): 47.70 ns/state (`InPlace`: 57.38) | `Option (Bool × USize)` + `while`: **43.30 ns/state** | **-9.2%** (-24.5% vs InPlace) | `probeUnboxed___unbox`, `expand`, `conflict`, `critCount`: `lean_alloc_ctor=0` |
| `PackedProvedUnboxed` (`N=6, c=22`, 1,827,936 states) | `Unique` (`mask+1`/`+2`): 181.53 ns/state (`InPlace`: 213.90) | `Option (Bool × USize)` + `while`: **135.06 ns/state** | **-25.6%** (-36.9% vs InPlace) | `ba_uset_unique=45`, `arr_push_unique=5`, `is_excl=0`, `lean_alloc_ctor=0` |
| `PackedPairUnboxed` (`5,000,000` iters) | `PackedPairStep`: 1.52 ns/iter (`lnpp.2`: 10.45) | `PackedPairUnboxed` (`for_nat` / `scalar`): **1.76 / 1.88 ns/iter** | **5.56×–6.87× vs `lnpp.2`** | `stepPairReturn___unbox` & `loopPairScalar`: `lean_alloc_ctor=0`, `LEAN_STACK_CTOR=0` |

- **Compile-time rejection (`neg/DmaBufDoubleUseNeg.lean`):** Rejected (`EXIT=1`): `` `DmaBuf.intoPa` needs `b` unique (`@*`), but in `doubleEnqueueDmaBug` the value passed may have another reference ``.
