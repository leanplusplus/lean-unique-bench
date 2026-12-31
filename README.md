# lean-unique-bench

Reproducible benchmark, C-codegen verification, and negative-control suite for [Lean++ (`leanplusplus/lean4`)](https://github.com/leanplusplus/lean4) covering:

- **`@*` uniqueness checking & `lean_is_exclusive` elision** (`leanplusplus/lean4#18`)
- **Unique `@*` `Task` transfer without `lean_mark_mt`** (`UniqueTask.spawn` / `UniqueTask.take` / `Task.spawnUnique`, `leanplusplus/lean4#19`)
- **Generalized `.stackLocal` & `for`/`let mut` loop SROA** (`leanplusplus/lean4#20`)
- **`@&` borrow-escape diagnostics** (`-Dcompiler.ownership.checkBorrowEscape=true` / `borrowEscapeAsError=true`, `leanplusplus/lean4#21`)
- **`ExpandResetReuse` non-lending borrow soundness regression** (`SneakBoxCheck.lean`, `leanplusplus/lean4#25`)
- **`compiler.unboxScalars` + `compiler.scalarizeLoops` zero-allocation loops & `Option`/tuple/struct returns** (`PackedLoopUnboxed.lean`, `PackedProvedUnboxed.lean`, `PackedPairUnboxed.lean`, `leanplusplus/lean4#28`)
- **Zero-copy `Init.Data.ByteSpan` wire parsing & `Init.Data.MutByteSlice` + linear `@* DmaBuf` in-place packet header rewriting** (`ByteSpanBench.lean`, `DmaPacketBench.lean`, `neg/DmaBufDoubleUseNeg.lean`, `leanplusplus/lean4#28`)

## Attribution & License

Adapted from [`odysseus0/lean-model-checker-perf`](https://github.com/odysseus0/lean-model-checker-perf) (Copyright 2026 Tengji Zhang / TJ Zhang, Apache-2.0) for [`leanplusplus/lean4#22`](https://github.com/leanplusplus/lean4/issues/22).
This repository is licensed under the **Apache License, Version 2.0** — see [LICENSE](LICENSE) and [NOTICE](NOTICE).

## Prerequisites

Install [`elan`](https://github.com/leanprover/elan). The pinned toolchain in [`lean-toolchain`](lean-toolchain) is:

```
leanplusplus/lean4:v4.38.0-lnpp.4
```

`elan` will automatically download and select `leanplusplus/lean4:v4.38.0-lnpp.4` when you run `lake` or `lean` inside this directory.

## Quick Start & Reproduction

### 1. Build all libraries, benchmarks, and checks

```bash
LEAN_NUM_THREADS=6 lake build
```

### 2. Run the full verification + benchmark harness

Fast smoke + negative-control + soundness verification (~5s):

```bash
python3 bench_run.py --label lnpp4-smoke --smoke --out /path/to/smoke.json
```

Full 3-round (or 5-round) benchmark + C-codegen counter + negative-control run:

```bash
python3 bench_run.py --label v4.38.0-lnpp.4 --rounds 3 --out results/local_run.json
```

Pass `--skip-slow-shared` to omit the intentionally quadratic `PackedProvedShared` rc=2 copy benchmark.

### 3. Manual negative-control & runtime checks

```bash
# #18: @* rejects the PackedProvedShared stray-reference bug at compile time (must exit non-zero)
lake env lean neg/PackedProvedSharedUniqueNeg.lean

# #19: @* rejects using a transferred ByteArray after Task.spawnUnique (must exit non-zero)
lake env lean neg/TaskTransferNeg.lean

# #21: @& borrow-escape warnings (3 warnings) and error mode (3 errors)
lake env lean -Dcompiler.ownership.checkBorrowEscape=true neg/SharedReadEscapeNeg.lean
lake env lean -Dcompiler.ownership.borrowEscapeAsError=true neg/SharedReadEscapeNeg.lean
# Clean control must pass with 0 errors:
lake env lean -Dcompiler.ownership.borrowEscapeAsError=true SharedRead.lean

# Runtime linearity trap (ByteArray.markLinear + LEAN_ABORT_ON_NONLINEAR=1)
LEAN_ABORT_ON_NONLINEAR=1 .lake/build/bin/markLinearCheck inplace   # exits 0
LEAN_ABORT_ON_NONLINEAR=1 .lake/build/bin/markLinearCheck shared    # aborts non-zero

# #25: ExpandResetReuse non-lending borrow soundness check (must print pa=(5,15) and exit 0)
.lake/build/bin/sneakBoxCheck

# #28: @* DmaBuf rejects double-consume / use-after-intoPa at compile time (must exit non-zero)
lake env lean neg/DmaBufDoubleUseNeg.lean

# #28: Zero-copy ByteSpan vs ByteArray.extract & @* DmaBuf + MutByteSlice packet rewrite
.lake/build/bin/byteSpanBench span 300
.lake/build/bin/byteSpanBench extract 300
.lake/build/bin/dmaPacketBench dmabuf 5000000
.lake/build/bin/dmaPacketBench copy 5000000
```

## Suite Inventory

| File | Feature / Issue | Description |
|---|---|---|
| `LnppCompat.lean` | `#18` | Bounds-proved 8-byte `ByteArray.uget`/`uset` helpers (`usetUInt64LE`, `usetUInt64LEUnique`, `zerosUnique`) |
| `PackedLoopCompat.lean` / `PackedLoopUnique.lean` | `#18` | Open-addressing hash table (`@*?` baseline vs `@*` unique with `mask + 1` / `mask + 2` sentinels) |
| `PackedLoopUnboxed.lean` / `PackedProvedUnboxed.lean` | `#28` | Idiomatic `while`/`let mut` + `Option (Bool × USize)` open-addressing table & BFS retiring `mask + 1` / `mask + 2` sentinels (`0` `lean_alloc_ctor`) |
| `PackedProvedShared.lean` | `#18` | Upstream stray-reference rc=2 silent-copy bug (quadratic slowdown) |
| `PackedProvedInPlace.lean` | `#18` | Destructured in-place BFS with runtime `lean_is_exclusive` checks |
| `PackedProvedInPlaceUnique.lean` | `#18` | `@*` unique BFS with `lean_is_exclusive` elided (`lean_byte_array_uset_unique`, `lean_array_push_unique`) |
| `PackedU64.lean` / `PackedPair.lean` | `#20` | 1-word `UInt64` control vs 2-field `St` BFS |
| `PackedPairStep.lean` / `PackedPairUnboxed.lean` | `#20`/`#28` | Non-escaping 2-field `UInt64` struct (`LEAN_STACK_CTOR`) vs `compiler.unboxScalars` + `compiler.scalarizeLoops` register-unboxed `Pair64` loop (`0` `lean_alloc_ctor`, `0` `LEAN_STACK_CTOR`) |
| `ByteSpanBench.lean` | `#28` | Zero-copy `Init.Data.ByteSpan` vs `ByteArray.extract` over 16,384 × 64B framed wire records (`0` `lean_alloc_ctor`, `0` `ByteArray.extract`) |
| `DmaPacketBench.lean` | `#28` | In-place Ethernet/IPv4/UDP NAT44 header rewrite via `Init.Data.MutByteSlice` + linear `@* DmaBuf` vs `ByteArray` bounce copy (`0` `lean_alloc_ctor`) |
| `TupleLoopBoxes.lean` | `#20` | `steelman/Peterson/Packed.lean` nested `Prod` loop-boxing benchmark |
| `SharedRead.lean` | `#21` | Owned vs persistent vs `@&` borrowed multi-threaded reads (`k = 1, 2, 4`) |
| `ParallelU64.lean` / `ParallelOwned.lean` | `#19` | Stock `Task.spawn` (`lean_mark_mt`) vs dedicated channel-owned shards |
| `ParallelTaskUnique.lean` | `#19` | `UniqueTask.spawn` + `UniqueTask.take` zero-copy `@*` shard transfer (`m_rc == 1`, `LEAN_ABORT_ON_NONLINEAR=1`) |
| `TaskTransferBench.lean` | `#19` | Direct 32 MB × 20-hop `Task.spawn` vs `UniqueTask.spawn`/`take` microbenchmark |
| `MarkLinearCheck.lean` | `#18`/`#19` | `ByteArray.markLinear` + `LEAN_ABORT_ON_NONLINEAR=1` runtime exclusivity check |
| `SneakBoxCheck.lean` | `#25` | `ExpandResetReuse.collectUniqueResets` non-lending `.fap` borrow soundness regression |
| `neg/PackedProvedSharedUniqueNeg.lean` | `#18` | Compile-time negative control: `@*` rejects `PackedProvedShared` bug |
| `neg/TaskTransferNeg.lean` | `#19` | Compile-time negative control: `@*` rejects use-after-`Task.spawnUnique` |
| `neg/SharedReadEscapeNeg.lean` | `#21` | Compile-time negative control: `@&` borrow escape diagnostics (3 sites) |
| `neg/DmaBufDoubleUseNeg.lean` | `#28` | Compile-time negative control: `@*` rejects double-enqueue / use-after-`DmaBuf.intoPa` |

## Zero-Copy & Unboxed Scalar Highlights (`leanplusplus/lean4:v4.38.0-lnpp.4`)

3-round median (`-O3 -DNDEBUG`, Apple M5 Max, `Lean (version 4.38.0-lnpp.4, arm64-apple-darwin27.3.0, commit 9b2651ff6b5e6502bbad4bca69b1a54e37799b71, Release)`, recorded in [`results/v4.38.0-lnpp.4.json`](results/v4.38.0-lnpp.4.json)):

| Benchmark / Check | Baseline / Allocating Counterpart | `v4.38.0-lnpp.4` Zero-Copy / Unboxed | C-IR Codegen Verification |
|---|---|---|---|
| `ByteSpanBench` (`16,384 × 300 = 4,915,200` 64B frames) | `extract`: 54.00 ns/frame | `span` (`Init.Data.ByteSpan`): **7.07 ns/frame (7.64×)** | `parseFramesByteSpan`: `lean_alloc_ctor=0`, `l_ByteArray_extract=0`, `LEAN_STACK_CTOR=3` |
| `DmaPacketBench` (`5,000,000` 64B NAT44 packet rewrites) | `copy`: 150.30 ns/pkt | `dmabuf` (`MutByteSlice` + `@* DmaBuf`): **5.23 ns/pkt (28.7×)** | `rewritePacketDma___unbox` + `runDmaLoop`: `lean_alloc_ctor=0`, `l_ByteArray_extract=0`, `lean_inc/dec=0` |
| `PackedProvedUnboxed` (`N=6, c=22`, 1,827,936 states) | `PackedProvedInPlace`: 213.90 ns/state (`PackedProvedInPlaceUnique`: 181.53 ns/state) | `PackedProvedUnboxed` (`Option (Bool × USize)` + `while`, 0 sentinels): **135.06 ns/state** | `probeUnboxed___unbox`, `expand`, `conflict`, `critCount`: `lean_alloc_ctor=0`, `ba_uset_unique=45`, `arr_push_unique=5` |
| `PackedPairUnboxed` / `PackedPairStep` (`5,000,000` iters) | `v4.38.0-lnpp.2` boxed loop: 10.45 ns/iter | `PackedPairUnboxed` (`for_nat` / `scalar`): **1.76 / 1.88 ns/iter** (`PackedPairStep`: **1.52 ns/iter**) | `stepPairReturn___unbox` & `loopPairScalar`: `lean_alloc_ctor=0`, `LEAN_STACK_CTOR=0`; `loopPairNonEscaping___unbox`: `lean_alloc_ctor=0` |
| `neg/DmaBufDoubleUseNeg.lean` | — | Rejected at compile time (`EXIT=1`) | `` `DmaBuf.intoPa` needs `b` unique (`@*`) `` |

## Results

See [RESULTS.md](RESULTS.md) and the raw JSON outputs in [`results/`](results/):

- [`results/baseline_v4.38.0-lnpp.2.json`](results/baseline_v4.38.0-lnpp.2.json) — `leanplusplus/lean4:v4.38.0-lnpp.2` baseline
- [`results/prc_elide_stack.json`](results/prc_elide_stack.json) — `#18` + `#20` PR C measurements
- [`results/prd_unique_task.json`](results/prd_unique_task.json) — `#19` + `#21` PR D measurements
- [`results/v4.38.0-lnpp.3.json`](results/v4.38.0-lnpp.3.json) — unified `leanplusplus/lean4:v4.38.0-lnpp.3` release verification
- [`results/v4.38.0-lnpp.4.json`](results/v4.38.0-lnpp.4.json) — `leanplusplus/lean4:v4.38.0-lnpp.4` zero-copy (`ByteSpan`, `MutByteSlice`, `@* DmaBuf`) & scalar-unboxing verification
