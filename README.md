# lean-unique-bench

Reproducible benchmark, C-codegen verification, and negative-control suite for [Lean++ (`leanplusplus/lean4`)](https://github.com/leanplusplus/lean4) covering:

- **`@*` uniqueness checking & `lean_is_exclusive` elision** (`leanplusplus/lean4#18`)
- **Unique `@*` `Task` transfer without `lean_mark_mt`** (`UniqueTask.spawn` / `UniqueTask.take` / `Task.spawnUnique`, `leanplusplus/lean4#19`)
- **Generalized `.stackLocal` & `for`/`let mut` loop SROA** (`leanplusplus/lean4#20`)
- **`@&` borrow-escape diagnostics** (`-Dcompiler.ownership.checkBorrowEscape=true` / `borrowEscapeAsError=true`, `leanplusplus/lean4#21`)
- **`ExpandResetReuse` non-lending borrow soundness regression** (`SneakBoxCheck.lean`, `leanplusplus/lean4#25`)

## Attribution & License

Adapted from [`odysseus0/lean-model-checker-perf`](https://github.com/odysseus0/lean-model-checker-perf) (Copyright 2026 Tengji Zhang / TJ Zhang, Apache-2.0) for [`leanplusplus/lean4#22`](https://github.com/leanplusplus/lean4/issues/22).
This repository is licensed under the **Apache License, Version 2.0** — see [LICENSE](LICENSE) and [NOTICE](NOTICE).

## Prerequisites

Install [`elan`](https://github.com/leanprover/elan). The pinned toolchain in [`lean-toolchain`](lean-toolchain) is:

```
leanplusplus/lean4:v4.38.0-lnpp.3
```

`elan` will automatically download and select `leanplusplus/lean4:v4.38.0-lnpp.3` when you run `lake` or `lean` inside this directory.

## Quick Start & Reproduction

### 1. Build all libraries, benchmarks, and checks

```bash
LEAN_NUM_THREADS=6 lake build
```

### 2. Run the full verification + benchmark harness

Fast smoke + negative-control + soundness verification (~5s):

```bash
python3 bench_run.py --label lnpp3-smoke --smoke --out /path/to/smoke.json
```

Full 3-round (or 5-round) benchmark + C-codegen counter + negative-control run:

```bash
python3 bench_run.py --label v4.38.0-lnpp.3 --rounds 3 --out results/local_run.json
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
```

## Suite Inventory

| File | Feature / Issue | Description |
|---|---|---|
| `LnppCompat.lean` | `#18` | Bounds-proved 8-byte `ByteArray.uget`/`uset` helpers (`usetUInt64LE`, `usetUInt64LEUnique`, `zerosUnique`) |
| `PackedLoopCompat.lean` / `PackedLoopUnique.lean` | `#18` | Open-addressing hash table (`@*?` baseline vs `@*` unique) |
| `PackedProvedShared.lean` | `#18` | Upstream stray-reference rc=2 silent-copy bug (quadratic slowdown) |
| `PackedProvedInPlace.lean` | `#18` | Destructured in-place BFS with runtime `lean_is_exclusive` checks |
| `PackedProvedInPlaceUnique.lean` | `#18` | `@*` unique BFS with `lean_is_exclusive` elided (`lean_byte_array_uset_unique`, `lean_array_push_unique`) |
| `PackedU64.lean` / `PackedPair.lean` | `#20` | 1-word `UInt64` control vs 2-field `St` BFS |
| `PackedPairStep.lean` | `#20` | Non-escaping 2-field `UInt64` struct & `for`/`let mut` SROA microbenchmark (`LEAN_STACK_CTOR`) |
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

## Results

See [RESULTS.md](RESULTS.md) and the raw JSON outputs in [`results/`](results/):

- [`results/baseline_v4.38.0-lnpp.2.json`](results/baseline_v4.38.0-lnpp.2.json) — `leanplusplus/lean4:v4.38.0-lnpp.2` baseline
- [`results/prc_elide_stack.json`](results/prc_elide_stack.json) — `#18` + `#20` PR C measurements
- [`results/prd_unique_task.json`](results/prd_unique_task.json) — `#19` + `#21` PR D measurements
- [`results/v4.38.0-lnpp.3.json`](results/v4.38.0-lnpp.3.json) — unified `leanplusplus/lean4:v4.38.0-lnpp.3` release verification
