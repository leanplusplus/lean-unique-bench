#!/usr/bin/env python3
"""Reproducible benchmark, C-codegen counter, and negative-control harness for lean-unique-bench.

Copyright (c) 2026 Tengji Zhang (odysseus0/lean-model-checker-perf)
Modifications for leanplusplus/lean4 benchmark suite (issue #22).
Licensed under the Apache License, Version 2.0.
"""
import argparse
import json
import os
import re
import statistics
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def run_cmd(cmd, env=None, cwd=None, check=True):
    p = subprocess.run(
        cmd,
        cwd=cwd or ROOT,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    if check and p.returncode != 0:
        raise RuntimeError(
            f"Command failed ({p.returncode}): {' '.join(cmd)}\nSTDOUT:\n{p.stdout}\nSTDERR:\n{p.stderr}"
        )
    return p


def count_c_patterns(c_path: Path, fn_regex: str | None = None):
    if not c_path.exists():
        return {"missing": True}
    text = c_path.read_text()
    if fn_regex:
        blocks = []
        lines = text.splitlines()
        i = 0
        while i < len(lines):
            if lines[i].startswith("LEAN_EXPORT ") and re.search(fn_regex, lines[i]):
                buf = [lines[i]]
                depth = lines[i].count("{") - lines[i].count("}")
                i += 1
                while i < len(lines) and (depth > 0 or len(buf) == 1):
                    buf.append(lines[i])
                    depth += lines[i].count("{") - lines[i].count("}")
                    i += 1
                    if depth == 0 and len(buf) > 1:
                        break
                blocks.append("\n".join(buf))
            else:
                i += 1
        scope = "\n".join(blocks)
        matched_fns = len(blocks)
    else:
        scope = text
        matched_fns = None

    patterns = [
        "lean_is_exclusive",
        "lean_sarray_ensure_exclusive",
        "lean_byte_array_uset_unique",
        "lean_byte_array_uset(",
        "lean_array_uset_unique",
        "lean_array_push_unique",
        "lean_alloc_ctor",
        "LEAN_STACK_CTOR",
        "l_ByteArray_extract",
        "lean_byte_array_copy_slice",
        "lean_mk_empty_byte_array",
        "lean_mark_mt",
        "lean_inc(",
        "lean_inc_ref(",
        "lean_dec(",
        "lean_dec_ref(",
    ]
    out = {}
    if matched_fns is not None:
        out["matched_fns"] = matched_fns
    for pat in patterns:
        out[pat] = scope.count(pat)
    return out


def parse_metric(stdout: str):
    res = {}
    for k in ("n", "states", "transitions", "violations", "k", "iters", "rounds", "size_mb", "result"):
        m = re.search(rf"\b{k}=(\d+)", stdout)
        if m:
            res[k] = int(m.group(1))
    for k in ("ns_per_state", "ns_per_iter"):
        m = re.search(rf"\b{k}=([0-9.eE+-]+)", stdout)
        if m:
            res[k] = float(m.group(1))
    m = re.search(r"\btime=([0-9.eE+-]+)s", stdout)
    if m:
        res["time_s"] = float(m.group(1))
    return res


def bench_exe(bin_dir: Path, exe: str, args: list[str], rounds: int, env=None):
    vals = []
    times = []
    last = {}
    for _ in range(rounds):
        p = run_cmd([str(bin_dir / exe), *args], env=env)
        parsed = parse_metric(p.stdout)
        last = parsed
        metric = parsed.get("ns_per_state", parsed.get("ns_per_iter"))
        if metric is not None:
            vals.append(metric)
        if "time_s" in parsed:
            times.append(parsed["time_s"])
    return {
        "args": args,
        "rounds": rounds,
        "median_ns": round(statistics.median(vals), 3) if vals else None,
        "min_ns": round(min(vals), 3) if vals else None,
        "max_ns": round(max(vals), 3) if vals else None,
        "all_ns": [round(v, 3) for v in vals],
        "median_time_s": round(statistics.median(times), 4) if times else None,
        "states": last.get("states"),
        "transitions": last.get("transitions"),
        "violations": last.get("violations"),
    }


def verify_negative_controls():
    results = {}

    # 1. @* rejects PackedProvedShared stray reference at compile time
    p1 = run_cmd(["lake", "env", "lean", "neg/PackedProvedSharedUniqueNeg.lean"], check=False)
    out1 = (p1.stdout + "\n" + p1.stderr).strip()
    results["PackedProvedSharedUniqueNeg"] = {
        "exit": p1.returncode,
        "rejected": p1.returncode != 0 and ("unique (`@*`)" in out1 or "unique (@*)" in out1),
        "output": out1,
    }

    # 2. @* rejects use-after-Task.spawnUnique at compile time
    p2 = run_cmd(["lake", "env", "lean", "neg/TaskTransferNeg.lean"], check=False)
    out2 = (p2.stdout + "\n" + p2.stderr).strip()
    results["TaskTransferNeg"] = {
        "exit": p2.returncode,
        "rejected": p2.returncode != 0 and ("unique (`@*`)" in out2 or "unique (@*)" in out2),
        "output": out2,
    }

    # 3. @& borrow escape diagnostic: warnings mode, error mode, and clean control
    p3w = run_cmd(
        ["lake", "env", "lean", "-Dcompiler.ownership.checkBorrowEscape=true", "neg/SharedReadEscapeNeg.lean"],
        check=False,
    )
    out3w = (p3w.stdout + "\n" + p3w.stderr).strip()
    warn_count = len(re.findall(r"warning:", out3w))

    p3e = run_cmd(
        ["lake", "env", "lean", "-Dcompiler.ownership.borrowEscapeAsError=true", "neg/SharedReadEscapeNeg.lean"],
        check=False,
    )
    out3e = (p3e.stdout + "\n" + p3e.stderr).strip()
    err_count = len(re.findall(r"error:", out3e))

    p3ok = run_cmd(
        ["lake", "env", "lean", "-Dcompiler.ownership.borrowEscapeAsError=true", "SharedRead.lean"],
        check=False,
    )
    out3ok = (p3ok.stdout + "\n" + p3ok.stderr).strip()

    results["SharedReadEscapeNeg"] = {
        "warn_mode_exit": p3w.returncode,
        "warn_count": warn_count,
        "warn_output": out3w,
        "error_mode_exit": p3e.returncode,
        "error_count": err_count,
        "error_output": out3e,
        "clean_SharedRead_exit": p3ok.returncode,
        "clean_SharedRead_output": out3ok,
        "passed": p3w.returncode == 0 and warn_count >= 3 and p3e.returncode != 0 and err_count >= 3 and p3ok.returncode == 0,
    }

    # 4. @* DmaBuf rejects double-consume / use-after-intoPa at compile time
    p4 = run_cmd(["lake", "env", "lean", "neg/DmaBufDoubleUseNeg.lean"], check=False)
    out4 = (p4.stdout + "\n" + p4.stderr).strip()
    results["DmaBufDoubleUseNeg"] = {
        "exit": p4.returncode,
        "rejected": p4.returncode != 0 and ("unique (`@*`)" in out4 or "unique (@*)" in out4),
        "output": out4,
    }

    return results


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--label", required=True)
    ap.add_argument("--build-dir", default=".lake/build")
    ap.add_argument("--rounds", type=int, default=3)
    ap.add_argument("--smoke", action="store_true", help="Fast smoke/verification run with smaller problem sizes")
    ap.add_argument("--skip-slow-shared", action="store_true")
    ap.add_argument("--skip-neg", action="store_true")
    ap.add_argument("--out", required=True)
    args = ap.parse_args()

    bdir = ROOT / args.build_dir
    ir_dir = bdir / "ir"
    bin_dir = bdir / "bin"

    lean_ver = run_cmd(["lean", "--version"]).stdout.strip()

    report = {
        "label": args.label,
        "lean_version": lean_ver,
        "smoke": args.smoke,
        "c_counts": {
            "PackedLoopCompat:Tbl.insert": count_c_patterns(ir_dir / "PackedLoopCompat.c", r"Tbl_insert"),
            "PackedLoopUnique:Tbl.insert": count_c_patterns(ir_dir / "PackedLoopUnique.c", r"Tbl_insert"),
            "PackedLoopUnboxed:probeUnboxed_unbox": count_c_patterns(ir_dir / "PackedLoopUnboxed.c", r"probeUnboxed___redArg___unbox\("),
            "PackedLoopUnboxed:Tbl.insert": count_c_patterns(ir_dir / "PackedLoopUnboxed.c", r"Tbl_insert\("),
            "PackedProvedInPlace:expand": count_c_patterns(ir_dir / "PackedProvedInPlace.c", r"_expand\b"),
            "PackedProvedInPlaceUnique:expand": count_c_patterns(ir_dir / "PackedProvedInPlaceUnique.c", r"_expand\b"),
            "PackedProvedInPlaceUnique:all": count_c_patterns(ir_dir / "PackedProvedInPlaceUnique.c"),
            "PackedProvedUnboxed:expand": count_c_patterns(ir_dir / "PackedProvedUnboxed.c", r"_expand\("),
            "PackedProvedUnboxed:conflict_critCount": count_c_patterns(ir_dir / "PackedProvedUnboxed.c", r"_(conflict|critCount)\("),
            "PackedPair:expand": count_c_patterns(ir_dir / "PackedPair.c", r"_expand\b"),
            "PackedPair:all": count_c_patterns(ir_dir / "PackedPair.c"),
            "PackedPairStep:stepPairNonEscaping": count_c_patterns(ir_dir / "PackedPairStep.c", r"stepPairNonEscaping"),
            "PackedPairStep:loopPairNonEscaping_unbox": count_c_patterns(ir_dir / "PackedPairStep.c", r"forIn_x27_loop___at___00loopPairNonEscaping_spec__0___scalar___redArg___unbox\("),
            "PackedPairStep:loopPairNonEscaping": count_c_patterns(ir_dir / "PackedPairStep.c", r"loopPairNonEscaping"),
            "PackedPairUnboxed:stepPairReturn_unbox": count_c_patterns(ir_dir / "PackedPairUnboxed.c", r"stepPairReturn___unbox\("),
            "PackedPairUnboxed:loopPairScalar": count_c_patterns(ir_dir / "PackedPairUnboxed.c", r"(loopPairScalar\(|while_loop___at___00loopPairScalar_spec__0___scalar___redArg___unbox\()"),
            "ByteSpanBench:parseFramesExtract": count_c_patterns(ir_dir / "ByteSpanBench.c", r"(parseFramesExtract\(|repeatM_erased___at___00ByteSpanBench_parseFramesExtract_spec__0___scalar___redArg)"),
            "ByteSpanBench:parseFramesByteSpan": count_c_patterns(ir_dir / "ByteSpanBench.c", r"(parseFramesByteSpan\(|repeatM_erased___at___00ByteSpanBench_parseFramesByteSpan_spec__\d+___scalar___redArg___unbox\()"),
            "DmaPacketBench:rewritePacketCopy": count_c_patterns(ir_dir / "DmaPacketBench.c", r"(rewritePacketCopy\(|forIn_x27_loop___at___00DmaPacketBench_rewritePacketCopy)"),
            "DmaPacketBench:rewritePacketDma_unbox": count_c_patterns(ir_dir / "DmaPacketBench.c", r"(rewritePacketDma___unbox\(|runDmaLoop\(|repeatM_erased___at___00DmaPacketBench_runDmaLoop_spec__0___scalar___redArg___unbox\()"),
            "TupleLoopBoxes:checkBFS_loops": count_c_patterns(ir_dir / "TupleLoopBoxes.c", r"checkBFS_spec__"),
            "TupleLoopBoxes:all": count_c_patterns(ir_dir / "TupleLoopBoxes.c"),
            "SharedRead:stepOwned_stepBorrow": count_c_patterns(ir_dir / "SharedRead.c", r"step(Owned|Borrow)"),
            "ParallelTaskUnique:phase2Unique": count_c_patterns(ir_dir / "ParallelTaskUnique.c", r"phase2Unique|insertAllUnique"),
        },
        "benchmarks": {},
    }

    r = 1 if args.smoke else args.rounds
    b = report["benchmarks"]

    env_abort = os.environ.copy()
    env_abort["LEAN_ABORT_ON_NONLINEAR"] = "1"

    if args.smoke:
        print(f"[{args.label}] Running smoke benchmarks...", flush=True)
        b["packedProvedInPlace_n4_c18"] = bench_exe(bin_dir, "packedProvedInPlace", ["4", "18"], r)
        b["packedProvedInPlaceUnique_n4_c18"] = bench_exe(bin_dir, "packedProvedInPlaceUnique", ["4", "18"], r)
        b["packedProvedUnboxed_n4_c18"] = bench_exe(bin_dir, "packedProvedUnboxed", ["4", "18"], r)
        if not args.skip_slow_shared:
            b["packedProvedShared_n4_c18"] = bench_exe(bin_dir, "packedProvedShared", ["4", "18"], 1)
        b["packedU64_n4_c18"] = bench_exe(bin_dir, "packedU64", ["4", "18"], r)
        b["packedPair_n4_c18"] = bench_exe(bin_dir, "packedPair", ["4", "18"], r)
        b["packedPairStep_500k"] = bench_exe(bin_dir, "packedPairStep", ["500000"], r)
        b["packedPairUnboxed_for_nat_500k"] = bench_exe(bin_dir, "packedPairUnboxed", ["for_nat", "500000"], r)
        b["packedPairUnboxed_scalar_500k"] = bench_exe(bin_dir, "packedPairUnboxed", ["scalar", "500000"], r)
        b["byteSpanBench_extract_30"] = bench_exe(bin_dir, "byteSpanBench", ["extract", "30"], r)
        b["byteSpanBench_span_30"] = bench_exe(bin_dir, "byteSpanBench", ["span", "30"], r)
        b["dmaPacketBench_copy_500k"] = bench_exe(bin_dir, "dmaPacketBench", ["copy", "500000"], r)
        b["dmaPacketBench_dmabuf_500k"] = bench_exe(bin_dir, "dmaPacketBench", ["dmabuf", "500000"], r)
        b["tupleLoopBoxes_n4"] = bench_exe(bin_dir, "tupleLoopBoxes", ["4"], r)
        for mode in ("owned", "persistent", "borrowed"):
            b[f"sharedRead_{mode}_k4_500k"] = bench_exe(bin_dir, "sharedRead", ["4", mode, "500000"], r)
        b["parallelU64_seq_n4_c18_k2"] = bench_exe(bin_dir, "parallelU64", ["4", "18", "2", "seq"], r)
        b["parallelU64_task_n4_c18_k2"] = bench_exe(bin_dir, "parallelU64", ["4", "18", "2", "task"], r)
        b["parallelOwned_n4_c18_k2"] = bench_exe(bin_dir, "parallelOwned", ["4", "18", "2"], r)
        b["parallelTaskUnique_n4_c18_k2"] = bench_exe(bin_dir, "parallelTaskUnique", ["4", "18", "2"], r, env=env_abort)
        b["taskTransfer_unique_8mb_10"] = bench_exe(bin_dir, "taskTransferBench", ["unique", "8", "10"], r, env=env_abort)
        b["taskTransfer_stock_8mb_10"] = bench_exe(bin_dir, "taskTransferBench", ["stock", "8", "10"], r)
    else:
        print(f"[{args.label}] Running PackedProvedInPlace & Unique (N=4 capBits=18/22, N=6 capBits=22)...", flush=True)
        b["packedProvedInPlace_n4_c18"] = bench_exe(bin_dir, "packedProvedInPlace", ["4", "18"], r)
        b["packedProvedInPlaceUnique_n4_c18"] = bench_exe(bin_dir, "packedProvedInPlaceUnique", ["4", "18"], r)
        b["packedProvedUnboxed_n4_c18"] = bench_exe(bin_dir, "packedProvedUnboxed", ["4", "18"], r)
        b["packedProvedInPlace_n4_c22"] = bench_exe(bin_dir, "packedProvedInPlace", ["4", "22"], r)
        b["packedProvedInPlaceUnique_n4_c22"] = bench_exe(bin_dir, "packedProvedInPlaceUnique", ["4", "22"], r)
        b["packedProvedUnboxed_n4_c22"] = bench_exe(bin_dir, "packedProvedUnboxed", ["4", "22"], r)
        b["packedProvedInPlace_n6_c22"] = bench_exe(bin_dir, "packedProvedInPlace", ["6", "22"], r)
        b["packedProvedInPlaceUnique_n6_c22"] = bench_exe(bin_dir, "packedProvedInPlaceUnique", ["6", "22"], r)
        b["packedProvedUnboxed_n6_c22"] = bench_exe(bin_dir, "packedProvedUnboxed", ["6", "22"], r)

        if not args.skip_slow_shared:
            print(f"[{args.label}] Running PackedProvedShared (N=4 capBits=18 & capBits=22, 1 round)...", flush=True)
            b["packedProvedShared_n4_c18"] = bench_exe(bin_dir, "packedProvedShared", ["4", "18"], 1)
            b["packedProvedShared_n4_c22"] = bench_exe(bin_dir, "packedProvedShared", ["4", "22"], 1)

        print(f"[{args.label}] Running PackedU64, PackedPair, PackedPairStep, PackedPairUnboxed, TupleLoopBoxes...", flush=True)
        b["packedU64_n6_c22"] = bench_exe(bin_dir, "packedU64", ["6", "22"], r)
        b["packedPair_n6_c22"] = bench_exe(bin_dir, "packedPair", ["6", "22"], r)
        b["packedPairStep_5m"] = bench_exe(bin_dir, "packedPairStep", ["5000000"], r)
        b["packedPairUnboxed_for_nat_5m"] = bench_exe(bin_dir, "packedPairUnboxed", ["for_nat", "5000000"], r)
        b["packedPairUnboxed_scalar_5m"] = bench_exe(bin_dir, "packedPairUnboxed", ["scalar", "5000000"], r)
        b["tupleLoopBoxes_n6"] = bench_exe(bin_dir, "tupleLoopBoxes", ["6"], r)

        print(f"[{args.label}] Running ByteSpanBench (16,384 x 300 = 4,915,200 64B frames) & DmaPacketBench (5M 64B packets)...", flush=True)
        b["byteSpanBench_extract_300"] = bench_exe(bin_dir, "byteSpanBench", ["extract", "300"], r)
        b["byteSpanBench_span_300"] = bench_exe(bin_dir, "byteSpanBench", ["span", "300"], r)
        b["dmaPacketBench_copy_5m"] = bench_exe(bin_dir, "dmaPacketBench", ["copy", "5000000"], r)
        b["dmaPacketBench_dmabuf_5m"] = bench_exe(bin_dir, "dmaPacketBench", ["dmabuf", "5000000"], r)

        print(f"[{args.label}] Running SharedRead (k=1,2,4 owned/persistent/borrowed, 5M iters)...", flush=True)
        for k in ("1", "2", "4"):
            for mode in ("owned", "persistent", "borrowed"):
                b[f"sharedRead_{mode}_k{k}"] = bench_exe(bin_dir, "sharedRead", [k, mode, "5000000"], r)

        print(f"[{args.label}] Running ParallelU64, ParallelOwned & ParallelTaskUnique (N=6 capBits=22, k=1,2,4)...", flush=True)
        for k in ("1", "2", "4"):
            b[f"parallelU64_seq_k{k}"] = bench_exe(bin_dir, "parallelU64", ["6", "22", k, "seq"], r)
            b[f"parallelU64_task_k{k}"] = bench_exe(bin_dir, "parallelU64", ["6", "22", k, "task"], r)
            b[f"parallelOwned_k{k}"] = bench_exe(bin_dir, "parallelOwned", ["6", "22", k], r)
            b[f"parallelTaskUnique_k{k}"] = bench_exe(bin_dir, "parallelTaskUnique", ["6", "22", k], r, env=env_abort)

        print(f"[{args.label}] Running TaskTransferBench (32 MB x 20 dedicated hops)...", flush=True)
        b["taskTransfer_unique_32mb_20"] = bench_exe(bin_dir, "taskTransferBench", ["unique", "32", "20"], r, env=env_abort)
        b["taskTransfer_stock_32mb_20"] = bench_exe(bin_dir, "taskTransferBench", ["stock", "32", "20"], r)

    print(f"[{args.label}] Verifying ByteArray.markLinear + LEAN_ABORT_ON_NONLINEAR=1...", flush=True)
    p_ok = run_cmd([str(bin_dir / "markLinearCheck"), "inplace"], env=env_abort, check=False)
    p_fail = run_cmd([str(bin_dir / "markLinearCheck"), "shared"], env=env_abort, check=False)
    report["mark_linear"] = {
        "inplace_exit": p_ok.returncode,
        "inplace_stdout": p_ok.stdout.strip(),
        "shared_exit": p_fail.returncode,
        "shared_stderr": p_fail.stderr.strip(),
        "passed": p_ok.returncode == 0 and p_fail.returncode != 0,
    }

    print(f"[{args.label}] Verifying SneakBoxCheck (#25 ExpandResetReuse soundness)...", flush=True)
    p_sb = run_cmd([str(bin_dir / "sneakBoxCheck")], check=False)
    report["sneak_box_check"] = {
        "exit": p_sb.returncode,
        "stdout": p_sb.stdout.strip(),
        "stderr": p_sb.stderr.strip(),
        "passed": p_sb.returncode == 0 and "pa=(5,15)" in p_sb.stdout,
    }

    if not args.skip_neg:
        print(f"[{args.label}] Verifying compile-time negative controls (neg/)...", flush=True)
        report["negative_controls"] = verify_negative_controls()

    out_path = Path(args.out)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(report, indent=2) + "\n")
    print(f"[{args.label}] Wrote {out_path}", flush=True)

    # Fail closed if any verification gate failed
    failures = []
    if not report["mark_linear"]["passed"]:
        failures.append("mark_linear")
    if not report["sneak_box_check"]["passed"]:
        failures.append("sneak_box_check")
    if not args.skip_neg:
        nc = report["negative_controls"]
        if not nc["PackedProvedSharedUniqueNeg"]["rejected"]:
            failures.append("neg/PackedProvedSharedUniqueNeg.lean")
        if not nc["TaskTransferNeg"]["rejected"]:
            failures.append("neg/TaskTransferNeg.lean")
        if not nc["SharedReadEscapeNeg"]["passed"]:
            failures.append("neg/SharedReadEscapeNeg.lean")
        if not nc["DmaBufDoubleUseNeg"]["rejected"]:
            failures.append("neg/DmaBufDoubleUseNeg.lean")
    if failures:
        print(f"[{args.label}] VERIFICATION FAILED: {', '.join(failures)}", file=sys.stderr)
        sys.exit(1)


if __name__ == "__main__":
    main()
