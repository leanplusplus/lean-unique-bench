/-
Copyright (c) 2026 Tengji Zhang (odysseus0/lean-model-checker-perf)
Modifications for leanplusplus/lean4 benchmark suite (issue #22).
Licensed under the Apache License, Version 2.0.
-/
import Lake
open Lake DSL

package lnppBench where
  buildType := .release

@[default_target]
lean_lib LnppCompat where
  moreLeancArgs := #["-O3", "-DNDEBUG"]

@[default_target]
lean_lib PackedLoopCompat where
  moreLeancArgs := #["-O3", "-DNDEBUG"]

@[default_target]
lean_lib PackedLoopUnique where
  moreLeancArgs := #["-O3", "-DNDEBUG"]

@[default_target]
lean_lib PackedLoopUnboxed where
  moreLeancArgs := #["-O3", "-DNDEBUG"]

@[default_target]
lean_exe packedProvedShared where
  root := `PackedProvedShared
  moreLeancArgs := #["-O3", "-DNDEBUG"]

@[default_target]
lean_exe packedProvedInPlace where
  root := `PackedProvedInPlace
  moreLeancArgs := #["-O3", "-DNDEBUG"]

@[default_target]
lean_exe packedProvedInPlaceUnique where
  root := `PackedProvedInPlaceUnique
  moreLeancArgs := #["-O3", "-DNDEBUG"]

@[default_target]
lean_exe packedProvedUnboxed where
  root := `PackedProvedUnboxed
  moreLeancArgs := #["-O3", "-DNDEBUG"]

@[default_target]
lean_exe packedU64 where
  root := `PackedU64
  moreLeancArgs := #["-O3", "-DNDEBUG"]

@[default_target]
lean_exe packedPair where
  root := `PackedPair
  moreLeancArgs := #["-O3", "-DNDEBUG"]

@[default_target]
lean_exe packedPairStep where
  root := `PackedPairStep
  moreLeancArgs := #["-O3", "-DNDEBUG"]

@[default_target]
lean_exe packedPairUnboxed where
  root := `PackedPairUnboxed
  moreLeancArgs := #["-O3", "-DNDEBUG"]

@[default_target]
lean_exe byteSpanBench where
  root := `ByteSpanBench
  moreLeancArgs := #["-O3", "-DNDEBUG"]

@[default_target]
lean_exe dmaPacketBench where
  root := `DmaPacketBench
  moreLeancArgs := #["-O3", "-DNDEBUG"]

@[default_target]
lean_exe tupleLoopBoxes where
  root := `TupleLoopBoxes
  moreLeancArgs := #["-O3", "-DNDEBUG"]

@[default_target]
lean_exe sharedRead where
  root := `SharedRead
  moreLeancArgs := #["-O3", "-DNDEBUG"]

@[default_target]
lean_exe parallelU64 where
  root := `ParallelU64
  moreLeancArgs := #["-O3", "-DNDEBUG"]

@[default_target]
lean_exe parallelOwned where
  root := `ParallelOwned
  moreLeancArgs := #["-O3", "-DNDEBUG"]

@[default_target]
lean_exe parallelTaskUnique where
  root := `ParallelTaskUnique
  moreLeancArgs := #["-O3", "-DNDEBUG"]

@[default_target]
lean_exe taskTransferBench where
  root := `TaskTransferBench
  moreLeancArgs := #["-O3", "-DNDEBUG"]

@[default_target]
lean_exe markLinearCheck where
  root := `MarkLinearCheck
  moreLeancArgs := #["-O3", "-DNDEBUG"]

@[default_target]
lean_exe sneakBoxCheck where
  root := `SneakBoxCheck
  moreLeancArgs := #["-O3", "-DNDEBUG"]
