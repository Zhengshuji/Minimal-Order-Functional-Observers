# Section 02 · LeanArchitect 依赖

按稳定标签排列。两列分别来自 LeanArchitect 对陈述和证明的推断，包含注解指定的依赖。

| 节点 | 陈述依赖 | 证明依赖 |
|---|---|---|
| [compression.algebraic](section02.md#compression.algebraic) | [def.rowSpace](foundations.md#def.rowSpace) | — |
| [compression.factor](section02.md#compression.factor) | — | [def.rowSpace](foundations.md#def.rowSpace) |
| [compression.inverse](section02.md#compression.inverse) | [def.rowSpace](foundations.md#def.rowSpace) | — |
| [compression.lift](section02.md#compression.lift) | [def.pairMatrix](section02.md#def.pairMatrix)、[def.rowSpace](foundations.md#def.rowSpace) | — |
| [compression.nonunique](section02.md#compression.nonunique) | [def.rowSpace](foundations.md#def.rowSpace) | — |
| [compression.spectral](section02.md#compression.spectral) | [def.pencil](section02.md#def.pencil) | [def.rowSpace](foundations.md#def.rowSpace) |
| [compression.stack](section02.md#compression.stack) | — | — |
| [compression.zero](section02.md#compression.zero) | — | [def.pencil](section02.md#def.pencil)、[def.rowSpace](foundations.md#def.rowSpace) |
| [coordinate.algebraic](section02.md#coordinate.algebraic) | — | — |
| [coordinate.nonunique](section02.md#coordinate.nonunique) | [def.pencil](section02.md#def.pencil) | [coordinate.recover](section02.md#coordinate.recover) |
| [coordinate.pencil](section02.md#coordinate.pencil) | — | — |
| [coordinate.pencilQ](section02.md#coordinate.pencilQ) | — | — |
| [coordinate.rankPencil](section02.md#coordinate.rankPencil) | — | [coordinate.pencil](section02.md#coordinate.pencil) |
| [coordinate.recover](section02.md#coordinate.recover) | [def.pencil](section02.md#def.pencil) | [def.rowSpace](foundations.md#def.rowSpace) |
| [coordinate.recoverRows](section02.md#coordinate.recoverRows) | [def.pairMatrix](section02.md#def.pairMatrix)、[def.pencil](section02.md#def.pencil)、[def.recoveredFreeRows](section02.md#def.recoveredFreeRows)、[def.rowSpace](foundations.md#def.rowSpace) | [compression.inverse](section02.md#compression.inverse)、[coordinate.recover](section02.md#coordinate.recover) |
| [coordinate.spectral](section02.md#coordinate.spectral) | — | [coordinate.rankPencil](section02.md#coordinate.rankPencil) |
| [def.CompressionData](section02.md#def.CompressionData) | — | — |
| [def.FullColumnRankReduction](section02.md#def.FullColumnRankReduction) | — | — |
| [def.compressedPairSpace](section02.md#def.compressedPairSpace) | [def.pairRowSpace](section02.md#def.pairRowSpace) | — |
| [def.compressionOf](section02.md#def.compressionOf) | [def.CompressionData](section02.md#def.CompressionData) | — |
| [def.kernelBasisMatrix](section02.md#def.kernelBasisMatrix) | — | — |
| [def.pairMatrix](section02.md#def.pairMatrix) | — | — |
| [def.pairRowMap](section02.md#def.pairRowMap) | — | — |
| [def.pairRowSpace](section02.md#def.pairRowSpace) | — | — |
| [def.pairSpace](section02.md#def.pairSpace) | [def.pairRowSpace](section02.md#def.pairRowSpace) | — |
| [def.pencil](section02.md#def.pencil) | — | — |
| [def.pi1](section02.md#def.pi1) | — | — |
| [def.pi2](section02.md#def.pi2) | — | — |
| [def.piInf](section02.md#def.piInf) | [def.pi1](section02.md#def.pi1) | — |
| [def.piLam](section02.md#def.piLam) | — | — |
| [def.projectionU](section02.md#def.projectionU) | [def.compressedPairSpace](section02.md#def.compressedPairSpace)、[def.pi1](section02.md#def.pi1) | — |
| [def.recoveredFreeRows](section02.md#def.recoveredFreeRows) | — | — |
| [def.targetRowSpace](section02.md#def.targetRowSpace) | [def.rowSpace](foundations.md#def.rowSpace) | — |
| [projection.condA](section02.md#projection.condA) | [def.pairRowSpace](section02.md#def.pairRowSpace)、[def.pi1](section02.md#def.pi1)、[def.pi2](section02.md#def.pi2) | [compression.algebraic](section02.md#compression.algebraic)、[def.rowSpace](foundations.md#def.rowSpace) |
| [projection.condB](section02.md#projection.condB) | [def.pairRowSpace](section02.md#def.pairRowSpace)、[def.pi1](section02.md#def.pi1)、[def.piLam](section02.md#def.piLam) | [compression.spectral](section02.md#compression.spectral)、[def.pencil](section02.md#def.pencil)、[def.rowSpace](foundations.md#def.rowSpace) |
| [projection.infinity](section02.md#projection.infinity) | [def.compressedPairSpace](section02.md#def.compressedPairSpace)、[def.piInf](section02.md#def.piInf)、[def.piLam](section02.md#def.piLam)、[def.projectionU](section02.md#def.projectionU) | [def.pairRowSpace](section02.md#def.pairRowSpace)、[def.pi1](section02.md#def.pi1)、[def.pi2](section02.md#def.pi2)、[projection.key](section02.md#projection.key) |
| [projection.key](section02.md#projection.key) | [def.pairRowSpace](section02.md#def.pairRowSpace)、[def.pi1](section02.md#def.pi1)、[def.pi2](section02.md#def.pi2)、[def.piLam](section02.md#def.piLam) | [compression.factor](section02.md#compression.factor)、[def.pencil](section02.md#def.pencil)、[def.rowSpace](foundations.md#def.rowSpace)、[projection.condA](section02.md#projection.condA)、[projection.condB](section02.md#projection.condB) |
| [target.combine](section02.md#target.combine) | [def.pencil](section02.md#def.pencil) | [def.rowSpace](foundations.md#def.rowSpace) |
| [target.combined_recovery](section02.md#target.combined_recovery) | — | — |
| [target.coordinates](section02.md#target.coordinates) | [def.pencil](section02.md#def.pencil)、[def.rowSpace](foundations.md#def.rowSpace)、[def.targetRowSpace](section02.md#def.targetRowSpace) | [target.rows_eq_subset](section02.md#target.rows_eq_subset) |
| [target.nonunique](section02.md#target.nonunique) | — | — |
| [target.recovery](section02.md#target.recovery) | — | — |
| [target.rows_eq_subset](section02.md#target.rows_eq_subset) | [def.pencil](section02.md#def.pencil)、[def.rowSpace](foundations.md#def.rowSpace)、[def.targetRowSpace](section02.md#def.targetRowSpace) | — |
