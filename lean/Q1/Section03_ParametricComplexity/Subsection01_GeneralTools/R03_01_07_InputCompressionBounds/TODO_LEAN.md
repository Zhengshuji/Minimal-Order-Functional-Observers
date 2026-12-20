# TODO：03.01.07 输入派生数据与压缩数据的显式位长界

纸面完整；Lean 部分形式化。当前状态为旧的 `L02.04.03` 迁移到 `03.01.07`，仍缺：

- 整数核基的 3n 界、整数零化子的 3n(n+1) 界；
- 输入派生数据 AN、M_pair 的 (3n+2) 界，以及 H0、H_A0 的 (3n+4) 界；
- 整数行基 R_U 的 2L 界；
- 共同分母 d_A、d_L d_A 的统一装配与边界情形复核。

已有：位长算术基础通过依赖 `L02.04.02` 使用；迁入的 `Claim15Arithmetic`、`BareissBase`、`InputProducts`、`PairBounds`、`InputDerivedBitLength`、`ExpansionBounds` 提供旧 240/47 系列界、有理基界和压缩行对界。旧 `L02.04.03` 当前仍保留为上游，完成上述装配后可移除。
