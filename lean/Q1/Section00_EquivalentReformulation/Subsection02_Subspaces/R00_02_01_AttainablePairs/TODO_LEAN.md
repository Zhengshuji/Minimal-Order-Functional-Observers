# TODO_LEAN：00.02.01 可达行对与坐标计数

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/Section00_EquivalentReformulation/Subsection02_Subspaces/00.02.01_可达行对与坐标计数.md`。

- 当前状态：**partial**
- 已形式化：9 行；待补：0 行

## 已形式化

- 行对映射（共享）与行对空间 ｜ `RankIdentity.pairMap`（00.01.01）/ `Auxiliary.lean` 的 `freePairSpace`、`mem_freePairSpace_iff` ｜ 已形式化（抽象线性映射形式）
- Claim 1（行对落在 $\mathcal T$） ｜ `Auxiliary.lean` / `mem_freePairSpace_iff` ｜ 已形式化（抽象形式）
- Claim 2（$\kappa_{\mathrm{obs}}=r\,d_0$） ｜ `Auxiliary.lean` / `kappaObs`、`kappaObs_eq_mul_freePairSpace` ｜ 已形式化
- Claim 3 之 $k\le d_0$ ｜ `Auxiliary.lean` / `finrank_le_freePairSpace_of_surjective` ｜ 已形式化（满射版本）
- Claim 3 之 $d_0\le r\,d_0$（$r\ge1$） ｜ `Main.lean` / `attainable_pairs`（第 4 部分） ｜ 已形式化
- Claim 3 之 $d_0\le2k$ ｜ `Auxiliary.lean` / `finrank_freePairSpace_le_two_mul` ｜ 已形式化
- Claim 3 的矩阵桥（$\mathcal T=\operatorname{row}[N\ \ AN]$） ｜ `MatrixBridge.lean` / `freePairSpace_eq_map_rowPairSpace` ｜ 已形式化
- Claim 4（基变换） ｜ `BasisChange.lean` / `rowMul_mul`、`rowMulEquiv`、`finrank_freePairSpace_basis_change` ｜ 已形式化
- Main Theorem（三部分打包） ｜ `Main.lean` / `attainable_pairs` ｜ 已形式化（抽象形式）

## 待补的 Lean 内容

- 3.2 表未列出逐条缺口；见 registry 的 missing 与 §4.2。

## registry 登记的缺口

- 唯一坐标表示（T ≅ K^{d0}，每个行对的坐标唯一）
- 矩阵版本主定理（attainable_pairs 的矩阵实例化）
- 基变换的精确行空间等式（T' = T·diag(Q,Q)）

## 已知困难与边界（摘自 §4.2）

- **$r=0$。** 此时 $\kappa_{\mathrm{obs}}=0$；"用 $0$ 个坐标表示 $0$ 行"平凡成立，但本条把 $r=0$ 排除在计数结论之外，单独处理（见 4.2）。
- **$N$ 的选取。** 换基 $N\mapsto NQ$ 会把 $\mathcal T$ 变成 $\mathcal T\operatorname{diag}(Q,Q)$，一般不是同一个子空间；$d_0$ 与 $\kappa_{\mathrm{obs}}$ 不随基改变（Claim 4）。
- **$d_0\le2k$。** 由 $\mathcal T\subseteq\mathbb R^{2k}$ 直接得到；Claim 3 的证明只显式写出 $k\le d_0$ 与 $d_0\le r\,d_0$。
- 本条只给行对的包含关系与坐标计数，不涉及 (5a)(5b) 的可行性判据。
- $\kappa_{\mathrm{obs}}$ 是**坐标数**，不是像的维数：许多 $R$ 给出同一族行对。
- **不是"与 $n$ 无关"。** $d_0\le2k$，而 $k\le n$ 仍可能随 $n$ 增长；压缩去掉的是"每行 $n$ 个坐标"的多余自由度，不是对 $n$ 的依赖。

## 验收标准

- `lake build Q1.Section05_FibreGeometry.Main`（或对应 Section 入口）通过；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`check_structure.py`、`check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。
