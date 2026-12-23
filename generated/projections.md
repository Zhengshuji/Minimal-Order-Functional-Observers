# 02.01.02 · 从数学规格到证明

[蓝图](../blueprint/Projections.md) · [类型与公理检查](../lean/Q1/Audit/Projections.lean)

下表只记录映射。编译和公理检查由独立构建执行。

<a id="projection.data"></a>

[定义](../lean/Q1/LinearAlgebra/RowPair/Definitions.lean)

- <a id="projection.condA"></a>§3.5 $(5a)$ 的投影形式 · [命题](../lean/Q1/LinearAlgebra/RowPair/Statements.lean#L18) · [证明](../lean/Q1/LinearAlgebra/RowPair/Proofs/Projections.lean#L17) · `condA_via_W` · 依赖 [compression.algebraic](compression.md#compression.algebraic)
- <a id="projection.condB"></a>§3.6 $(5b)$ 的投影形式 · [命题](../lean/Q1/LinearAlgebra/RowPair/Statements.lean#L26) · [证明](../lean/Q1/LinearAlgebra/RowPair/Proofs/Projections.lean#L31) · `condB_via_W` · 依赖 [compression.spectral](compression.md#compression.spectral)
- <a id="projection.key"></a>§3.7 关键等式 $\pi_1(W)=\pi_2(W)=\pi_\lambda(W)=U$ · [命题](../lean/Q1/LinearAlgebra/RowPair/Statements.lean#L35) · [证明](../lean/Q1/LinearAlgebra/RowPair/Proofs/Projections.lean#L45) · `pi1_eq_pi2_eq_piLam_iff` · 依赖 [projection.condA](#projection.condA)、[projection.condB](#projection.condB)、[compression.factor](compression.md#compression.factor)
- <a id="projection.infinity"></a>§3.8 含 $\pi_\infty$ 的等价形式 · [命题](../lean/Q1/LinearAlgebra/RowPair/Statements.lean#L45) · [证明](../lean/Q1/LinearAlgebra/RowPair/Proofs/Derived.lean#L13) · `projections_eq_U_iff` · 依赖 [projection.key](#projection.key)
