# 03.02 固定阶多项式判定

## 本节成果

- **03.02.01 固定阶判定与多项式时间上界。** 对每个固定的阶 $q$，$\mathrm{DEC}_q$ 可在 $\mathcal L^{O(q^2)}$ 位操作内确定性判定；这是以 $q$ 为参数的 XP 上界，不是 FPT。
- 方法：先压缩，再按 $(\omega,J)$ 枚举图卡；每个图卡的变量数为 $O(q^2)$，与 $n$ 无关；图卡数为 $\mathcal L^{2q}$，乘上单卡代价得 $\mathcal L^{O(q^2)}$。
- 结论条件于 Renegar 型实代数判定后端及其对系数位长的多项式界；本条不实现该后端。

## 接口

| Result | Lean 模块 | 主要声明 |
|---|---|---|
| 03.02.01 | `lean/Q1/Section03_ParametricComplexity/Subsection02_FixedOrder/R03_02_01_FixedOrder/Main.lean` | `chart_count_le`、`chart_count_le_pow`、`exp_compose`、`exists_pivot_factorization`、`rank_pencil_of_identity_pivot`、`BetaWitness.le_L_pow` |

- 图卡计数、基列分解与逐频率秩保持已验证；整体位复杂度与主定理的 Lean 装配待完成。
- `BetaWitness.le_L_pow` 是条件性声明：前提已含 $\beta$ 的界，只推出 $\beta\le240\mathcal L^7$。

- Subsection Tools：暂无
- Lean 入口：`lean/Q1/Section03_ParametricComplexity/Subsection02_FixedOrder/Main.lean`

## 依赖

- **03.02.01**：依赖 03.01.02 的固定阶系统 $\beta_\Phi$ 界，以及 02.03.02 的 Gram 证书、02.02.03 的 Cauchy–Binet 压缩。
- **后继**：03.03.01 的 FPT 上界与 03.03.02 的时间界都复用本节的图卡计数与单卡代价。
- 外部条件：Renegar 型实代数判定后端。
