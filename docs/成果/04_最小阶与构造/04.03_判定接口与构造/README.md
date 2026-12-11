# 04.03 判定接口与构造

## 本节成果

- **04.03.01 判定接口与最小阶二分。**
  - 若 $\mathrm{DEC}(q)$ 可在时间 $T(q)$ 内判定，则算法 1（窗口 $[q^-,q^+]$ 上的二分）用 $1+\lceil\log_2(q^+-q^-+1)\rceil$ 次调用返回窗口内最小可行阶；由 Corollary 1（上端换成 $\min(q^+,r_0+2\ell)$）得 $O(\log(\ell+2))$；无可行阶时返回 $+\infty$。
  - 若 $q_{\min}\le q^+$，二分返回 $q_{\min}$；否则返回 $+\infty$（有界范围内无可行阶）。
  - 构造（FIND、$R$ 的提升）不在本条，由 04.03.02 承担。
- **04.03.02 最小阶观测器的构造。**
  - 给定有理输入，行槽模型下的 $\mathrm{FIND}(q_{\min})$ 返回最小阶设计的精确实代数形式，或无解时返回 $\bot$；行满秩与输出独立模型见推论。
  - 运行时间与总输出位长界在
    $$
    \exp\bigl(O(\ell^2\log(\ell+2))\bigr)\operatorname{poly}(\mathcal L).
    $$
  - 结论条件于 Basu–Pollack–Roy 型精确半代数采样接口。

## 接口

| Result | Lean 模块 | 主要声明 |
|---|---|---|
| 04.03.01 | `lean/Q1/Section04_MinimalOrder/Subsection03_Construction/R04_03_01_Construction/Main.lean` | `boundedBinarySearch_spec`、`boundedBinarySearch_calls_le_of_cap`、`boundedBinarySearch_qMin` |
| 04.03.02 | `lean/Q1/Section04_MinimalOrder/Subsection03_Construction/R04_03_02_Construction/Main.lean` | 图卡采样、行空间逐行提升与位成本相关声明 |

- 04.03.01 的二分框架与 `DEC`/`qMin` 接入已验证；与 $q^\pm$ 窗口及既有最小阶接口的对接未形式化。
- 04.03.02 的行空间逐行提升已验证；精确采样与位成本待形式化。

- Subsection Tools：暂无
- Lean 入口：`lean/Q1/Section04_MinimalOrder/Subsection03_Construction/Main.lean`

## 依赖

- **04.03.01**：依赖 04.01.01 的单调性与 $t_{\min}\le2\ell$，以及 04.02.01 的最小阶接口。
- **04.03.02**：依赖 00.02.02 的可实现性、02.04.02 的图卡基、02.04.03 的压缩数据位长、03.01.04 的系数位长、03.03.01 的图卡与 04.03.01 的 OPT。
