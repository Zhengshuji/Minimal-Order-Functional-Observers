# 04.01 最小阶定理

## 本节成果

- **04.01.01 最小阶定理与饱和。**
  - 行槽模型下，可行阶集合向上封闭：在 $L$ 下方补零行不改变可行性。
  - 自由行数达到 $m=\dim(\mathcal T_{\mathrm{pair}}/W_0)$ 后，可行性不再变化（饱和）。
  - 最小阶由可行压缩行空间的最小相对维数决定：
    $$
    q_{\min}=r_0+t_{\min},\qquad t_{\min}=\min\{t(W):W\text{ 可行}\},
    $$
    并有 $t_{\min}\le2\ell$。上述单调性只属于行槽模型，不直接适用于原始行满秩问题。

## 接口

| Result | Lean 模块 | 主要声明 |
|---|---|---|
| 04.01.01 | `lean/Q1/Section04_MinimalOrder/Subsection01_MinimalOrderTheorem/R04_01_01_MinimalOrderTheorem/Main.lean` | `DEC`、`DEC_succ`、`fromRows_zero_mul`、`fromRows_zero_pencil`、`rowSpace_fromRows_zero`、`rank_fromRows_zero`、`rawConditions_congr` |

- 补零、秩不变式、单调性与饱和性已有 Lean 结果。
- Theorem 3 的公式、上界与可达性已形式化；与 DP 可达维数、构造流程的端到端接入仍为部分形式化。

- Subsection Tools：暂无
- Lean 入口：`lean/Q1/Section04_MinimalOrder/Subsection01_MinimalOrderTheorem/Main.lean`

## 依赖

- **04.01.01**：依赖 00.02.02 的夹逼/可实现性、00.03.01 的投影条件与 00.03.02 的结构界。
- **后继**：04.02.01/04.02.02 用本节的 $t_{\min},q_{\min}$ 定义谱下界与紧性；04.03.01 用补零单调性做最小阶二分。
