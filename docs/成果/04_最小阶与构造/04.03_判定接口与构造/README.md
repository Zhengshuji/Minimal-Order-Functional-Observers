# 04.03 判定接口与构造

## 本节成果

- **04.03.01 判定接口与最小阶二分。**
  - 若 $\mathrm{DEC}^{\mathrm{orig}}(q)$ 可在时间 $T(q)$ 内判定，则
    $$
    t_{\min}=q_{\min}-r_0
    $$
    可用 $O(\log(\ell+2))$ 次 DEC 调用算出；不可行时返回 $+\infty$。
  - 对可行 $L$，$\operatorname{row}L\subseteq\mathcal O_C$；这是复谱条件的结果。
  - 给定被接受的阶与实现它的子空间 $W$，可解 $t$ 个相容线性系统得到 $R$。
- **04.03.02 最小阶观测器的构造。**
  - 给定有理输入，$\mathrm{FIND}(q_{\min})$ 返回最小阶设计的精确实代数形式，或无解时返回 $\bot$。
  - 运行时间与总输出位长界在
    $$
    \exp\bigl(O(\ell^2\log(\ell+2))\bigr)\operatorname{poly}(\mathcal L).
    $$
  - 结论条件于 Basu–Pollack–Roy 型精确半代数采样接口。

## 接口

| Result | Lean 模块 | 主要声明 |
|---|---|---|
| 04.03.01 | `lean/Q1/Section04_MinimalOrder/Subsection03_Construction/R04_03_01_Construction/Main.lean` | `DEC`、二分查询界与行提升相关声明 |
| 04.03.02 | `lean/Q1/Section04_MinimalOrder/Subsection03_Construction/R04_03_02_Construction/Main.lean` | 图卡采样、行空间逐行提升与位成本相关声明 |

- 04.03.01 的二分与行提升已验证。
- 04.03.02 的行空间逐行提升已验证；精确采样与位成本待形式化。

- Subsection Tools：暂无
- Lean 入口：`lean/Q1/Section04_MinimalOrder/Subsection03_Construction/Main.lean`

## 依赖

- **04.03.01**：依赖 04.01.01 的补零单调性/饱和性、00.02.02 的实现性、00.03.02 的结构界。
- **04.03.02**：依赖 03.03.01 的图卡、04.03.01 的 OPT，以及 Basu–Pollack–Roy 精确采样接口。
