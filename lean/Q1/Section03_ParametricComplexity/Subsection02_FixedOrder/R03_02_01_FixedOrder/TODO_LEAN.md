# TODO_LEAN：03.02.01 固定阶判定与多项式时间上界

- 状态：**partial**
- 未完成：位长账本：`D`（选择式或显式 Cramer）的高度、矩阵增广与 Gram 方程的系数高度、总位成本。
- 为什么没有完成：现有 `exists_rat_rowPair_annihilator` 只给出“存在某个有理 `D`”，来自商空间选择；`exists_chartPoly_rat` 已把 `exists_rat_rowPair_annihilator` 的 `D` 接到 `chartPoly` 并验证求值；但 `D` 仍是选择式，不是从 `exists_chart_data_bounded` 的 Cramer 核基具体构造，且 `D`、右端、多项式系数的位长尚未接到一起。
- 需要的帮助（Lean 框架/方法）：
  - 提供“有理零空间基 → 零化子矩阵”的构造模板（Cramer/余子式 + 清分母）；
  - 提供 `exists_chart_data_bounded` 的补基输出到 `D` 的桥接接口；
  - 给出位长账本的统一模板（逐矩阵/逐多项式相加，最后取 max），避免手工追常数。
- 验收：`lake build ...R03_02_01...Main` 通过；实际 `D` 与位长声明有 `#print axioms`；文档 §3.2 与 registry 同步。

数学内容见 `docs/成果/03_参数化与复杂度/03.02_固定阶多项式判定/03.02.01_固定阶判定与多项式时间上界.md`。

## 对现有问题的回复

设实际行对堆叠矩阵为 M，并先固定欲表示的零化条件方向。若要 `ker D = range M`，在转置矩阵的核内取基向量作 D 的行。选秩阶非零子式，把每个自由坐标依次设成单位向量，主元块用伴随矩阵求解；乘同一非零主子式即可得到整数行。证明零化、自由块独立及行数等于余维，再由包含与维数相等得核等式。秩零、余维零也应返回对应尺寸的矩阵。将该 D 代入 `ChartEntries.lean` 的 `chartLhs_D_single`，用 `ChartLinearSystem.lean` 的 `fixed_order_charts_iff` 接判定；高度由参与的子式阶数和原矩阵清分母高度控制。

## 详细问题与期望帮助

**问题。** `chartPoly`、`chartPoly_eval`、`chartPoly_totalDegree_le_one` 已完成；`exists_chartPoly_rat` 用 `exists_rat_rowPair_annihilator` 给出了 `D` 的存在性，但 `D` 是选择式，不是从 `exists_chart_data_bounded` 的核基/补基具体构造的。剩下的位长账本要同时覆盖：
- `D` 的条目高度（Cramer 核基/零化子）；
- 右端 `h⁰,g⁰`；
- 矩阵增广的行列数与 Gram 方程的系数高度；
- 总位成本。

**期望帮助。** 希望提供一个“有理零空间基 → 零化子矩阵”的 Lean 构造模板：取秩阶非零子式，主元块用伴随矩阵求逆，乘公共主子式得到整数 `D`；并给出每一步的位长界。若已有 `exists_chart_data_bounded` 的补基输出可直接转成 `D`，请给出桥接引理的目标签名。位长账本方面，希望有逐矩阵/逐多项式相加再取 max 的模板，避免手工追常数。

**不要的替代。** 不接受把 `D` 的高度或增广/Gram 位长作为显式假设；这些是本文档 Claim 2/5 的内容。

## 针对详细问题的解答

`exists_chart_data_bounded` 的输出 AV 已给 `rowSpace AV = rowSpace AT ⊓ pairSpace (rowSpace AS)` 及逐条目界；它的 K 是堆叠转置的核，不能直接当作 D。若图卡的被测行空间是该交，取 AV 的独立枢轴列集 J，令 P=AV[:,J]。每个非枢轴列 t 构造核向量，令自由块为 det(P)·eₜ、枢轴块为 −adj(P)·AV[:,t]。用 `AV * v = 0` 和自由块对角非零证明这些向量组成右核基；转置排列成 D，并经 `Fin (k+k) ≃ Fin k ⊕ Fin k` 重编号。清分母后每项都是秩阶子式（Cramer 换列），将 AV 的已证高度传给子式界。若被测空间不同，先证明它与构造所用矩阵的行空间相等。
