# TODO_LEAN：03.01.01 系数规模界与显式规模核算

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/03_参数化与复杂度/03.01_规模界/03.01.01_系数规模界.md`。

- 当前状态：**partial**。03.01.01 §3.1 的纸面证明已给出实际构造，保留 8n、23n²、56n³、240 四个界。
- 已经验证：`ExplicitChartBounds.lean` 中 `prescribed_pair_numerator_bitLen_le`、`candidate_pair_numerator_bitLen_le` 给出规定行和候选基的实际整数矩阵乘积界。`fixedPivotBeta_of_expansion`、`grassmannBeta_of_expansion` 从整系数乘积、项数和系数提取推出上界。它们仍需接上实际两套系统的展开。

补充已验证：`input_compressedPair_annihilator_bound` 从 $A,C$ 的高度得到实际 $[N\mid AN]$ 的零化子与 $112n^4\mathcal L$ 界。`hM_le` 原来针对纵拼接的方块，实际横拼接由 `compressedPairMatrix_bitLen_le` 覆盖。

## 待补的 Lean 内容

1. 核基与选行。02.04.01 的 `exists_chart_data_bounded` 已装配有理基与交空间，使用符号位长 `tauM`。本节取其整数公共分母路线，仍需验证更紧的具体预算。取 `InputProducts` 的公共分母和 `RationalBasis` 的核基构造。将核基乘枢轴子式，验证各条目为 Cramer 替换子式。对 $uT=(vS_*,wS_*)$ 用同一构造，并由 `candidate_pair_numerator_bitLen_le` 推到候选行。补基直接选原始独立行，使界能逐条继承。证明 $S$ 的枢轴坐标限制是线性同构。
2. 固定阶系统。在 03.02.01 的 `chartMatrix` 定义附近构造整数多项式扩充矩阵。对规定行同时缩放矩阵行和右端，保持 `chartRankTest` 的两个秩。把 $t$ 阶和 $t+1$ 阶子式平方和展开为 `fixedPivotBeta_of_expansion` 的参数，证明项数、因子数和高度三个前提。
3. 固定参数系统。构造 $H(Y),G(Y)$ 的整数仿射条目，在多项式层接入 `MinorLambdaCoeff` 和 `MinorEnum`，连同窗口移位和证书变量得到 `grassmannBeta_of_expansion` 所需的预算。
4. 零自由行。`rational_fullMinorWindow_gram_bitLen_le` 已对包含最高次系数的完整窗口验证共同分母增量。将已有极大子式枚举和实际 $H=L_0N$、$H_A=L_0AN$ 装配为同一声明。

## 已知困难与边界（摘自 §4.1/§4.2）

- Claim 4 在 r=0 时的输入侧已完成：任意有理输入的 λ-系数分母整除 `(H.den·H_A.den)^ω`，位长 `≤ 22n³L + ω·size(H.den·H_A.den)`（`RatPencilRational.lean`）。剩余的 Claim 4 缺口是极大子式枚举（`ri, ci` 目前是任意选取，不是全部子式的遍历）与把 `H = L₀N`、`H_A = L₀AN` 代入的建模。本轮新增的展开界与实际两套系统的装配范围见上。
- 极大子式的界依赖显式选取的枢轴集 $I,J$；若只给存在性，位长界仍是构造性的，但常数会不同。
- Claim 6 的 $O(n^{21}\mathcal L^2)$ 依赖"中间量是整数、除法精确整除"；改变消元策略会改变指数。
- 本条不估计实系数输入的清分母代价；输入按有理数据处理。

## 验收标准

- `lake build Q1.Section03_ParametricComplexity.Subsection01_SizeBounds.R03_01_01_CoefficientSize.Main` 通过（或对应 Section 入口）；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`scripts/check_structure.py`、`scripts/lean/check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。

## 从已有声明接续

沿输入有理基、图卡仿射条目、窗口系数、Gram 条目的顺序传递次数和位长。先对有限和建立项数导致的对数增长，再实例化 gramEntry_bitLen_le_of_rows_log；最终常数须使用同一个输入长度定义。

## 分步实现与验证

1. **先拆出可独立验证的引理**

   先将 `InputDerivedBitLength.lean` 中的实际声明列入中间链，使用已有输入高度引理逐个计算 `[C;CA]`、N、AN、`[N AN]`、D。乘法成本拆成有限和和逐项分子/分母；统一使用共分母时额外证明全体分母整除它。

2. **衔接到本成果的核心证明**

   用 `Matrix.det_apply` 对排列求和。每项表示成 `MvPolynomial.C c * ∏ ...`，对次数用 `totalDegree_mul` 型不等式，对支持用乘积的指数集合包含证明。提取频率次数前先把 λ 与 X、G 的索引分开，否则二者的次数混算。

3. **收束到可验收的声明**

   先给每个 Gram 系数的实际求和项数，再用 `gramEntry_bitLen_le_of_rows_log`。写出 `β` 是清分母后全部系数高度的最大值，对每种方程逐个证明界后取共同上界；最终常数用 `omega`/`nlinarith` 消去小规模项并保留分支假设。

4. **逐层检查**

   在 `lean/` 下先运行 `lake env lean <新增证明文件的相对路径>`，确认当前子引理单独通过；把新增模块导入成果入口后运行 `lake build Q1.Section03_ParametricComplexity.Subsection01_SizeBounds.R03_01_01_CoefficientSize.Main`。 对最终声明用 `#check @声明名` 检查所有假设和量词，用 `#print axioms 声明名` 检查证明依赖。
