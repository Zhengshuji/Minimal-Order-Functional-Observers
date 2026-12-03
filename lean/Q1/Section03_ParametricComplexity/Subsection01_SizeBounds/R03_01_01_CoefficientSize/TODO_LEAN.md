# TODO_LEAN：03.01.01 系数规模界与显式规模核算

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/03_参数化与复杂度/03.01_规模界/03.01.01_系数规模界.md`。

- 当前状态：**partial**
- 已形式化：6 行；待补：4 行

## 已形式化

- 位长算术（和、积、nat_size） ｜ `...R03_01_01_CoefficientSize.Claim15Arithmetic` ｜ 已形式化
- Bareiss 基础 ｜ `...BareissBase` ｜ 已形式化
- Gram 矩阵元素的位长 ｜ `...GramBitLength` ｜ 已形式化
- 结论 20(1) 的核基/行基/零化子位长 ｜ `...InputDerivedBitLength` / `tauM_le_sixteen`、`exists_rational_bases_bitLen_le_sixteen` ｜ 部分
- 结论 20(2) 的极大子式次数/support ｜ `...MinorShape` / `varPencil_minor_totalDegree_le`、`varPencil_minor_support_card_le` ｜ 部分（变量铅笔）
- 结论 20(3) 的乘积次数/support ｜ `...MinorShape` / `varPencil_minor_mul_totalDegree_le`、`varPencil_minor_mul_support_card_le` ｜ 部分（乘积层）
- 结论 20(4) 的 β 接口 ｜ `...Beta` / `BetaWitness`、`BetaWitness.le_L_pow` ｜ 部分（接口 + L^7 推论；输入构造未接）

## 待补的 Lean 内容

- 结论 20(3)：$Z^{\mathsf T}Z$ 的元素 ｜ — ｜ 本条缺口，见 4.2
- 结论 20(4)：$\beta\le240q\,n^5\mathcal L$ ｜ `03.02.01` / `beta_le_L_pow` ｜ 部分（L^7 推论；输入→β 未接）
- 附录 A（结论 28–34） ｜ — ｜ 本条缺口，见 4.2

## registry 登记的缺口

- 结论 20(1)(2)(3)(4) 未形式化
- 附录 A（结论 28–34）未形式化

## 已知困难与边界（摘自 §4.1/§4.2）

- 结论 20(1)(2)(3)(4) 与附录 A 均未形式化；3.2 表中只有位长算术、Bareiss 基础与 Gram 元素位长三行已完成。
- 极大子式的界依赖显式选取的枢轴集 $I,J$；若只给存在性，位长界仍是构造性的，但常数会不同。
- 结论 32 的 $O(n^{21}\mathcal L^2)$ 依赖"中间量是整数、除法精确整除"；改变消元策略会改变指数。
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
