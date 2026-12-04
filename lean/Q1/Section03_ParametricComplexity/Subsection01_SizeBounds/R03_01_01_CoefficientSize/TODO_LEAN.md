# TODO_LEAN：03.01.01 系数规模界与显式规模核算

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/03_参数化与复杂度/03.01_规模界/03.01.01_系数规模界.md`。

- 当前状态：**partial**
- 待补：4 行
- 进展：`RationalBasis` 已有 `div_neg_eq_div_abs`、`bitLenInt_num_le_of_div`、`bitLenInt_num_le_of_mul_eq`、`bitLenInt_num_div_natCast_le`，`exists_kernel_basis_bounded` 已有 `N.den ∣ det(枢轴子式)`。**装配 `bitLenMat N ≤ tauM` 的卡点**（本轮尝试未通过，已恢复文件）：①`Z` 的分支 `i = (ee.symm t : Fin n)` 中 `ee.symm t : Jt` 的子类型强制转换；②`dsimp [Z]` 后 `dif_pos`/`ite` 的重写与 `D = det.natAbs` 的 let 展开；③`div_neg_eq_div_abs` 两侧的 `Int.cast_neg`/`Nat.cast` 归一化。下轮把这些拆成独立的 `have`（先证 `Z` 的逐分支等式与界），再合入。


## 待补的 Lean 内容

- 结论 20(3)：$Z^{\mathsf T}Z$ 的元素 ｜ `ratPencil_minor_coeff_den_dvd`、`ratPencil_minor_coeff_bitLenRat_le_of_entry`（`RatPencilRational.lean`） ｜ 部分（任意有理输入的分母因子与位长界已形式化；输入建模已接（`RatPencilInputModel`））
- 结论 20(4)：$\beta\le240q\,n^5\mathcal L$ ｜ `03.02.01` / `beta_le_L_pow` ｜ 部分（L^7 推论；输入→β 未接）
- 附录 A（结论 28–34） ｜ — ｜ 本条缺口，见 4.2

## registry 登记的缺口

- 20(4) 的输入数据构造 β 未形式化
- 附录 A（结论 28–34）未形式化

## 已知困难与边界（摘自 §4.1/§4.2）

- 20(3) 在 r=0 时的输入侧已完成：任意有理输入的 λ-系数分母整除 `(H.den·H_A.den)^ω`，位长 `≤ 22n³L + 2ω·size(H.den·H_A.den)`（`RatPencilRational.lean`）。剩余的 20(3) 缺口是极大子式枚举（`ri, ci` 目前是任意选取，不是全部子式的遍历）与把 `H = L₀N`、`H_A = L₀AN` 代入的建模；20(4) 与附录 A 未形式化。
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
