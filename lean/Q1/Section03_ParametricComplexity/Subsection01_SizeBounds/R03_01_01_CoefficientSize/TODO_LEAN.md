# TODO_LEAN：03.01.01 系数规模界

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/Section03_ParametricComplexity/Subsection01_SizeBounds/03.01.01_系数规模界.md`。

- 当前状态：**partial**
- 已形式化：3 行；待补：5 行

## 已形式化

- 位长算术（和、积、`nat_size`） ｜ `...R03_01_01_CoefficientSize.Claim15Arithmetic` ｜ `bitLenInt_mul_le`、`bitLenInt_sum_mul_le`、`nat_size_le_self`
- Bareiss 基础 ｜ `...BareissBase` ｜ 行列式展开与位长
- Gram 矩阵元素的位长 ｜ `...GramBitLength` ｜ `bitLenInt_sum_mul_le_rows`、`gramEntry_bitLen_le_of_rows`、`gramEntry_bitLen_le_of_rows_log`

## 待补的 Lean 内容

- 结论 20(1)：输入派生有理数据的位长 ｜ — ｜ —
- 结论 20(2)：$X,G$ 的极大子式次数与单项式计数 ｜ — ｜ —
- 结论 20(3)：$Z^{\mathsf T}Z$ 的元素 ｜ — ｜ —
- 结论 20(4)：$\beta\le240q\,n^5\mathcal L$ ｜ — ｜ —
- 附录 A（结论 28–34） ｜ — ｜ —

## registry 登记的缺口

- 结论 20(1)(2)(3)(4) 未形式化
- 附录 A（结论 28–34）未形式化

## 已知困难与边界（摘自 §4.2）

- **$r=0$ 与 $r\ge1$.** $r=0$ 时 $X,G$ 是有理数，故可对系数位长作断言；$r\ge1$ 时 $X,G$ 为变量，只能报次数与单项式个数。
- **两个 $\beta$ 相差三个数量级.** 固定阶系统 $\beta\le240q\,n^5\mathcal L$，固定参数系统 $\beta\le78500n^9\mathcal L$；后者经 chart 数据 $E_Q$（$39000n^8\mathcal L$）两次乘积放大，不是矛盾，而是两条算法使用不同数据。
- **常数非最优.** 240、78500 等常数只用于申报多项式界，未优化。
- **$(R0)$ 的两种计数.** 以整数系统（精确整除）计为 $O(n^{21}\mathcal L^2)$；若以有理数加 gcd 规范化计则为 $O(n^{27}\mathcal L^4)$，本条取前者。
- 结论 20(1)(2)(3)(4) 与附录 A 均未形式化；3.2 表中只有位长算术、Bareiss 基础与 Gram 元素位长三行已完成。
- 极大子式的界依赖显式选取的枢轴集 $I,J$；若只给存在性，位长界仍是构造性的，但常数会不同。

## 验收标准

- `lake build Q1.Section05_FibreGeometry.Main`（或对应 Section 入口）通过；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`check_structure.py`、`check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。
