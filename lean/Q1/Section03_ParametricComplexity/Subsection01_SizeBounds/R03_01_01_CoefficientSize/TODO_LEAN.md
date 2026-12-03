# TODO_LEAN：03.01.01 系数规模界与显式规模核算

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/03_参数化与复杂度/03.01_规模界/03.01.01_系数规模界.md`。

- 当前状态：**partial**
- 已形式化：3 行；待补：6 行

## 已形式化

- 位长算术（和、积、nat_size） ｜ `...R03_01_01_CoefficientSize.Claim15Arithmetic` ｜ 已形式化
- Bareiss 基础 ｜ `...BareissBase` ｜ 已形式化
- Gram 矩阵元素的位长 ｜ `...GramBitLength` ｜ 已形式化
- 结论 20(1) 的核基/行基/零化子位长 ｜ `...InputDerivedBitLength` / `tauM_le_sixteen`、`exists_rational_bases_bitLen_le_sixteen` ｜ 部分

## 待补的 Lean 内容

- 结论 20(1)：输入派生有理数据的位长 ｜ — ｜ 本条缺口，见 4.2
- 结论 20(2)：$X,G$ 的极大子式次数与单项式计数 ｜ — ｜ 本条缺口，见 4.2
- 结论 20(3)：$Z^{\mathsf T}Z$ 的元素 ｜ — ｜ 本条缺口，见 4.2
- 结论 20(4)：$\beta\le240q\,n^5\mathcal L$ ｜ — ｜ 本条缺口，见 4.2
- 附录 A（结论 28–34） ｜ — ｜ 本条缺口，见 4.2
- 结论 20(1)(2)(3)(4) 未形式化 ｜ — ｜ 未形式化（registry 登记）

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
