# TODO_LEAN：02.04.01 有理基与零化子的位长界

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/Section02_FeasibilityCertificates/Subsection04_RationalData/02.04.01_有理基与零化子的位长界.md`。

- 当前状态：**complete**
- 已形式化：5 行；待补：1 行

## 已形式化

- 位长基本引理 ｜ `...R02_04_01_RationalBasis.BitLen` ｜ `BitLenAdd` 等加法/乘法位长估计
- 输入位长与矩阵位长 ｜ `...InputLen` ｜ `bitLenMat_le_inputLen`、`mat_den_size_le_sum`
- 有理行基/核基/零化子（有界） ｜ `...RationalBasis` ｜ `exists_row_basis_bounded`、`exists_kernel_basis_bounded`、`exists_annihilator_bounded`
- **结论 18** ｜ 同上 ｜ `exists_rational_bases_bounded`
- Claim 12（全列秩铅笔的 Gram 判据） ｜ `...Claim12` ｜ `claim12_iff_gram`

## 待补的 Lean 内容

- **结论 19**（chart 数据） ｜ — ｜ —

## 已知困难与边界（摘自 §4.2）

- **常数非最优.** $\tau_M$ 中的常数与 $\log$ 项都取得很粗，只用于申报多项式界，不是紧估计。
- **$\mathcal L\ge2$.** 结论 19 的位长记法要求输入位长至少为 2（避免 $\log 0$ 与负位长）。
- **$\mathcal V$ 的构造依赖显式基.** 必须实际给出 $A_{\mathcal T}$、$A_{\mathcal V}$，结论 19 才给出可计算的界；若只给存在性，则只能得到非构造性的位长界。
- **$\omega=0$、$\mathcal T$ 或 $S$ 为 0 维** 时 $\mathcal V=0$，$E_Q$ 为空矩阵；结论仍成立（空基的位长为 0）。
- 结论 19 尚未形式化；3.2 表中除结论 18 外的行都是缺口。
- 结论 18 的界只覆盖有理矩阵；实系数输入的清分母会引入输入位长的额外因子，未在本条估计。

## 验收标准

- `lake build Q1.Section05_FibreGeometry.Main`（或对应 Section 入口）通过；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`check_structure.py`、`check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。
