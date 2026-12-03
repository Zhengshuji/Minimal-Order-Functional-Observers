# TODO_LEAN：02.02.03 Cauchy–Binet 压缩

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/Section02_FeasibilityCertificates/Subsection02_SpectralForms/02.02.03_Cauchy–Binet 压缩.md`。

- 当前状态：**partial**
- 已形式化：8 行；待补：0 行

## 已形式化

- Cauchy–Binet（方阵形式，移植） ｜ `Q1.Section02_FeasibilityCertificates.Subsection02_SpectralForms.R02_02_03_GramKernel.CauchyBinet` ｜ `Matrix.det_mul_eq_sum_det_submatrix`
- 极大子式与求值 ｜ `Q1.Section02_FeasibilityCertificates.Subsection02_SpectralForms.R02_02_03_GramKernel.Auxiliary` ｜ `maximalMinor`、`eval_maximalMinor`
- **结论 15**（双重和） ｜ 同上 ｜ `gramKernelEval_eq_double_sum`
- 边界 `ℓ < ω` ｜ 同上 ｜ `gramKernelEval_eq_zero_of_lt`
- 铅笔与次数界 ｜ `Q1.Section02_FeasibilityCertificates.Subsection02_SpectralForms.R02_02_03_GramKernel.Degree` ｜ `pencil`、`natDegree_det_le`、`natDegree_maximalMinor_le`
- **推论 16(2)** 系数恒等式 ｜ `Q1.Section02_FeasibilityCertificates.Subsection02_SpectralForms.R02_02_03_GramKernel.GramCoefficients` ｜ `minorCoeff`、`coeffGram`、`gramKernelEval_eq_coeff_sum`
- `(ZᵀZ)_{t,t'}` 的压缩形式 ｜ `Q1.Section02_FeasibilityCertificates.Subsection02_SpectralForms.R02_02_03_GramKernel.GramCompression` ｜ `windowMinorFamily`、`windowGram_entry`、`compressedGram`、`windowGram_eq_compressed`
- **推论 16(3)** 实参数版（平方和） ｜ `Q1.Section02_FeasibilityCertificates.Subsection02_SpectralForms.R02_02_03_GramKernel.RealSquare` ｜ `gramKernelEval_self_eq_sum_sq`、`gramKernelEval_self_eq_zero_iff`

## 待补的 Lean 内容

- 3.2 表未列出逐条缺口；见 registry 的 missing 与 §4.2。

## registry 登记的缺口

- 推论 16(1) 代价计数
- 推论 16(3) 复参数形式
- 结论 17 K_P = det(BBᵀ)K_Q

## 验收标准

- `lake build Q1.Section05_FibreGeometry.Main`（或对应 Section 入口）通过；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`check_structure.py`、`check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。
