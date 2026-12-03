# TODO_LEAN：02.02.03 Cauchy–Binet 压缩

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/02_可行性判定与证书/02.02_谱条件的有限形式/02.02.03_Cauchy–Binet 压缩.md`。

- 当前状态：**partial**
- 已形式化：12 行；待补：2 行

## 已形式化

- Cauchy–Binet（方阵形式，移植） ｜ `Q1.Section02_FeasibilityCertificates.Subsection02_SpectralForms.R02_02_03_GramKernel.CauchyBinet` ｜ 完整（Apache-2.0，见 `CauchyBinet.lean` 文件头）
- 极大子式与求值 ｜ `Q1.Section02_FeasibilityCertificates.Subsection02_SpectralForms.R02_02_03_GramKernel.Auxiliary` ｜ 完整
- 列选择与嵌入 ｜ `同上` ｜ 定义
- Gram 核 K(λ,μ) ｜ `Q1.Section02_FeasibilityCertificates.Subsection02_SpectralForms.R02_02_03_GramKernel.Kernel` ｜ 定义
- **结论 15**（双重和） ｜ `同上` ｜ 完整
- 边界 ℓ < ω ｜ `同上` ｜ 完整
- 铅笔与次数界 ｜ `Q1.Section02_FeasibilityCertificates.Subsection02_SpectralForms.R02_02_03_GramKernel.Degree` ｜ 完整
- **推论 16(2)** 系数恒等式 ｜ `Q1.Section02_FeasibilityCertificates.Subsection02_SpectralForms.R02_02_03_GramKernel.GramCoefficients` ｜ 完整
- **推论 16(1)** 代价计数 ｜ `Q1.Section02_FeasibilityCertificates.Subsection02_SpectralForms.R02_02_03_GramKernel.Cost` ｜ 完整
- (ZᵀZ)_{t,t'} 的压缩形式 ｜ `Q1.Section02_FeasibilityCertificates.Subsection02_SpectralForms.R02_02_03_GramKernel.GramCompression` ｜ 完整
- **推论 16(3)** 实参数版（平方和） ｜ `Q1.Section02_FeasibilityCertificates.Subsection02_SpectralForms.R02_02_03_GramKernel.RealSquare` ｜ 完整（实参数）
- 结论 17 的代数组件（单块恒等式、Cauchy–Binet 平方和） ｜ `Q1.Section02_FeasibilityCertificates.Subsection02_SpectralForms.R02_02_03_GramKernel.Reduction` ｜ 部分

## 待补的 Lean 内容

- 推论 16(3) 复参数形式 ｜ — ｜ 未形式化（registry 登记）
- 结论 17 K_P = det(BBᵀ)K_Q ｜ — ｜ 未形式化（registry 登记）

## registry 登记的缺口

- 推论 16(3) 复参数形式
- 结论 17 K_P = det(BBᵀ)K_Q

## 已知困难与边界（摘自 §4.1/§4.2）

- 3.2 明确列出未形式化项：推论 16(3) 的复参数形式、结论 17；推论 16(1) 的代价计数已由 `Cost.lean` 补齐。本条的形式化覆盖仍是部分的，整条在 Lean 侧标“部分形式化”。
- 代价 $\binom{\ell}{\omega}\le2^\ell$ 只数 $\omega$ 阶行列式的个数，不含每个行列式的算术代价；$2^\ell$ 是 03.03.01 的指数因子来源，不是多项式算法。
- 本条只讲结构，不讲位长；$K$ 的系数是 $\omega$ 阶子式之积，位长由 03.01.01 控制（5.2）。
- “后 $k-\ell$ 列为零”依赖 $W$ 可行与 00.03.01 附注的坐标选择；$W$ 不可行或未选坐标时，$\ell$ 与该零列结构都不成立，本条不覆盖。
- 形式化中 Cauchy–Binet 是外部移植（Apache-2.0，来源与许可记录在 `CauchyBinet.lean` 文件头）；这是形式化的依赖，不是数学假设。

## 验收标准

- `lake build Q1.Section02_FeasibilityCertificates.Subsection02_SpectralForms.R02_02_03_GramKernel.Main` 通过（或对应 Section 入口）；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`scripts/check_structure.py`、`scripts/lean/check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。

## 从已有声明接续

从 gramKernelEval_eq_coeff_sum 按次数提取系数，给卷积双和建立实际项数界。对 P=BQ 的最大子式展开两次 Cauchy–Binet，先确定 B 的秩及尺寸；复参数版本应区分转置和共轭转置。
