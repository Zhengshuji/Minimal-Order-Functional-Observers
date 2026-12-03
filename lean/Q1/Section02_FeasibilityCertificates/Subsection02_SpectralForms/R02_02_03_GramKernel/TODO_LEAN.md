# TODO_LEAN：02.02.03 Cauchy–Binet 压缩

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/02_可行性判定与证书/02.02_谱条件的有限形式/02.02.03_Cauchy–Binet 压缩.md`。

- 当前状态：**partial**
- 已形式化：13 行；待补：1 行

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
- **结论 17**（因子形式） ｜ `...Reduction` / `gramKernel_factor`、`gramKernelEval_self`、`selectedCols_mul_map_C`、`det_gram_factor` ｜ 完整

## 待补的 Lean 内容

- 推论 16(3) 复参数形式 ｜ — ｜ 未形式化（registry 登记）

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

## Lean 实施框架

现有入口为 `Q1.Section02_FeasibilityCertificates.Subsection02_SpectralForms.R02_02_03_GramKernel.Main`。 可用声明包括 `card_powersetCard_univ`、`card_powersetCard_le_two_pow`、`gramKernelEval_eq_coeff_sum`、`windowGram_eq_compressed`、`gramKernelEval_eq_double_sum`。 待证目标见[数学陈述与证明](<../../../../../docs/成果/02_可行性判定与证书/02.02_谱条件的有限形式/02.02.03_Cauchy–Binet 压缩.md>)的 §2.4 和 §3.1。

### 接口与表示

在 `Kernel.lean` 旁建立复参数评价引理，目标 `K z (star z) = ∑ i, Complex.normSq (f i z)`。在 `Reduction.lean` 上建立整族 `gramKernel_factor`，目标 `K_P x y = det (B * Bᵀ) * K_Q x y`。

### 声明草图

下列是目标类型的草图。大写辅助谓词、数据类型和未绑定记号按上面的表示补齐，已有声明沿用现有签名。

```text
gramKernel_conj (z : ℂ) : kernel z (star z) = ∑ i, Complex.normSq (minorValue i z)
gramKernel_factor (hP : ∀ z, P z = Q z * B) (x y : K) :
  kernelP x y = Matrix.det (B * Bᵀ) * kernelQ x y
```

### 证明顺序

复参数部分先证明实系数子式与共轭可交换，再改写双重和。因子部分对两个频率复用 `det_transpose_mul_mul`，把固定列子阵因子提出，再以 `det_mul_transpose_eq_sum_det_sq` 汇总全部列集。检查 `P=QB` 在两次求值中使用同一 `B`。

### 验收

在 `ω=0` 检查空行列式约定，在 `ω>0` 且 `B` 满行秩时单独证明因子非零。复数恒等式用共轭，分解公式保留双线性转置。

## 分步实现与验证

1. **先拆出可独立验证的引理**

   复参数目标先 `rw [gramKernelEval_eq_double_sum]`。对每个子式证明 `minor (star z) = star (minor z)`，用 `map_det` 或 `RingHom.map_det` 的 `#check` 结果核对参数次序；如果评价嵌套两层 `map`，先用 `pencil_map_eval` 和 `eval_maximalMinor` 消掉。有限求和逐项 `Finset.sum_congr`。

2. **衔接到本成果的核心证明**

   结论 17 对每个列集 J 将 `(Qx*B)` 取列改写成 `Qx * B_J`，先 `ext i j; simp [Matrix.mul_apply]` 证明抽列乘积。将 `det ((Qx*B_J)ᵀ*(Qy*B_J))` 用 `det_transpose_mul_mul` 拆成 `det (Qxᵀ*Qy) * det B_J ^ 2`。

3. **收束到可验收的声明**

   用 `Finset.mul_sum` 移出与 J 无关的因子，再调用 `det_mul_transpose_eq_sum_det_sq`。若幂与乘积卡住用 `pow_two`，指标集对齐时使用现有 `selectedCols`、`colEmb`，避免重定义枚举。

4. **逐层检查**

   在 `lean/` 下先运行 `lake env lean <新增证明文件的相对路径>`，确认当前子引理单独通过；把新增模块导入成果入口后运行 `lake build Q1.Section02_FeasibilityCertificates.Subsection02_SpectralForms.R02_02_03_GramKernel.Main`。 对最终声明用 `#check @声明名` 检查所有假设和量词，用 `#print axioms 声明名` 检查证明依赖。
