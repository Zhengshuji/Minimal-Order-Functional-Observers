# TODO_LEAN：05.01.02 纤维上的 gcd 判据（含内蕴形式与有理见证）

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/05_纤维几何与规定行模型/05.01_纤维结构与谱判据/05.01.02_纤维上的gcd判据.md`。

- 当前状态：**partial**
- 待补：结论 48 的见证位长（无条件版）。已有：`RatSize` 的全部位长工具；`exists_bounded_point_of_clear_identity`（给定清分母恒等式的有界点，任意特征零域）；`exists_witness_bitlength_of_clear_identity`（ℚ 上由清分母恒等式直接得到有界见证与逐元素位长界）。剩余唯一缺口：把 `gcd 为单位 ⇒ 存在清分母恒等式`（`exists_clear_identity`）实例化到 ℚ；该实例化在 `FractionRing (MvPolynomial σ ℚ)` 上触发 whnf 超时（Lean 性能问题，不是数学缺口）。


## 待补的 Lean 内容

- 已形式化：结论 48 的网格取点（`GridPoint` / `exists_eval_ne_zero_on_grid`）：非零有理多项式在 `{0,…,δ}^N` 上有坐标 `≤ δ` 的非零点。
- 已形式化：`CriterionAssembly` / `exists_bounded_point_of_gcd_unit` 给出非零清分母 `D` 与坐标 `≤ deg D` 的参数点，使特化矩阵束每点秩至少 `d`。
- 待补：结论 48 的位长与提升 ｜ — ｜ 本条缺口，见 4.2

## registry 登记的缺口

- 结论 48 的见证位长与提升未形式化（有界有理点已完成）

## 已知困难与边界（摘自 §4.1/§4.2）

- 结论 45 的存在量词换元已由 `exists_fibre_iff_exists_param` 验证。
- 结论 45 的 (ii)$\Rightarrow$(i) 装配已由 `CriterionAssembly.lean` 的
  `exists_point_of_gcd_unit` 验证：一般点矩阵束 `genericPencil`（仿射参数化
  `A(t) = b + \sum_r t_r c_r`）的全部子式族 `genericMinorFamily` 的 gcd 为单位时，
  存在参数点使特化后的矩阵束在每个 `\lambda` 处秩 $\ge d$。证明链为
  Bézout（`Finset.gcd_eq_sum_mul`）→ 清分母（`exists_clear_denominators`，基于
  `Polynomial.isLocalization`）→ 取非消失点（`MvPolynomial.funext`）→ 特化。
- 结论 47 的矩阵内蕴形式已由 `intrinsic_criterion` 验证；结论 48 的网格取点已补，位长与提升待补。
- 结论 48 的位长陈述必须带 $H_D$，不能省略为"多项式位长"。
- 本条的 Lean 模块现已 import 05.01.01 的纤维结构；`exists_fibre_iff_exists_param` 已把 `fibre T U` 的 `T ⊓ U` 参数化与谱条件对接，剩余仅结论 48 的有理见证与位长。

## 验收标准

- `lake build Q1.Section05_FibreGeometry.Subsection01_FibreStructure.R05_01_02_Criterion.Main` 通过（或对应 Section 入口）；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`scripts/check_structure.py`、`scripts/lean/check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。

## 从已有声明接续

先用仿射参数化把最大子式写成参数多项式，再核对 specialized_common_factor 对特化的假设。对可行参数构造非零开条件；在有理数据情形使用无限域上非零多项式不能处处为零，取有理见证。

## 分步实现与验证

1. **先拆出可独立验证的引理**

   打开 `FibreInstance.lean` 确认当前 45 覆盖到哪一侧。对未闭合的一侧，在参数环 R 和 `FractionRing R` 之间先证明评价可交换，尤其是矩阵行列式的 `map` 与频率评价；运算项逐个用环同态改写。

2. **衔接到本成果的核心证明**

   从 gcd 单位得到 Bézout 组合，取所有系数的有限分母乘积 D。先在多项式环证明清分母后的等式 `∑ aᵢ fᵢ = C D`（可先在分式域验证再用注入性拉回），在 `D(y)≠0` 的点特化推出无公共根。反向选不会消失的首项并用 `specialized_common_factor`。

3. **收束到可验收的声明**

   坐标无关性以可行点的满秩刻画作中介，分别对两种参数化证明同一个命题。取有理见证时明确 D 的系数在 ℚ；若当前证书只得到复系数 D，可用有理点在仿射空间的 Zariski 稠密性证明存在非消失点。

4. **逐层检查**

   在 `lean/` 下先运行 `lake env lean <新增证明文件的相对路径>`，确认当前子引理单独通过；把新增模块导入成果入口后运行 `lake build Q1.Section05_FibreGeometry.Subsection01_FibreStructure.R05_01_02_Criterion.Main`。 对最终声明用 `#check @声明名` 检查所有假设和量词，用 `#print axioms 声明名` 检查证明依赖。
