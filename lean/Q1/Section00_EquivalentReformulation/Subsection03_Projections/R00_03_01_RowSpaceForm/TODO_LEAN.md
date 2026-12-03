# TODO_LEAN：00.03.01 条件的行空间形式

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/00_原始问题的等价变形/00.03_投影与结构界/00.03.01_条件的行空间形式.md`。

- 当前状态：**partial**
- 已形式化：7 行；待补：1 行

## 已形式化

- 三个投影 $\pi_1,\pi_2,\pi_\lambda$ ｜ `Auxiliary.lean` / `pi1`、`pi2`、`piLam` ｜ 已形式化
- 行对子空间 $W=\operatorname{span}\{(H_i,(H_A)_i)\}$ ｜ `Auxiliary.lean` / `pairRowSpace` ｜ 已形式化
- 投影的像等于相应行空间 ｜ `Auxiliary.lean` / `pi1_pairRowSpace`、`pi2_pairRowSpace`、`piLam_pairRowSpace` ｜ 已形式化
- Claim 1（(5a) 的行空间形式） ｜ `Main.lean` / `conditions_via_W`（第一分量）` ｜ 已形式化
- Claim 2（(5b) 的投影形式） ｜ `Main.lean` / `conditions_via_W`（第二分量）` ｜ 已形式化
- Main Theorem（两部分合取） ｜ `Main.lean` / `conditions_via_W` ｜ 已形式化
- 复化与像交换（映射层） ｜ `...ProjectionComplex` / `complexifyLinear`、`complexifyProdEquiv`（含 apply/symm_apply）、`complexifyProdLinear`（含 apply）、`complexifyPairSubmodule`、`complexifySubmodule_map`、`complexifySubmodule_mono`、`complexifySubmodule_inf`、`complexifySubmodule_bot/top`、`complexifySubmodule_eq_bot_iff` ｜ 部分（实频率）
- 原始 (5a)(5b) ↔ 投影条件 ｜ `Main.lean` / `raw_conditions_via_W` ｜ 已形式化
- 实数据复谱形式（复矩阵特化） ｜ `Main.lean` / `conditions_via_W_complex` ｜ 部分

## 待补的 Lean 内容

- 实数据、复谱版本（λ∈ℂ 的投影条件）的复化桥接 ｜ — ｜ 未形式化（registry 登记）

## registry 登记的缺口

- 实数据、复谱版本（λ∈ℂ 的投影条件）的复化桥接

## 已知困难与边界（摘自 §4.1/§4.2）

- **只翻译，不判定。** 本条只把两条秩条件换成投影条件，不含任何"某个 $W$ 满足右端"的断言。
- **不含维数信息。** 本条的结论只有两个等价式；$\dim W$ 的大小与 $\pi_1(W)$、$\pi_2(W)$ 的落点都不在结论内。
- **$R$ 消失。** 翻译后 $R$ 不再出现，但本条不给出 $W$ 的参数化或枚举方式。
- **域与参数。** 按 $K=\mathbb R$、$\lambda\in\mathbb C$ 陈述；不讨论 $(5b)$ 在其他取值域上的版本。

## 验收标准

- `lake build Q1.Section00_EquivalentReformulation.Subsection03_Projections.R00_03_01_RowSpaceForm.Main` 通过（或对应 Section 入口）；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`scripts/check_structure.py`、`scripts/lean/check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。

## 从已有声明接续

先为两实投影证明复化与取像可交换；对 λ=u+iv，以实部虚部展开 λπ₁−π₂，再将所得实线性方程与复核对应。最后用秩零度将逐频核条件送回 conditions_via_W。

## Lean 实施框架

现有入口为 `Q1.Section00_EquivalentReformulation.Subsection03_Projections.R00_03_01_RowSpaceForm.Main`。 可用声明包括 `pairRowSpace`、`conditions_via_W`、`raw_conditions_via_W`。 待证目标见[数学陈述与证明](<../../../../../docs/成果/00_原始问题的等价变形/00.03_投影与结构界/00.03.01_条件的行空间形式.md>)的 §2.4 和 §3.1。

### 接口与表示

`BaseChange.lean` 接在 `Auxiliary.lean` 后。定义实矩阵到复矩阵的映射，证明 `complexify (pairRowSpace H G) = pairRowSpace (H.map ofReal) (G.map ofReal)`，其中等号通过现有复化模型与标准复坐标的线性等价解释。

### 声明草图

下列是目标类型的草图。大写辅助谓词、数据类型和未绑定记号按上面的表示补齐，已有声明沿用现有签名。

```text
pairRowSpace_complexify (H G : Matrix I J ℝ) :
  complexifyInCoords (pairRowSpace H G) = pairRowSpace (toComplex H) (toComplex G)
real_raw_spectral_iff :
  RealDataComplexSpectrum H G ↔ ∀ z : ℂ, Module.finrank ℂ (piLam z WComplex) = H.rank
```

### 证明顺序

先为单个实生成向量证明其复数倍可拆成实部、虚部。推广到有限张成，建立两个投影在复化后与实投影的像相容。逐频直接在复空间调用 `piLam_pairRowSpace`，然后用秩在基变换下不变回到实数据的目标秩。

### 验收

最终声明应量化所有 `z : ℂ`，并用实秩作为右端。选纯虚频率做类型检查，确认没有把频率误限为实数。

## 分步实现与验证

1. **先拆出可独立验证的引理**

   在 `Q1.Tools.Complexification` 的现有实例下先写实线性映射 `f` 的复化：`toFun p := (f p.1,f p.2)`；加法用 `Prod.ext`，齐次性用 `simp [Complexification.smul_fst, Complexification.smul_snd, map_smul]` 并分别处理加减。证明其在 `complexifySubmodule W` 上的像等于 `complexifySubmodule (W.map f)`，逆向分别从两分量的 `Submodule.mem_map` 取原像。

2. **衔接到本成果的核心证明**

   实现 `((I → ℝ) × (I → ℝ)) ≃ₗ[ℂ] (I → ℂ)`，正向逐点 `Complex.mk`，逆向逐点实虚部。`ext i <;> apply Complex.ext <;> simp` 证明交换。有限张成桥用同一行系数：从复系数取实虚部，从两份实系数逐项组装复系数。

3. **收束到可验收的声明**

   用两次投影像交换和 `piLam_pairRowSpace`，先证明矩阵铅笔行等式 `z • Hℂ - Gℂ`，再搬维数。用 `change` 或有类型的 `show` 固定复数标量作用，避免 Lean 把 `(E×E)` 上的实 `SMul` 当作复作用。

4. **逐层检查**

   在 `lean/` 下先运行 `lake env lean <新增证明文件的相对路径>`，确认当前子引理单独通过；把新增模块导入成果入口后运行 `lake build Q1.Section00_EquivalentReformulation.Subsection03_Projections.R00_03_01_RowSpaceForm.Main`。 对最终声明用 `#check @声明名` 检查所有假设和量词，用 `#print axioms 声明名` 检查证明依赖。

- **已知卡点（复化行对）**：`(ι→ℂ)×(ι→ℂ)` 与 `Complexification (ι→ℂ)` 是同一个类型表达式，`Prod.instModule` 与 `Complexification.instModuleComplexProd` 在 `rowPairLinear` 的类型处冲突；`rowPairComplexEquiv` 仅在局部 `Prod.instModule` 下可用。下一步需用类型同义词并补齐 `AddCommGroup`/`Module` 实例，或把相关定理全部放在同一个局部实例 section 内。
- **补充（同一局部实例方案）**：在 Main 内重开 `local instance complexRowPairModule` 会与 ProjectionComplex 中同名实例冲突；且 `.map rowPairComplexEquiv` 的输出子模仍带 `Complexification` 实例。下一步改为在 ProjectionComplex 的同一 section 内直接复述 `conditions_via_W` 的必要部分，或把 `.map` 结果先 `change` 到 `Prod.instModule` 再应用。
