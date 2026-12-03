# TODO_LEAN 05.01.01 自由行纤维的仿射结构

## Lean 实施框架

现有入口为 `Q1.Section05_FibreGeometry.Subsection01_FibreStructure.R05_01_01_FreeRowFibre.Main`。 可用声明包括 `fibre_nonempty_iff`、`fibre_eq_coset`、`fibre_prod_nonempty_iff`、`fibre_prod_coset`。 待证目标见[数学陈述与证明](<../../../../../docs/成果/05_纤维几何与固定行模型/05.01_纤维结构与谱判据/05.01.01_自由行纤维的仿射结构.md>)的 §2.4 和 §3.1。

### 接口与表示

目标接口是固定 `h` 的切片等式 `g '' {l | f l = h} = {g l₀ + v | v ∈ g(ker f)}` 的 Lean 集合版，再用 `Matrix` 行索引组装。

### 声明草图

下列是目标类型的草图。大写辅助谓词、数据类型和未绑定记号按上面的表示补齐，已有声明沿用现有签名。

```text
image_fibre_eq_translate (f g : E →ₗ[K] V) (hl : f l₀ = h) :
  g '' {l | f l = h} = {y | ∃ v ∈ (LinearMap.ker f).map g, y = g l₀ + v}
```

### 证明顺序

从 `f l₀=h` 得 `f(l−l₀)=0`，用线性性证明正向。反向取 `g(ker f)` 的原像并加回 `l₀`。之后以行空间包含定义筛掉 `H_A`，复用 `fibreCoordinates` 与 `fibreDirection_finrank`。

### 验收

`h` 无原像时切片为空。抽象双射只需要给定基点，矩阵实例必须说明每个 `h` 的原像来自哪里。

## 分步实现与验证

1. **先拆出可独立验证的引理**

   固定 `l₀` 后以 `ext y; constructor` 证明切片。正向从 `Set.mem_image` 得 l，以 `map_sub` 证 `l-l₀ ∈ ker f`，送进 `Submodule.mem_map`。反向拆出 `v=g u` 和 `f u=0`，取 `l₀+u`，用 `map_add` 收目标。

2. **衔接到本成果的核心证明**

   先检查现有 `RowFibre.lean` 是否已有这个证明。如果已有，直接攻矩阵层：把 `H i` 的原像与 `H_A i` 的平移按 i 用 `choose` 组装，再用 `Matrix.ext` 将逐行 `vecMul` 提升为矩阵等式。

3. **收束到可验收的声明**

   维数从 `Module.finrank_pi_fintype` 化成常数和，用 `Fintype.card_fin`、`Finset.sum_const` 化简。对空纤维仅返回非空判据的否命题，选择原点的定理明确接受 `g` 和其成员性。

4. **逐层检查**

   在 `lean/` 下先运行 `lake env lean <新增证明文件的相对路径>`，确认当前子引理单独通过；把新增模块导入成果入口后运行 `lake build Q1.Section05_FibreGeometry.Subsection01_FibreStructure.R05_01_01_FreeRowFibre.Main`。 对最终声明用 `#check @声明名` 检查所有假设和量词，用 `#print axioms 声明名` 检查证明依赖。

### 可运行的子引理

在导入 `Mathlib` 的文件中可单独验证以下步骤，然后替换成上文的成果专用参数。

```lean
example {K E V : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup V] [Module K V] (f g : E →ₗ[K] V) (x x₀ : E)
    (h : f x = f x₀) : g x - g x₀ ∈ (LinearMap.ker f).map g := by
  apply Submodule.mem_map.mpr
  refine ⟨x - x₀, ?_, map_sub g x x₀⟩
  exact LinearMap.mem_ker.mpr (by rw [map_sub, h, sub_self])
```
