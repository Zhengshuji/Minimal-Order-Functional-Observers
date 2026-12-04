# TODO_LEAN：04.02.02 紧性判据

**当前状态**：图扩张的构造、抽取与实频率投影像已形式化（`graphMap`、`graphMap_range_coe`、`graphMap_injective`、`graphMap_finrank`、`exists_graphMap_of_shape`、`pi1_graphMap_range`、`pi2_graphMap_range_le_pi1`、`piLam_graphMap_range`）。剩余：复频率下的 `pairComplex` 投影像（步骤 4）与最小阶 `IsLeast` 收束（步骤 5）。

## 可检查的 Lean 草图

下面的局部定义专供施工时检查目标类型。每条 `#check` 的末尾命题是拟证目标。

~~~lean
import Q1.All

set_option autoImplicit false

open Module Q1.Tools
open Q1.Section00_EquivalentReformulation.Subsection03_Projections.RowSpaceForm
open Q1.Section00_EquivalentReformulation.Subsection03_Projections.StructureBound
open Q1.Section04_MinimalOrder.Subsection02_SpectralBounds.SpectralBounds040202

namespace TightnessDraft
variable {E F : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

def graphMap (G : E →ₗ[ℝ] E) (b : E) : (E × ℝ) →ₗ[ℝ] E × E where
  toFun p := (p.1, G p.1 + p.2 • b)
  map_add' p q := by ext <;> simp [add_smul] <;> abel
  map_smul' c p := by ext <;> simp [smul_add, mul_smul]

-- 1. graphMap_range_coe
#check (fun (G : E →ₗ[ℝ] E) (b : E) =>
  ((graphMap G b).range : Set (E × E)) = graphWithInput G b)

-- 2. graphMap_finrank
#check (fun (G : E →ₗ[ℝ] E) (b : E) (_ : b ≠ 0) =>
  finrank ℝ ↥(graphMap G b).range = finrank ℝ E + 1)

-- 3. exists_graphMap_of_full_projection
#check (fun (W : Submodule ℝ (E × E)) (_ : pi1 W = ⊤)
    (_ : finrank ℝ ↥W = finrank ℝ E + 1) =>
  ∃ (G : E →ₗ[ℝ] E) (b : E), b ≠ 0 ∧ (graphMap G b).range = W)

-- 4. complex_piLam_graphMap
#check (fun (G : E →ₗ[ℝ] E) (b : E) (z : ℂ) =>
  piLam (K := ℂ) z (pairComplex (graphMap G b).range) =
    ((z • (LinearMap.id : Complexification E →ₗ[ℂ] Complexification E) -
      complexifyLinear G).range ⊔
      Submodule.span ℂ ({(b, 0)} : Set (Complexification E))))

def embedGraph (U : Submodule ℝ F) (G : U →ₗ[ℝ] U) (b : U) :
    Submodule ℝ (F × F) :=
  (graphMap G b).range.map (U.subtype.prodMap U.subtype)

def feasible (W₀ T W : Submodule ℝ (F × F)) : Prop :=
  W₀ ≤ W ∧ W ≤ T ∧ pi2 W ≤ pi1 W ∧
    ∀ z : ℂ, finrank ℂ ↥(piLam (K := ℂ) z (pairComplex W)) =
      finrank ℂ ↥(pi1 (K := ℂ) (pairComplex W))

-- 5. tight_graph_iff (空间版终点)
#check (fun (W₀ T : Submodule ℝ (F × F)) (_ : W₀ ≠ ⊥)
    (_ : 0 < finrank ℝ ↥(pi1 W₀ ⊔ pi2 W₀) + 1 - finrank ℝ ↥W₀) =>
  let U := pi1 W₀ ⊔ pi2 W₀
  IsLeast {t : ℕ | ∃ W, feasible W₀ T W ∧
      t = finrank ℝ ↥W - finrank ℝ ↥W₀}
    (finrank ℝ ↥U + 1 - finrank ℝ ↥W₀) ↔
  ∃ (G : U →ₗ[ℝ] U) (b : U), b ≠ 0 ∧ feasible W₀ T (embedGraph U G b))
end TightnessDraft
~~~

## 实施顺序

1. **像与集合**。展开 `graphWithInput`（`R04_02_02_SpectralBounds.Main`）。对 `x=(h,g)`，正向从像取出 `(h,α)`，反向直接构造它。可用 `LinearMap.mem_range`、`Prod.ext`。
2. **维数**。对 `graphMap G b` 证明单射。比较第一坐标后第二坐标化为 `(α-β) • b = 0`，以 `smul_eq_zero` 和 `b ≠ 0` 收束。用 `LinearEquiv.ofInjective`、`LinearEquiv.finrank_eq` 和 `Module.finrank_prod`。
3. **从空间抽取图**。限制第一投影到 `W`，由第一投影满射经 `LinearMap.range_eq_top.mpr` 得到值域为 `⊤`，再调用 `LinearMap.exists_rightInverse_of_surjective`。用 `LinearMap.finrank_range_add_finrank_ker` 证明核维数为 1。用 `Module.finBasis` 选核基，取其第二坐标为 `b`，把截面的第二坐标写成 `G`。对任意 `w` 减去截面后落在核内，从一维基读出标量。
4. **复谱接口**。在 `R00_03_01_RowSpaceForm.ProjectionComplex` 用 `complexifySubmodule_map` 和 `complexifyLinear`。把复化后的图参数写成 `(h,α)`，其中 `α : ℂ`。`piLam` 为 `λh-g`，所以取生成线见证时用 `-α`。先证像等式，再用 `Submodule.eq_of_le_of_finrank_eq le_top` 接满秩。复化与嵌入的交换另立小引理。
5. **收束**。用 `R04_02_01_SpectralBounds.Main.spectral_extension_bounds` 及 `spectral_extension_lower_bound`。紧性正向先由正下界消去自然数截断，推出投影维数等于 `finrank ℝ ↥U`，再以 `Submodule.eq_of_le_of_finrank_eq` 将投影认作 `U`。对 `W` 用 `U.subtype.prodMap U.subtype` 的限制提到 `U × U`，调用第 3 步。反向取图见证，以第 2 步算其相对维数，以已证普遍下界说明它是 `IsLeast`。矩阵 `qMin` 接合复用 04.02.01 的实见证全复谱接口。

## 类型和验收

`b : U` 与 `(b : F)` 分清。先在 `U × U` 证明，最后使用 `embedGraph`，避免反复在 ambient space 中构造截面。泛型复模块若发生乘积实例钻石，沿用 04.02.01 的局部高优先级实例，并检查 `set_option pp.explicit true` 的两端。

~~~bash
cd lean
lake build Q1.Section04_MinimalOrder.Subsection02_SpectralBounds.R04_02_02_SpectralBounds.Main
~~~

对 `tight_graph_iff` 及复谱像等式检查 `#print axioms`，预期为三条标准公理的子集。最终陈述保留 `W₀ ≠ ⊥`、正下界与全复频率。更新正文 §3.2 和成果登记。
