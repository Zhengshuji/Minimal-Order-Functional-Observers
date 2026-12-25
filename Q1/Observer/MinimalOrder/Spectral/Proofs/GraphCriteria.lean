import Architect
import Q1.Observer.MinimalOrder.Spectral.Statements
import Q1.Observer.MinimalOrder.Spectral.Proofs.GraphTightness
import Q1.Observer.MinimalOrder.Spectral.Proofs.GraphExpansion

set_option maxHeartbeats 1600000

/-!
# 02.04.02 §3.6–3.7 图扩张与紧性判据

在已有投影紧性等价形式的基础上，证明图扩张的显式秩条件，以及一般环境空间和
满目标空间两种图扩张紧性判据。
-/

namespace Q1.Observer.MinimalOrder.Spectral

open Module Matrix
open Q1.LinearAlgebra.RowPair
open Q1.LinearAlgebra.Complexification
open Q1.LinearAlgebra.RealPairComplex

/-- 02.04.02 §3.6：图空间等于参数化线性映射的像。 -/
@[blueprint "spectral.graphSubspaceRange"
  (title := /-- 02.04.02 §3.6 图扩张作为线性映射像 -/)
  (statement := /-- 对实线性映射 $G:E\to E$ 与 $b\in E$，图空间 $W(G,b)=\{(h,Gh+\alpha b):h\in E,\alpha\in\mathbb R\}$ 等于线性映射 $(h,\alpha)\mapsto(h,Gh+\alpha b)$ 的像。 -/)
  (proof := /-- 张成的集合与线性映射的像都等于所有满足第二坐标等于 $Gh+\alpha b$ 的点；逐点展开参数化。 -/)
  (hasProof := true) (latexEnv := "definition")]
theorem graphSubspace_eq_graphMap_range {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : E →ₗ[ℝ] E) (b : E) :
    graphSubspace G b = (graphMap G b).range := by
  apply le_antisymm
  · rw [graphSubspace, Submodule.span_le]
    rintro x ⟨p, rfl⟩
    exact ⟨p, rfl⟩
  · intro x hx
    rw [graphSubspace]
    rcases hx with ⟨p, rfl⟩
    exact Submodule.subset_span ⟨p, rfl⟩

example : graphSubspace_eq_graphMap_range_statement := @graphSubspace_eq_graphMap_range

section RealProjectionTightness
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

local instance criteriaPairModule :
    Module ℂ
      (Q1.LinearAlgebra.Complexification E × Q1.LinearAlgebra.Complexification E) :=
  Prod.instModule

/-- 02.04.02 §3.7：一般图扩张紧性判据（在 `U=π₁W₀⊔π₂W₀` 上取图）。 -/
@[blueprint "spectral.tightGraphIff"
  (title := /-- 02.04.02 §3.7 图扩张紧性判据 -/)
  (statement := /-- 当 $W_0\ne0$ 且下界为正时，最小相对维数取到 $a-s_0+1$ 当且仅当存在 $b\ne0$、线性映射 $G:\pi_1W_0+\pi_2W_0\to$ 自身，使其图扩张嵌入后是可行空间。 -/)
  (proof := /-- 由紧性投影维数形式得到维数 $a+1$、投影为 $U$ 的可行 $W$；由满投影与维数抽取图参数 $(G,b)$。反向由图映射的维数与谱条件验证得到最小性。 -/)
  (hasProof := true) (latexEnv := "corollary")]
theorem tight_graph_iff (W0 T : Submodule ℝ (E × E))
    (hW0 : W0 ≠ ⊥)
    (hpos : 0 < Module.finrank ℝ ↥(pi1 W0 ⊔ pi2 W0) + 1 - Module.finrank ℝ ↥W0) :
    IsLeast {t : ℕ | ∃ W, FeasiblePairSpace W0 T W ∧
        t = Module.finrank ℝ ↥W - Module.finrank ℝ ↥W0}
      (Module.finrank ℝ ↥(pi1 W0 ⊔ pi2 W0) + 1 - Module.finrank ℝ ↥W0) ↔
    ∃ (G : ↥(pi1 W0 ⊔ pi2 W0) →ₗ[ℝ] ↥(pi1 W0 ⊔ pi2 W0))
      (b : ↥(pi1 W0 ⊔ pi2 W0)), b ≠ 0 ∧
      FeasiblePairSpace W0 T
        ((graphMap G b).range.map
          (LinearMap.prodMap (pi1 W0 ⊔ pi2 W0).subtype (pi1 W0 ⊔ pi2 W0).subtype)) := by
  classical
  let U : Submodule ℝ E := pi1 W0 ⊔ pi2 W0
  have hiff := tight_iff_projection_dim (E := E) (W0 := W0) (T := T) hW0 hpos
  constructor
  · intro hleast
    rcases hiff.mp hleast with ⟨W, hf, hpi1, hpi2, hdim, hspec⟩
    have hdimU : Module.finrank ℝ ↥W = Module.finrank ℝ ↥U + 1 := by
      simpa [U, hpi1, hpi2] using hdim
    have hpi1U : pi1 W = U := by simpa [U] using hpi1
    have hpi2U : pi2 W = U := by simpa [U] using hpi2
    obtain ⟨G, b, hb, hgr⟩ := exists_graphMap_of_projection U W hpi1U hpi2U hdimU
    refine ⟨G, b, hb, ?_⟩
    rw [hgr]
    exact hf
  · rintro ⟨G, b, hb, hf⟩
    let Wg : Submodule ℝ (E × E) :=
      (graphMap G b).range.map (LinearMap.prodMap U.subtype U.subtype)
    have hfW : FeasiblePairSpace W0 T Wg := hf
    let φ : U × U →ₗ[ℝ] E × E := LinearMap.prodMap U.subtype U.subtype
    have hφinj : Function.Injective φ := by
      intro a b h
      simp only [φ, LinearMap.prodMap_apply, Prod.mk.injEq] at h
      exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
    have hpi1graph : pi1 (graphMap G b).range = ⊤ := pi1_graphMap_range G b
    have hpi1map : pi1 Wg = (pi1 (graphMap G b).range).map U.subtype := by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        rcases hp with ⟨q, hq, rfl⟩
        exact ⟨q.1, ⟨q, hq, rfl⟩, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        rcases hu with ⟨q, hq, rfl⟩
        exact ⟨LinearMap.prodMap U.subtype U.subtype q, ⟨q, hq, rfl⟩, rfl⟩
    have hpi1 : pi1 Wg = U := by
      rw [hpi1map, hpi1graph, Submodule.map_top]
      exact Submodule.range_subtype U
    have hspec0 := hfW.2.2.2 0
    rw [piLam_zero] at hspec0
    have hdim2C : Module.finrank ℂ ↥(pi2 (K := ℂ) (pairComplex Wg)) =
        Module.finrank ℂ ↥(pi1 (K := ℂ) (pairComplex Wg)) := hspec0
    have hdim2R : Module.finrank ℝ ↥(pi2 Wg) = Module.finrank ℝ ↥(pi1 Wg) := by
      have h2 : Module.finrank ℂ ↥(pi2 (K := ℂ) (pairComplex Wg)) =
          Module.finrank ℝ ↥(pi2 Wg) := by
        rw [pi2_pairComplex,
          Q1.LinearAlgebra.Complexification.finrank_complexifySubmodule]
      have h1 : Module.finrank ℂ ↥(pi1 (K := ℂ) (pairComplex Wg)) =
          Module.finrank ℝ ↥(pi1 Wg) := by
        rw [pi1_pairComplex,
          Q1.LinearAlgebra.Complexification.finrank_complexifySubmodule]
      rw [h2, h1] at hdim2C
      exact hdim2C
    have hpi2eq : pi1 Wg = pi2 Wg :=
      pi1_eq_pi2_of_le_of_finrank_eq hfW.2.2.1 hdim2R
    have hpi2 : pi2 Wg = U := by
      rw [← hpi2eq]
      exact hpi1
    let ψ : (U × ℝ) →ₗ[ℝ] E × E := φ.comp (graphMap G b)
    have hψinj : Function.Injective ψ := hφinj.comp (graphMap_injective G hb)
    have hWgrange : Wg = LinearMap.range ψ := by
      change (graphMap G b).range.map φ = (φ.comp (graphMap G b)).range
      rw [LinearMap.range_comp]
    have hWgdim : Module.finrank ℝ ↥Wg = Module.finrank ℝ ↥U + 1 := by
      rw [hWgrange]
      have he := LinearEquiv.ofInjective ψ hψinj
      calc
        Module.finrank ℝ ↥(LinearMap.range ψ) = Module.finrank ℝ (U × ℝ) :=
          he.symm.finrank_eq
        _ = Module.finrank ℝ ↥U + 1 := by simp
    have hspecE : ∀ z : ℂ, Module.finrank ℂ ↥(piLam z (pairComplex Wg)) =
        Module.finrank ℝ ↥U := by
      intro z
      have hz := hfW.2.2.2 z
      rw [pi1_pairComplex,
        Q1.LinearAlgebra.Complexification.finrank_complexifySubmodule] at hz
      rw [hz, hpi1]
    exact hiff.mpr ⟨Wg, hfW, by simpa [U] using hpi1, by simpa [U] using hpi2,
      by simpa [U] using hWgdim, by simpa [U] using hspecE⟩

example : tight_graph_iff_statement := @tight_graph_iff

/-- 02.04.02 §3.7：图空间的复谱条件等价于显式秩条件。 -/
@[blueprint "spectral.graphRankIff"
  (title := /-- 02.04.02 §3.7 图谱条件与显式秩 -/)
  (statement := /-- 对实图空间 $W(G,b)$，其复化上所有频率的谱投影维数条件，等价于对所有 $\lambda\in\mathbb C$ 有 $\dim_{\mathbb C}((\lambda I-G)E+\operatorname{span}b)=\dim_{\mathbb R}E$。 -/)
  (proof := /-- 由 piLam_pairComplex_graph 把方向投影写成 $(zI-G)E+\operatorname{span}b$，并识别第一投影复化的维数为 $\dim E$。 -/)
  (hasProof := true) (latexEnv := "proposition")]
theorem graph_spectral_iff_rank (G : E →ₗ[ℝ] E) (b : E) :
    (∀ z : ℂ, Module.finrank ℂ ↥(piLam z (pairComplex (graphMap G b).range)) =
        Module.finrank ℂ ↥(pi1 (K := ℂ) (pairComplex (graphMap G b).range))) ↔
      ∀ z : ℂ, graphRank G b z = Module.finrank ℝ E := by
  constructor
  · intro h z
    have hz := h z
    rw [piLam_pairComplex_graph] at hz
    rw [graphRank]
    exact hz.trans (finrank_pi1_pairComplex_graph G b)
  · intro h z
    rw [piLam_pairComplex_graph, finrank_pi1_pairComplex_graph]
    exact h z

example : graph_spectral_iff_rank_statement := @graph_spectral_iff_rank

/-- 02.04.02 §3.7 的核心情形：`U=⊤` 时的图紧性判据。 -/
theorem tight_graph_iff_core {F : Type*} [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ F] {W0 T : Submodule ℝ (F × F)}
    (hU : pi1 W0 ⊔ pi2 W0 = ⊤) (hW0 : W0 ≠ ⊥)
    (hpos : 0 < Module.finrank ℝ F + 1 - Module.finrank ℝ ↥W0) :
    IsLeast {t : ℕ | ∃ W, FeasiblePairSpace W0 T W ∧
        t = Module.finrank ℝ ↥W - Module.finrank ℝ ↥W0}
      (Module.finrank ℝ F + 1 - Module.finrank ℝ ↥W0) ↔
    ∃ (G : F →ₗ[ℝ] F) (b : F), b ≠ 0 ∧
      FeasiblePairSpace W0 T (graphMap G b).range := by
  classical
  letI : Module ℂ
      (Q1.LinearAlgebra.Complexification F × Q1.LinearAlgebra.Complexification F) :=
    Prod.instModule
  have hUdim : Module.finrank ℝ ↥(pi1 W0 ⊔ pi2 W0) = Module.finrank ℝ F := by
    rw [hU, finrank_top]
  constructor
  · intro hleast
    obtain ⟨W, hf, ht⟩ := hleast.1
    rcases hf with ⟨hsub, hT, hle, hspec⟩
    have hbounds := spectral_extension_bounds (E := F) hW0 hsub hle hspec
    have hl0 : Module.finrank ℝ ↥(pi1 W0 ⊔ pi2 W0) + 1 -
        Module.finrank ℝ ↥W0 ≤ Module.finrank ℝ ↥W - Module.finrank ℝ ↥W0 := by
      have hsle := Submodule.finrank_mono hsub
      have h1 := hbounds.1
      have h2 := hbounds.2
      omega
    rw [hUdim] at hl0
    have hdimW : Module.finrank ℝ ↥W = Module.finrank ℝ F + 1 := by
      have hsle := Submodule.finrank_mono hsub
      omega
    have hb := hbounds
    have hpi1top : pi1 (K := ℝ) W = ⊤ := by
      have hlt : Module.finrank ℝ ↥(pi1 (K := ℝ) W) < Module.finrank ℝ F + 1 := by
        have := hb.2
        omega
      have hge : Module.finrank ℝ F ≤ Module.finrank ℝ ↥(pi1 (K := ℝ) W) := by
        rw [← hUdim]
        exact Submodule.finrank_mono
          (sup_le (Submodule.map_mono hsub) ((Submodule.map_mono hsub).trans hle))
      have heq : Module.finrank ℝ ↥(pi1 (K := ℝ) W) = Module.finrank ℝ F := by
        omega
      apply Submodule.eq_top_of_finrank_eq
      simpa using heq
    obtain ⟨G, b, hb0, hrange⟩ := exists_graphMap_of_shape hpi1top hdimW
    refine ⟨G, b, hb0, ?_⟩
    rw [hrange]
    exact ⟨hsub, hT, hle, hspec⟩
  · rintro ⟨G, b, hb0, hf⟩
    constructor
    · refine ⟨(graphMap G b).range, hf, ?_⟩
      rw [graphMap_finrank G hb0]
    · intro t ht
      obtain ⟨W, hfW, htW⟩ := ht
      rw [htW]
      have hb := spectral_extension_bounds (E := F) hW0 hfW.1 hfW.2.2.1 hfW.2.2.2
      have hsle := Submodule.finrank_mono hfW.1
      have h1 := hb.1
      have h2 := hb.2
      rw [hUdim] at h1
      omega

/-- 02.04.02 §3.7：紧性判据的显式秩形式（`U=⊤` 情形）。 -/
@[blueprint "spectral.tightExistsGraphRank"
  (title := /-- 02.04.02 §3.7 显式秩紧性判据 -/)
  (statement := /-- 设 $W_0\ne0$ 且 $a-s_0+1>0$（这里 $E=\pi_1W_0+\pi_2W_0=\top$）。则 $t_{\min}=\dim E-s_0+1$ 当且仅当存在 $b\ne0$、$G:E\to E$，使 $W_0\subseteq W(G,b)\subseteq T$ 且 $\operatorname{rank}[\lambda I-G\ \ b]=\dim E$ 对所有 $\lambda\in\mathbb C$ 成立。 -/)
  (proof := /-- 由核心图扩张判据把可行性翻译为图空间包含与谱条件；再用 graph_spectral_iff_rank 换成显式秩。 -/)
  (hasProof := true) (latexEnv := "corollary")]
theorem tight_iff_exists_graph_rank {W0 T : Submodule ℝ (E × E)}
    (hU : pi1 W0 ⊔ pi2 W0 = ⊤) (hW0 : W0 ≠ ⊥)
    (hpos : 0 < Module.finrank ℝ E + 1 - Module.finrank ℝ ↥W0) :
    IsLeast {t : ℕ | ∃ W, FeasiblePairSpace W0 T W ∧
        t = Module.finrank ℝ ↥W - Module.finrank ℝ ↥W0}
      (Module.finrank ℝ E + 1 - Module.finrank ℝ ↥W0) ↔
    ∃ (G : E →ₗ[ℝ] E) (b : E), b ≠ 0 ∧
      W0 ≤ (graphMap G b).range ∧ (graphMap G b).range ≤ T ∧
      ∀ z : ℂ, graphRank G b z = Module.finrank ℝ E := by
  rw [tight_graph_iff_core (F := E) (W0 := W0) (T := T) hU hW0 hpos]
  constructor
  · rintro ⟨G, b, hb, hf⟩
    refine ⟨G, b, hb, hf.1, hf.2.1, ?_⟩
    intro z
    exact (graph_spectral_iff_rank G b).mp hf.2.2.2 z
  · rintro ⟨G, b, hb, hsub, hT, hrank⟩
    refine ⟨G, b, hb, hsub, hT, ?_⟩
    exact ⟨pi2_graphMap_range_le_pi1 G b, (graph_spectral_iff_rank G b).mpr hrank⟩

example : tight_iff_exists_graph_rank_statement := @tight_iff_exists_graph_rank

end RealProjectionTightness

end Q1.Observer.MinimalOrder.Spectral
