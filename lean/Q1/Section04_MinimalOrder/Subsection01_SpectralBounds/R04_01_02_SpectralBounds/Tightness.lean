import Q1.Section04_MinimalOrder.Subsection01_SpectralBounds.R04_01_02_SpectralBounds.ComplexGraph
import Q1.Section04_MinimalOrder.Subsection01_SpectralBounds.R04_01_01_SpectralBounds.Main

/-! 04.02.02：紧性判据（`IsLeast` 收束）。 -/

namespace Q1.Section04_MinimalOrder.Subsection01_SpectralBounds.SpectralBounds040102

open Module LinearMap
open Q1.Section00_EquivalentReformulation.Subsection03_Projections.RowSpaceForm
open Q1.Section00_EquivalentReformulation.Subsection03_Projections.StructureBound
open Q1.Tools
open Q1.Section04_MinimalOrder.Subsection01_SpectralBounds.SpectralBounds040101

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

local instance (priority := 10000) instProdModuleTight :
    Module ℂ (Complexification E × Complexification E) := Prod.instModule

/-- 可行子空间：包含 `W₀`、落在 `T` 内、投影条件与全复频率的维数条件。 -/
def feasible (W0 T W : Submodule ℝ (E × E)) : Prop :=
  W0 ≤ W ∧ W ≤ T ∧ pi2 W ≤ pi1 W ∧
    ∀ z : ℂ, finrank ℂ ↥(piLam z (pairComplex W)) =
      finrank ℂ ↥(pi1 (pairComplex W))

/-- **紧性判据（`U = ⊤` 的核心情形）.** 设 `π₁W₀ ⊔ π₂W₀ = ⊤`、`W₀ ≠ ⊥`
且下界为正。则 `t_min = dim E + 1 − dim W₀` 当且仅当存在图扩张 `W(G,b)`
（`b ≠ 0`）可行。 -/
theorem tight_graph_iff {W0 T : Submodule ℝ (E × E)}
    (hU : pi1 W0 ⊔ pi2 W0 = ⊤) (hW0 : W0 ≠ ⊥)
    (hpos : 0 < finrank ℝ E + 1 - finrank ℝ W0) :
    IsLeast {t : ℕ | ∃ W, feasible W0 T W ∧ t = finrank ℝ W - finrank ℝ W0}
      (finrank ℝ E + 1 - finrank ℝ W0) ↔
    ∃ (G : E →ₗ[ℝ] E) (b : E), b ≠ 0 ∧ feasible W0 T (graphMap G b).range := by
  have hUdim : finrank ℝ ↥(pi1 W0 ⊔ pi2 W0) = finrank ℝ E := by
    rw [hU, finrank_top]
  constructor
  · intro hleast
    obtain ⟨W, hf, ht⟩ := hleast.1
    obtain ⟨hsub, hT, hle, hspec⟩ := hf
    have hf' : feasible W0 T W := ⟨hsub, hT, hle, hspec⟩
    have hlow := spectral_extension_lower_bound hW0 hsub hle hspec
    rw [hUdim] at hlow
    have hdimW : finrank ℝ ↥W = finrank ℝ E + 1 := by omega
    have hb := spectral_extension_bounds hW0 hsub hle hspec
    have hpi1top : pi1 W = ⊤ := by
      have hlt : finrank ℝ ↥(pi1 W) < finrank ℝ E + 1 := by
        have := hb.2
        omega
      have hge : finrank ℝ E ≤ finrank ℝ ↥(pi1 W) := by
        rw [← hUdim]
        exact Submodule.finrank_mono
          (sup_le (Submodule.map_mono hsub) ((Submodule.map_mono hsub).trans hle))
      have heq : finrank ℝ ↥(pi1 W) = finrank ℝ E := by omega
      apply Submodule.eq_top_of_finrank_eq
      simpa using heq
    obtain ⟨G, b, hb0, hrange⟩ := exists_graphMap_of_shape hpi1top hdimW
    refine ⟨G, b, hb0, ?_⟩
    rw [hrange]
    exact hf'
  · rintro ⟨G, b, hb0, hf⟩
    constructor
    · refine ⟨(graphMap G b).range, hf, ?_⟩
      rw [graphMap_finrank G hb0]
    · intro t ht
      obtain ⟨W, hfW, htW⟩ := ht
      rw [htW]
      have hlow := spectral_extension_lower_bound hW0 hfW.1 hfW.2.2.1 hfW.2.2.2
      rwa [hUdim] at hlow

end Q1.Section04_MinimalOrder.Subsection01_SpectralBounds.SpectralBounds040102
