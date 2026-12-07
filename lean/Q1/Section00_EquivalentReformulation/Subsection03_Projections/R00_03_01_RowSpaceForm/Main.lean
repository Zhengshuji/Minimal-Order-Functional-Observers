import Q1.Section00_EquivalentReformulation.Subsection03_Projections.R00_03_01_RowSpaceForm.ProjectionComplex
import Q1.Section00_EquivalentReformulation.Subsection01_Compression.R00_01_02_CompressionCriterion.Main
import Q1.Section00_EquivalentReformulation.Subsection03_Projections.R00_03_01_RowSpaceForm.Auxiliary
import Q1.Section00_EquivalentReformulation.Subsection03_Projections.R00_03_01_RowSpaceForm.Corollary

/-!
Formalization of the Main Theorem of 00.03.01: the conditions (5a) and (5b) depend only on `W = row [H  H_A]`.
-/

namespace Q1.Section00_EquivalentReformulation.Subsection03_Projections.RowSpaceForm

open Module LinearMap
open Matrix
open Q1.Tools
open Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion

variable {K : Type*} [Field K]

/-- [Proposition] **Proposition 5（条件只依赖 W）**。对 `W = row [H  H_A]`：

1. `compressedAlgebraic H H_A`（即 (5a)）⟺ `π₂(W) ≤ π₁(W)`；
2. `compressedSpectral H H_A`（即 (5b)）⟺ 对每个 `λ`，`dim π_λ(W) = dim π₁(W)`。
-/
theorem conditions_via_W {q k : Type*} [Fintype q] [Fintype k]
    (H HA : Matrix q k K) :
    (compressedAlgebraic H HA ↔
      pi2 (pairRowSpace H HA) ≤ pi1 (pairRowSpace H HA)) ∧
    (compressedSpectral H HA ↔
      ∀ lam : K, Module.finrank K ↥(piLam lam (pairRowSpace H HA))
        = Module.finrank K ↥(pi1 (pairRowSpace H HA))) := by
  constructor
  · rw [compressedAlgebraic, rank_fromRows_eq_rank_iff, pi2_pairRowSpace, pi1_pairRowSpace]
  · constructor
    · intro h lam
      rw [piLam_pairRowSpace, pi1_pairRowSpace,
        ← rank_eq_finrank_rowSpace (lam • H - HA),
        ← rank_eq_finrank_rowSpace H]
      exact h lam
    · intro h lam
      have hlam := h lam
      rw [piLam_pairRowSpace, pi1_pairRowSpace,
        ← rank_eq_finrank_rowSpace (lam • H - HA),
        ← rank_eq_finrank_rowSpace H] at hlam
      exact hlam

/-- [Claim] **原始条件 (5a)(5b) ↔ 投影条件**：直接由压缩等价与 `conditions_via_W` 组合。 -/
theorem raw_conditions_via_W {p q n k : Type*}
    [Fintype p] [Fintype q] [Fintype n] [Fintype k]
    (C CA : Matrix p n K) (L LA : Matrix q n K) (N : Matrix n k K)
    (hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker) :
    (rawAlgebraic C CA L LA ↔
      pi2 (pairRowSpace (L * N) (LA * N)) ≤ pi1 (pairRowSpace (L * N) (LA * N))) ∧
    (rawSpectral C CA L LA ↔
      ∀ lam : K, Module.finrank K ↥(piLam lam (pairRowSpace (L * N) (LA * N)))
        = Module.finrank K ↥(pi1 (pairRowSpace (L * N) (LA * N)))) := by
  constructor
  · rw [Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion.rawAlgebraic_iff_compressed
      C CA L LA N hN]
    exact (conditions_via_W (L * N) (LA * N)).1
  · rw [Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion.rawSpectral_iff_compressed
      C CA L LA N hN]
    exact (conditions_via_W (L * N) (LA * N)).2



/-- **实数据的复谱版本**：把实矩阵 `H, H_A` 视为复矩阵后，
(5a)/(5b) 的投影形式对所有 `z : ℂ` 成立。 -/
theorem conditions_via_W_complex {q k : Type*} [Fintype q] [Fintype k]
    (H HA : Matrix q k ℝ) :
    (compressedAlgebraic (H.map (algebraMap ℝ ℂ)) (HA.map (algebraMap ℝ ℂ)) ↔
      pi2 (pairRowSpace (H.map (algebraMap ℝ ℂ)) (HA.map (algebraMap ℝ ℂ)))
        ≤ pi1 (pairRowSpace (H.map (algebraMap ℝ ℂ)) (HA.map (algebraMap ℝ ℂ)))) ∧
    (compressedSpectral (H.map (algebraMap ℝ ℂ)) (HA.map (algebraMap ℝ ℂ)) ↔
      ∀ z : ℂ,
        Module.finrank ℂ ↥(piLam z (pairRowSpace (H.map (algebraMap ℝ ℂ))
          (HA.map (algebraMap ℝ ℂ))))
          = Module.finrank ℂ ↥(pi1 (pairRowSpace (H.map (algebraMap ℝ ℂ))
            (HA.map (algebraMap ℝ ℂ))))) :=
  conditions_via_W (H.map (algebraMap ℝ ℂ)) (HA.map (algebraMap ℝ ℂ))


/-- **实数据的真实复化版本**：复矩阵的行对空间恰是实行对空间在 `rowPairLinear` 下的像，
因此 (5a)/(5b) 的复谱投影条件可以直接写成该像上的条件。 -/
theorem conditions_via_W_complex_of_real {q k : Type*} [Fintype q] [Fintype k]
    (H HA : Matrix q k ℝ) :
    (compressedAlgebraic (H.map (algebraMap ℝ ℂ)) (HA.map (algebraMap ℝ ℂ)) ↔
      pi2 ((Complexification.complexifySubmodule (pairRowSpace H HA)).map
          (rowPairLinear (ι := k)))
        ≤ pi1 ((Complexification.complexifySubmodule (pairRowSpace H HA)).map
          (rowPairLinear (ι := k)))) ∧
    (compressedSpectral (H.map (algebraMap ℝ ℂ)) (HA.map (algebraMap ℝ ℂ)) ↔
      ∀ z : ℂ,
        Module.finrank ℂ ↥(piLam z
          ((Complexification.complexifySubmodule (pairRowSpace H HA)).map
            (rowPairLinear (ι := k))))
          = Module.finrank ℂ ↥(pi1
            ((Complexification.complexifySubmodule (pairRowSpace H HA)).map
              (rowPairLinear (ι := k))))) := by
  rw [map_complexifySubmodule_pairRowSpace']
  exact conditions_via_W_complex H HA

end Q1.Section00_EquivalentReformulation.Subsection03_Projections.RowSpaceForm
