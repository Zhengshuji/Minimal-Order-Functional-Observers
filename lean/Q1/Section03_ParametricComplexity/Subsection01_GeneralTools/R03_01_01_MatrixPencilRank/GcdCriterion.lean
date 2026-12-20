import Mathlib
import Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.R03_01_01_MatrixPencilRank.Interface
import Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.R03_01_02_BezoutWindow.GcdCriterion

open Matrix Polynomial

namespace Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.MatrixPencilRank

open scoped BigOperators
open Q1.Section02_FeasibilityCertificates.Subsection03_Certificates.ZeroFreeRows

/-- The family of all `s × s` minors, indexed by all row/column maps. -/
noncomputable def minorFamily {n m s : ℕ} (H : Matrix (Fin n) (Fin m) ℂ[X]) :
    (Fin s → Fin n) × (Fin s → Fin m) → ℂ[X] :=
  fun p => minor H p.1 p.2

/-- A point is a common root of all `normalRank H`-maximal minors. -/
noncomputable def IsCommonRoot {n m : ℕ} (H : Matrix (Fin n) (Fin m) ℂ[X]) (z : ℂ) : Prop :=
  ∀ (ρ : Fin (Q1.Tools.NormalRank.normalRank H) → Fin n)
    (κ : Fin (Q1.Tools.NormalRank.normalRank H) → Fin m),
    (minor H ρ κ).eval z = 0

/-- A point has normal rank iff some maximal minor is nonzero there. -/
theorem pointRank_eq_normalRank_iff_exists_minor_eval_ne_zero {n m : ℕ}
    (H : Matrix (Fin n) (Fin m) ℂ[X]) (z : ℂ) :
    pointRank H z = Q1.Tools.NormalRank.normalRank H ↔
      ∃ (ρ : Fin (Q1.Tools.NormalRank.normalRank H) → Fin n)
        (κ : Fin (Q1.Tools.NormalRank.normalRank H) → Fin m),
        (minor H ρ κ).eval z ≠ 0 := by
  classical
  constructor
  · intro h
    let A : Matrix (Fin n) (Fin m) ℂ := H.map (Polynomial.eval z)
    have hArank : A.rank = Q1.Tools.NormalRank.normalRank H := by
      simpa [A, pointRank] using h
    obtain ⟨ρ, κ, _hρ, _hκ, hdet⟩ :=
      Q1.Section02_FeasibilityCertificates.Subsection03_Certificates.ZeroFreeRows.exists_det_submatrix_ne_zero_of_rank
        A (ω := Q1.Tools.NormalRank.normalRank H) hArank
    refine ⟨ρ, κ, ?_⟩
    have h := eval_maximalMinor H ρ κ z
    have hf : minor H ρ κ = maximalMinor H ρ κ := rfl
    rw [hf, h]
    exact hdet
  · rintro ⟨ρ, κ, hz⟩
    have hge : Q1.Tools.NormalRank.normalRank H ≤ pointRank H z := by
      have hdetz : ((H.map (Polynomial.eval z)).submatrix ρ κ).det ≠ 0 := by
        have h := eval_maximalMinor H ρ κ z
        have hf : minor H ρ κ = maximalMinor H ρ κ := rfl
        rw [hf] at hz
        rw [h] at hz
        exact hz
      have h :=
        Q1.Section02_FeasibilityCertificates.Subsection03_Certificates.ZeroFreeRows.rank_le_of_det_maximalMinor_ne_zero
          (H.map (Polynomial.eval z)) ρ κ hdetz
      simpa [pointRank] using h
    exact le_antisymm (rank_eval_le_normalRank H z) hge

/-- Full normal rank at all complex points iff the gcd of all maximal minors is `1`. -/
theorem fullRank_iff_minorGcd_eq_one {n m : ℕ} (H : Matrix (Fin n) (Fin m) ℂ[X])
    (_hs : 0 < Q1.Tools.NormalRank.normalRank H) :
    (∀ z : ℂ, pointRank H z = Q1.Tools.NormalRank.normalRank H) ↔
      Finset.univ.gcd (minorFamily H (s := Q1.Tools.NormalRank.normalRank H)) = 1 := by
  classical
  rw [Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.BezoutWindow.gcd_eq_one_iff_no_common_root]
  change (∀ z : ℂ, pointRank H z = Q1.Tools.NormalRank.normalRank H) ↔
    ∀ z : ℂ, ∃ p, (minorFamily H (s := Q1.Tools.NormalRank.normalRank H) p).eval z ≠ 0
  constructor
  · intro h z
    obtain ⟨ρ, κ, hz⟩ :=
      (pointRank_eq_normalRank_iff_exists_minor_eval_ne_zero H z).mp (h z)
    refine ⟨(ρ, κ), ?_⟩
    simpa [minorFamily] using hz
  · intro h z
    apply (pointRank_eq_normalRank_iff_exists_minor_eval_ne_zero H z).mpr
    obtain ⟨⟨ρ, κ⟩, hz⟩ := h z
    exact ⟨ρ, κ, by simpa [minorFamily] using hz⟩

/-- Rank drops exactly at the common roots of all maximal minors. -/
theorem rankDrop_iff_isCommonRoot {n m : ℕ} (H : Matrix (Fin n) (Fin m) ℂ[X]) (z : ℂ) :
    pointRank H z < Q1.Tools.NormalRank.normalRank H ↔ IsCommonRoot H z := by
  classical
  constructor
  · intro hlt ρ κ
    by_contra hne
    have heq : pointRank H z = Q1.Tools.NormalRank.normalRank H :=
      (pointRank_eq_normalRank_iff_exists_minor_eval_ne_zero H z).mpr ⟨ρ, κ, hne⟩
    omega
  · intro hcommon
    by_contra hnot
    have hle : pointRank H z ≤ Q1.Tools.NormalRank.normalRank H :=
      rank_eval_le_normalRank H z
    have heq : pointRank H z = Q1.Tools.NormalRank.normalRank H :=
      le_antisymm hle (Nat.le_of_not_lt hnot)
    obtain ⟨ρ, κ, hne⟩ :=
      (pointRank_eq_normalRank_iff_exists_minor_eval_ne_zero H z).mp heq
    exact hne (hcommon ρ κ)

end Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.MatrixPencilRank
