import Mathlib
import Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.R03_01_01_MatrixPencilRank.Interface
import Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.R03_01_01_MatrixPencilRank.GcdCriterion

open Matrix Polynomial

namespace Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.MatrixPencilRank

/-- Every pointwise rank is at least the minimum rank. -/
theorem minRank_le_pointRank {n m : ℕ} (H : Matrix (Fin n) (Fin m) ℂ[X]) (z : ℂ) :
    minRank H ≤ pointRank H z := by
  unfold minRank
  exact Nat.sInf_le ⟨z, rfl⟩

/-- The minimum rank equals the normal rank iff there is no common root of all
maximal minors. -/
theorem minRank_eq_normalRank_iff_no_commonRoot {n m : ℕ}
    (H : Matrix (Fin n) (Fin m) ℂ[X]) :
    minRank H = Q1.Tools.NormalRank.normalRank H ↔
      ∀ z : ℂ, ¬ IsCommonRoot H z := by
  classical
  constructor
  · intro hmin z hz
    have hdrop : pointRank H z < Q1.Tools.NormalRank.normalRank H :=
      (rankDrop_iff_isCommonRoot H z).mpr hz
    have hle : minRank H ≤ pointRank H z := minRank_le_pointRank H z
    omega
  · intro hno
    have hpoint : ∀ z : ℂ, pointRank H z = Q1.Tools.NormalRank.normalRank H := by
      intro z
      have hle : pointRank H z ≤ Q1.Tools.NormalRank.normalRank H :=
        rank_eval_le_normalRank H z
      have hnot : ¬ pointRank H z < Q1.Tools.NormalRank.normalRank H := by
        intro hlt
        exact hno z ((rankDrop_iff_isCommonRoot H z).mp hlt)
      exact le_antisymm hle (Nat.le_of_not_lt hnot)
    obtain ⟨z, hz⟩ := exists_pointRank_eq_minRank H
    rw [← hz, hpoint z]

/-- When a common root exists, the minimum rank is attained at a common root. -/
theorem exists_commonRoot_pointRank_eq_minRank {n m : ℕ}
    (H : Matrix (Fin n) (Fin m) ℂ[X]) (hcom : ∃ z : ℂ, IsCommonRoot H z) :
    ∃ z : ℂ, IsCommonRoot H z ∧
      pointRank H z = minRank H := by
  classical
  obtain ⟨z, hz⟩ := exists_pointRank_eq_minRank H
  refine ⟨z, ?_, hz⟩
  by_contra hzc
  have hfullz : pointRank H z = Q1.Tools.NormalRank.normalRank H := by
    have hle : pointRank H z ≤ Q1.Tools.NormalRank.normalRank H :=
      rank_eval_le_normalRank H z
    have hnot : ¬ pointRank H z < Q1.Tools.NormalRank.normalRank H := by
      intro hlt
      exact hzc ((rankDrop_iff_isCommonRoot H z).mp hlt)
    exact le_antisymm hle (Nat.le_of_not_lt hnot)
  obtain ⟨w, hw⟩ := hcom
  have hltw : pointRank H w < Q1.Tools.NormalRank.normalRank H :=
    (rankDrop_iff_isCommonRoot H w).mpr hw
  have hle : minRank H ≤ pointRank H w := minRank_le_pointRank H w
  omega

/-- On the common-root set, the minimum rank is the minimum pointwise rank. -/
theorem minRank_eq_commonRoot_min {n m : ℕ}
    (H : Matrix (Fin n) (Fin m) ℂ[X]) (hcom : ∃ z : ℂ, IsCommonRoot H z) :
    minRank H = sInf {r : ℕ | ∃ z : ℂ, IsCommonRoot H z ∧ pointRank H z = r} := by
  classical
  let B : Set ℕ := {r : ℕ | ∃ z : ℂ, IsCommonRoot H z ∧ pointRank H z = r}
  change minRank H = sInf B
  have hBne : B.Nonempty := by
    rcases hcom with ⟨z, hz⟩
    exact ⟨pointRank H z, z, hz, rfl⟩
  apply le_antisymm
  · -- `minRank ≤ sInf B`: take the element `sInf B ∈ B`.
    obtain ⟨z, _hzc, hzr⟩ := Nat.sInf_mem hBne
    rw [← hzr]
    exact minRank_le_pointRank H z
  · -- `sInf B ≤ minRank`: use a common root attaining `minRank`.
    obtain ⟨z, hzc, hzr⟩ := exists_commonRoot_pointRank_eq_minRank H hcom
    have hmem : minRank H ∈ B := by
      refine ⟨z, hzc, ?_⟩
      exact hzr
    exact Nat.sInf_le hmem

/-- The set of ranks at the roots of a chosen maximal minor, together with the
normal rank itself. -/
noncomputable def rootRankSet {n m : ℕ} (H : Matrix (Fin n) (Fin m) ℂ[X])
    (ρ0 : Fin (Q1.Tools.NormalRank.normalRank H) → Fin n)
    (κ0 : Fin (Q1.Tools.NormalRank.normalRank H) → Fin m) : Set ℕ :=
  {Q1.Tools.NormalRank.normalRank H} ∪
    {r : ℕ | ∃ z : ℂ, (minor H ρ0 κ0).eval z = 0 ∧ pointRank H z = r}

/-- For any nonzero maximal minor `f`, the minimum rank is the minimum over
`{s}` and the pointwise ranks at the roots of `f`. -/
theorem minRank_via_roots_of_minor {n m : ℕ}
    (H : Matrix (Fin n) (Fin m) ℂ[X])
    (ρ0 : Fin (Q1.Tools.NormalRank.normalRank H) → Fin n)
    (κ0 : Fin (Q1.Tools.NormalRank.normalRank H) → Fin m)
    (_hf : minor H ρ0 κ0 ≠ 0) :
    minRank H = sInf (rootRankSet H ρ0 κ0) := by
  classical
  let s := Q1.Tools.NormalRank.normalRank H
  have hAne : (rootRankSet H ρ0 κ0).Nonempty := by
    refine ⟨s, ?_⟩
    rw [rootRankSet, Set.mem_union]
    left
    rfl
  by_cases hcom : ∃ z : ℂ, IsCommonRoot H z
  · have hmin_lt : minRank H < s := by
      obtain ⟨z, hz⟩ := hcom
      have hdrop : pointRank H z < s := (rankDrop_iff_isCommonRoot H z).mpr hz
      have hle : minRank H ≤ pointRank H z := minRank_le_pointRank H z
      omega
    have hlower : ∀ r ∈ rootRankSet H ρ0 κ0, minRank H ≤ r := by
      intro r hr
      rw [rootRankSet, Set.mem_union] at hr
      rcases hr with hr | ⟨z, _hzf, rfl⟩
      · rw [Set.mem_singleton_iff] at hr
        rw [hr]
        exact hmin_lt.le
      · exact minRank_le_pointRank H z
    have hmem : minRank H ∈ rootRankSet H ρ0 κ0 := by
      obtain ⟨z, hzc, hzr⟩ := exists_commonRoot_pointRank_eq_minRank H hcom
      rw [rootRankSet, Set.mem_union]
      right
      exact ⟨z, hzc ρ0 κ0, hzr⟩
    exact le_antisymm
      (hlower (sInf (rootRankSet H ρ0 κ0)) (Nat.sInf_mem hAne))
      (Nat.sInf_le hmem)
  · have hno : ∀ z : ℂ, ¬ IsCommonRoot H z := by
      intro z hz
      exact hcom ⟨z, hz⟩
    have hmin_eq : minRank H = s :=
      (minRank_eq_normalRank_iff_no_commonRoot H).mpr hno
    have hs_in : s ∈ rootRankSet H ρ0 κ0 := by
      rw [rootRankSet, Set.mem_union]
      left
      rfl
    have hAeq : ∀ r ∈ rootRankSet H ρ0 κ0, r = s := by
      intro r hr
      rw [rootRankSet, Set.mem_union] at hr
      rcases hr with hr | ⟨z, _hzf, rfl⟩
      · simpa using hr
      · have hnot : ¬ IsCommonRoot H z := by
          intro hc
          exact hcom ⟨z, hc⟩
        have hle : pointRank H z ≤ s := rank_eval_le_normalRank H z
        have hnotlt : ¬ pointRank H z < s := by
          intro hlt
          exact hnot ((rankDrop_iff_isCommonRoot H z).mp hlt)
        exact le_antisymm hle (Nat.le_of_not_lt hnotlt)
    have hS_eq : sInf (rootRankSet H ρ0 κ0) = s := by
      apply le_antisymm
      · exact Nat.sInf_le hs_in
      · have hmem := Nat.sInf_mem hAne
        exact (hAeq (sInf (rootRankSet H ρ0 κ0)) hmem).ge
    rw [hmin_eq, hS_eq]

end Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.MatrixPencilRank
