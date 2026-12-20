import Mathlib
import Q1.Tools.NormalRank
import Q1.Tools.MinorRank

open Matrix Polynomial

namespace Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.MatrixPencilRank

open scoped Cardinal

open Q1.Section02_FeasibilityCertificates.Subsection03_Certificates.ZeroFreeRows

/-- Rank of the specialization `H(z)`. -/
noncomputable def pointRank {n m : ℕ} (H : Matrix (Fin n) (Fin m) ℂ[X]) (z : ℂ) : ℕ :=
  (H.map (Polynomial.eval z)).rank

/-- A minor selected by arbitrary row and column maps (not necessarily injective). -/
noncomputable def minor {n m s : ℕ} (H : Matrix (Fin n) (Fin m) ℂ[X])
    (ρ : Fin s → Fin n) (κ : Fin s → Fin m) : ℂ[X] :=
  (H.submatrix ρ κ).det

/-- Minimum rank over all complex points. -/
noncomputable def minRank {n m : ℕ} (H : Matrix (Fin n) (Fin m) ℂ[X]) : ℕ :=
  sInf {r : ℕ | ∃ z : ℂ, pointRank H z = r}

/-- The specialization rank is bounded by the normal rank. -/
theorem rank_eval_le_normalRank {n m : ℕ} (H : Matrix (Fin n) (Fin m) ℂ[X]) (z : ℂ) :
    pointRank H z ≤ Q1.Tools.NormalRank.normalRank H := by
  classical
  let A : Matrix (Fin n) (Fin m) ℂ := H.map (Polynomial.eval z)
  let B : Matrix (Fin n) (Fin m) (FractionRing ℂ[X]) :=
    H.map (algebraMap ℂ[X] (FractionRing ℂ[X]))
  obtain ⟨ρ, κ, _hρ, _hκ, hdet⟩ :=
    Q1.Section02_FeasibilityCertificates.Subsection03_Certificates.ZeroFreeRows.exists_det_submatrix_ne_zero_of_rank
      A (ω := A.rank) rfl
  let f : ℂ[X] := (H.submatrix ρ κ).det
  have hfeval : f.eval z ≠ 0 := by
    have h := eval_maximalMinor H ρ κ z
    have hf : f = maximalMinor H ρ κ := rfl
    rw [hf, h]
    exact hdet
  have hf : f ≠ 0 := by
    intro h
    apply hfeval
    simp [h]
  have hBdet : (B.submatrix ρ κ).det ≠ 0 := by
    intro hzero
    have hsub : B.submatrix ρ κ = (H.submatrix ρ κ).map
        (algebraMap ℂ[X] (FractionRing ℂ[X])) := by
      ext i j
      rfl
    have hmapdet : algebraMap ℂ[X] (FractionRing ℂ[X]) f =
        (B.submatrix ρ κ).det := by
      rw [hsub]
      exact RingHom.map_det (algebraMap ℂ[X] (FractionRing ℂ[X])) (H.submatrix ρ κ)
    have hzeroφ : algebraMap ℂ[X] (FractionRing ℂ[X]) f = 0 := by
      rw [hmapdet, hzero]
    have hfinj : Function.Injective (algebraMap ℂ[X] (FractionRing ℂ[X])) :=
      IsFractionRing.injective ℂ[X] (FractionRing ℂ[X])
    exact hf (hfinj (by simpa using hzeroφ))
  have hle : A.rank ≤ B.rank :=
    Q1.Section02_FeasibilityCertificates.Subsection03_Certificates.ZeroFreeRows.rank_le_of_det_maximalMinor_ne_zero
      B ρ κ hBdet
  simpa [A, B, pointRank, Q1.Tools.NormalRank.normalRank] using hle

/-- Normal rank zero iff the polynomial matrix is zero. -/
theorem normalRank_eq_zero_iff {n m : ℕ} (H : Matrix (Fin n) (Fin m) ℂ[X]) :
    Q1.Tools.NormalRank.normalRank H = 0 ↔ H = 0 := by
  classical
  constructor
  · intro hrank
    by_contra hH
    have hex : ∃ i j, H i j ≠ 0 := by
      by_contra h
      apply hH
      apply Matrix.ext
      intro i j
      by_contra hij
      exact h ⟨i, j, hij⟩
    obtain ⟨i, j, hij⟩ := hex
    let A : Matrix (Fin n) (Fin m) (FractionRing ℂ[X]) :=
      H.map (algebraMap ℂ[X] (FractionRing ℂ[X]))
    have hAij : A i j ≠ 0 := by
      intro h0
      have hfinj : Function.Injective (algebraMap ℂ[X] (FractionRing ℂ[X])) :=
        IsFractionRing.injective ℂ[X] (FractionRing ℂ[X])
      have hzero : algebraMap ℂ[X] (FractionRing ℂ[X]) (H i j) = 0 := by
        simpa [A] using h0
      apply hij
      apply hfinj
      simpa using hzero
    let ρ : Fin 1 → Fin n := fun _ => i
    let κ : Fin 1 → Fin m := fun _ => j
    have hdet : (A.submatrix ρ κ).det ≠ 0 := by
      simpa [A, ρ, κ, Matrix.det_fin_one] using hAij
    have hpos : 1 ≤ A.rank :=
      Q1.Section02_FeasibilityCertificates.Subsection03_Certificates.ZeroFreeRows.rank_le_of_det_maximalMinor_ne_zero
        A ρ κ hdet
    have hAzero : A.rank = 0 := by
      simpa [A, Q1.Tools.NormalRank.normalRank] using hrank
    omega
  · intro hzero
    subst H
    simp [Q1.Tools.NormalRank.normalRank]

/-- The normal rank is attained at some complex point. -/
theorem exists_rank_eval_eq_normalRank {n m : ℕ} (H : Matrix (Fin n) (Fin m) ℂ[X]) :
    ∃ z : ℂ, pointRank H z = Q1.Tools.NormalRank.normalRank H := by
  classical
  by_cases hzeroRank : Q1.Tools.NormalRank.normalRank H = 0
  · refine ⟨0, ?_⟩
    have hH0 : H = 0 := (normalRank_eq_zero_iff H).mp hzeroRank
    rw [hH0]
    simp [pointRank, Q1.Tools.NormalRank.normalRank]
  · let B : Matrix (Fin n) (Fin m) (FractionRing ℂ[X]) :=
      H.map (algebraMap ℂ[X] (FractionRing ℂ[X]))
    have hBrank : B.rank = Q1.Tools.NormalRank.normalRank H := rfl
    obtain ⟨ρ, κ, _hρ, _hκ, hdet⟩ :=
      Q1.Section02_FeasibilityCertificates.Subsection03_Certificates.ZeroFreeRows.exists_det_submatrix_ne_zero_of_rank
        B (ω := B.rank) (by rfl)
    let f : ℂ[X] := (H.submatrix ρ κ).det
    have hf : f ≠ 0 := by
      intro h
      have hsub : B.submatrix ρ κ = (H.submatrix ρ κ).map
          (algebraMap ℂ[X] (FractionRing ℂ[X])) := by
        ext i j
        rfl
      have hmapdet : algebraMap ℂ[X] (FractionRing ℂ[X]) f =
          (B.submatrix ρ κ).det := by
        rw [hsub]
        exact RingHom.map_det (algebraMap ℂ[X] (FractionRing ℂ[X])) (H.submatrix ρ κ)
      have hzeroφ : algebraMap ℂ[X] (FractionRing ℂ[X]) f = 0 := by
        rw [h]
        simp
      have hdet0 : (B.submatrix ρ κ).det = 0 := by
        rw [← hmapdet, hzeroφ]
      exact hdet hdet0
    have hcard : (f.natDegree : Cardinal) < #ℂ := by
      rw [Cardinal.mk_complex]
      exact Cardinal.natCast_lt_aleph0.trans Cardinal.aleph0_lt_continuum
    obtain ⟨z, hz⟩ :=
      Polynomial.exists_eval_ne_zero_of_natDegree_lt_card f hf hcard
    refine ⟨z, ?_⟩
    have hup : pointRank H z ≤ Q1.Tools.NormalRank.normalRank H :=
      rank_eval_le_normalRank H z
    have hzrank : B.rank ≤ pointRank H z := by
      have hdetz : ((H.map (Polynomial.eval z)).submatrix ρ κ).det ≠ 0 := by
        have h := eval_maximalMinor H ρ κ z
        have hfmax : f = maximalMinor H ρ κ := rfl
        rw [hfmax, h] at hz
        exact hz
      have h :=
        Q1.Section02_FeasibilityCertificates.Subsection03_Certificates.ZeroFreeRows.rank_le_of_det_maximalMinor_ne_zero
          (H.map (Polynomial.eval z)) ρ κ hdetz
      simpa [pointRank] using h
    exact le_antisymm hup (by simpa [hBrank] using hzrank)

/-- The pointwise rank attains the minimum rank. -/
theorem exists_pointRank_eq_minRank {n m : ℕ} (H : Matrix (Fin n) (Fin m) ℂ[X]) :
    ∃ z : ℂ, pointRank H z = minRank H := by
  classical
  unfold minRank
  have hmem : sInf {r : ℕ | ∃ z : ℂ, pointRank H z = r} ∈
      {r : ℕ | ∃ z : ℂ, pointRank H z = r} := by
    apply Nat.sInf_mem
    exact ⟨pointRank H 0, 0, rfl⟩
  simpa using hmem

end Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.MatrixPencilRank
