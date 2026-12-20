import Mathlib
import Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.R03_01_01_MatrixPencilRank.Interface

open Matrix Polynomial

namespace Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.MatrixPencilRank

open Q1.Section02_FeasibilityCertificates.Subsection03_Certificates.ZeroFreeRows

/-- A determinant of a matrix whose entries have degree at most one has degree at most
the matrix size. -/
theorem natDegree_det_le_one {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ[X]) (h : ∀ i j, (M i j).natDegree ≤ 1) :
    M.det.natDegree ≤ Fintype.card n := by
  classical
  rw [Matrix.det_apply']
  refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ
    (fun σ : Equiv.Perm n => ((Equiv.Perm.sign σ : ℤ) : ℂ[X]) * ∏ i, M (σ i) i)
    (fun σ _ => ?_)
  have hε : (((Equiv.Perm.sign σ : ℤ) : ℂ[X])).natDegree ≤ 0 := by
    simp
  have hprod : (∏ i : n, M (σ i) i).natDegree ≤ Fintype.card n := by
    refine le_trans (Polynomial.natDegree_prod_le (s := Finset.univ)
      (f := fun i => M (σ i) i)) ?_
    have hsum : (∑ i : n, (M (σ i) i).natDegree) ≤ ∑ _i : n, 1 :=
      Finset.sum_le_sum (fun i _ => h (σ i) i)
    simpa [Finset.sum_const, Finset.card_univ, smul_eq_mul] using hsum
  calc
    (((Equiv.Perm.sign σ : ℤ) : ℂ[X]) * ∏ i, M (σ i) i).natDegree
        ≤ (((Equiv.Perm.sign σ : ℤ) : ℂ[X])).natDegree +
            (∏ i : n, M (σ i) i).natDegree := Polynomial.natDegree_mul_le
    _ ≤ 0 + Fintype.card n := Nat.add_le_add hε hprod
    _ = Fintype.card n := Nat.zero_add _

/-- For a degree-≤-1 matrix pencil, the normal rank is attained at an integer point
`t ∈ {0,...,min n m}`. -/
theorem exists_int_point_rank_eq_normalRank {n m : ℕ}
    (H : Matrix (Fin n) (Fin m) ℂ[X])
    (hdeg : ∀ i j, (H i j).natDegree ≤ 1) :
    ∃ t : ℕ, t ≤ min n m ∧
      pointRank H (t : ℂ) = Q1.Tools.NormalRank.normalRank H := by
  classical
  by_cases hzeroRank : Q1.Tools.NormalRank.normalRank H = 0
  · refine ⟨0, Nat.zero_le _, ?_⟩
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
    have hdegf : f.natDegree ≤ B.rank := by
      have hsubdeg : ∀ i j, ((H.submatrix ρ κ) i j).natDegree ≤ 1 := by
        intro i j
        exact hdeg (ρ i) (κ j)
      have h := natDegree_det_le_one (H.submatrix ρ κ) hsubdeg
      simpa [f] using h
    have hsle : B.rank ≤ min n m := by
      rw [le_min_iff]
      constructor
      · simpa using Matrix.rank_le_card_height (A := B)
      · simpa using Matrix.rank_le_card_width (A := B)
    have hnotall : ¬ ∀ t : ℕ, t ≤ min n m → f.eval (t : ℂ) = 0 := by
      intro hall
      let S : Finset ℂ := (Finset.range (min n m + 1)).image (fun t : ℕ => (t : ℂ))
      have hcard : S.card = min n m + 1 := by
        rw [Finset.card_image_of_injective _ Nat.cast_injective]
        simp
      have heval : ∀ z ∈ S, f.eval z = 0 := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨t, ht, rfl⟩
        exact hall t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))
      have hdegS : f.natDegree < S.card := by
        rw [hcard]
        omega
      exact hf (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' f S heval hdegS)
    push_neg at hnotall
    obtain ⟨t, htle, hteval⟩ := hnotall
    refine ⟨t, htle, ?_⟩
    have hup : pointRank H (t : ℂ) ≤ Q1.Tools.NormalRank.normalRank H :=
      rank_eval_le_normalRank H (t : ℂ)
    have hzrank : B.rank ≤ pointRank H (t : ℂ) := by
      have hdetz : ((H.map (Polynomial.eval (t : ℂ))).submatrix ρ κ).det ≠ 0 := by
        have h := eval_maximalMinor H ρ κ (t : ℂ)
        have hfmax : f = maximalMinor H ρ κ := rfl
        rw [hfmax, h] at hteval
        exact hteval
      have h :=
        Q1.Section02_FeasibilityCertificates.Subsection03_Certificates.ZeroFreeRows.rank_le_of_det_maximalMinor_ne_zero
          (H.map (Polynomial.eval (t : ℂ))) ρ κ hdetz
      simpa [pointRank] using h
    exact le_antisymm hup (by simpa [hBrank] using hzrank)

end Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.MatrixPencilRank
