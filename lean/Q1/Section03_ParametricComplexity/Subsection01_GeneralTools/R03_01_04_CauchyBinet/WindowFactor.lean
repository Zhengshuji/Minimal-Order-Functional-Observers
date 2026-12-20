import Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.R03_01_04_CauchyBinet.Interface

open Matrix Polynomial
open scoped BigOperators

namespace Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.CauchyBinet

open Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.CauchyBinet.GramKernel

/-- The unique `ω`-element column subset of `Fin ω`. -/
noncomputable def topColSet (ω : ℕ) : Set.powersetCard (Fin ω) ω :=
  ⟨Finset.univ, by simp⟩

/-- Sum of a function on the unique `ω`-element subset of a `ω`-column set. -/
theorem sum_powersetCard_self {ω : ℕ} (f : Set.powersetCard (Fin ω) ω → ℝ) :
    ∑ J, f J = f (topColSet ω) := by
  classical
  letI : Unique (Set.powersetCard (Fin ω) ω) :=
    { default := topColSet ω
      uniq := fun J => Subtype.ext (by
        change (J : Finset (Fin ω)) = Finset.univ
        rw [← Finset.card_eq_iff_eq_univ]
        simp) }
  exact Fintype.sum_unique f

/-- A maximal minor of `Q * B` factors as the corresponding minor of `Q` times the
corresponding constant minor of `B`. -/
theorem maximalMinor_mul_map_C {q ω k : ℕ}
    (Q : Matrix (Fin q) (Fin ω) ℝ[X]) (B : Matrix (Fin ω) (Fin k) ℝ)
    (I : Set.powersetCard (Fin q) ω) (J : Set.powersetCard (Fin k) ω) :
    maximalMinor (Q * B.map Polynomial.C) (rowEmb I) (colEmb J) =
      maximalMinor Q (rowEmb I) (colEmb (topColSet ω)) *
        Polynomial.C ((B.submatrix id (colEmb J)).det) := by
  have hQ : maximalMinor Q (rowEmb I) (colEmb (topColSet ω)) =
      (Q.submatrix (rowEmb I) id).det := by
    simp [maximalMinor, topColSet, colEmb_univ]
  have hmat : (Q * B.map Polynomial.C).submatrix (rowEmb I) (colEmb J) =
      (Q.submatrix (rowEmb I) id) *
        (B.submatrix id (colEmb J)).map Polynomial.C := by
    ext a b
    simp [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.map_apply]
  rw [maximalMinor, hQ]
  change ((Q * B.map Polynomial.C).submatrix (rowEmb I) (colEmb J)).det = _
  rw [hmat, Matrix.det_mul]
  congr 1
  exact (RingHom.map_det (Polynomial.C : ℝ →+* ℝ[X])
    (B.submatrix id (colEmb J))).symm

/-- Coefficient form of the maximal-minor factorization. -/
theorem minorCoeff_mul_map_C {q ω k : ℕ}
    (Q : Matrix (Fin q) (Fin ω) ℝ[X]) (B : Matrix (Fin ω) (Fin k) ℝ)
    (a : ℕ) (I : Set.powersetCard (Fin q) ω) (J : Set.powersetCard (Fin k) ω) :
    minorCoeff (Q * B.map Polynomial.C) ω a I J =
      (B.submatrix id (colEmb J)).det *
        minorCoeff Q ω a I (topColSet ω) := by
  rw [minorCoeff, minorCoeff, maximalMinor_mul_map_C, Polynomial.coeff_mul_C]
  ring

/-- Coefficient Gram matrix of `Q` is the row-subset sum. -/
theorem coeffGram_eq_row_sum {q ω : ℕ} (Q : Matrix (Fin q) (Fin ω) ℝ[X])
    (a b : ℕ) :
    coeffGram Q ω a b =
      ∑ I : Set.powersetCard (Fin q) ω,
        minorCoeff Q ω a I (topColSet ω) * minorCoeff Q ω b I (topColSet ω) := by
  unfold coeffGram
  apply Finset.sum_congr rfl
  intro I _
  exact sum_powersetCard_self (fun J => minorCoeff Q ω a I J * minorCoeff Q ω b I J)

/-- Coefficient Gram scaling under right multiplication by a constant matrix. -/
theorem coeffGram_factor {q ω k : ℕ}
    (Q : Matrix (Fin q) (Fin ω) ℝ[X]) (B : Matrix (Fin ω) (Fin k) ℝ)
    (a b : ℕ) :
    coeffGram (Q * B.map Polynomial.C) ω a b =
      (B * Bᵀ).det * coeffGram Q ω a b := by
  classical
  have hterm : ∀ (I : Set.powersetCard (Fin q) ω) (J : Set.powersetCard (Fin k) ω),
      minorCoeff (Q * B.map Polynomial.C) ω a I J *
        minorCoeff (Q * B.map Polynomial.C) ω b I J =
      ((B.submatrix id (colEmb J)).det) ^ 2 *
        (minorCoeff Q ω a I (topColSet ω) *
          minorCoeff Q ω b I (topColSet ω)) := by
    intro I J
    rw [minorCoeff_mul_map_C, minorCoeff_mul_map_C]
    ring
  calc
    coeffGram (Q * B.map Polynomial.C) ω a b
      = ∑ I : Set.powersetCard (Fin q) ω,
          ∑ J : Set.powersetCard (Fin k) ω,
            minorCoeff (Q * B.map Polynomial.C) ω a I J *
              minorCoeff (Q * B.map Polynomial.C) ω b I J := by
          unfold coeffGram
          rfl
    _ = ∑ I : Set.powersetCard (Fin q) ω,
          ∑ J : Set.powersetCard (Fin k) ω,
            ((B.submatrix id (colEmb J)).det) ^ 2 *
              (minorCoeff Q ω a I (topColSet ω) *
                minorCoeff Q ω b I (topColSet ω)) := by
          exact Finset.sum_congr rfl fun I _ =>
            Finset.sum_congr rfl fun J _ => hterm I J
    _ = (∑ J : Set.powersetCard (Fin k) ω,
            ((B.submatrix id (colEmb J)).det) ^ 2) *
          (∑ I : Set.powersetCard (Fin q) ω,
            minorCoeff Q ω a I (topColSet ω) *
              minorCoeff Q ω b I (topColSet ω)) := by
          rw [Finset.sum_comm, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro y _
          rw [Finset.mul_sum]
    _ = (B * Bᵀ).det * coeffGram Q ω a b := by
          rw [← det_mul_transpose_eq_sum_det_sq B, ← coeffGram_eq_row_sum]

/-- Window Gram matrices scale by the Gram determinant under right multiplication. -/
theorem windowGram_factor {q ω k : ℕ}
    (Q : Matrix (Fin q) (Fin ω) ℝ[X]) (B : Matrix (Fin ω) (Fin k) ℝ) :
    windowGram ω (Q * B.map Polynomial.C) = (B * Bᵀ).det • windowGram ω Q := by
  ext t t'
  rw [windowGram_entry, Matrix.smul_apply, smul_eq_mul, windowGram_entry]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : (j : ℕ) ≤ (t : ℕ) ∧ (j : ℕ) ≤ (t' : ℕ)
  · simp [h, coeffGram_factor]
  · simp [h]

end Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.CauchyBinet
