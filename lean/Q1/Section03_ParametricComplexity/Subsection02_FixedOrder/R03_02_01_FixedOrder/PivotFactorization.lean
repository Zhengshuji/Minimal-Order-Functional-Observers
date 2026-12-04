import Q1.Section02_FeasibilityCertificates.Subsection03_Certificates.R02_03_01_ZeroFreeRows.BasisExtraction

/-! Pivot factorization for the fixed-order chart construction. -/

namespace Q1.Section03_ParametricComplexity.Subsection02_FixedOrder.PivotFactorization

open Matrix
open Q1.Section02_FeasibilityCertificates.Subsection03_Certificates.ZeroFreeRows

/-- Every matrix has a basis selected from its columns. The coefficient matrix
is unique and restricts to the identity on those columns. -/
theorem exists_pivot_factorization {K : Type*} [Field K] {q k ω : ℕ}
    (H : Matrix (Fin q) (Fin k) K) (hω : H.rank = ω) :
    ∃ j : Fin ω ↪ Fin k,
      LinearIndependent K (H.col ∘ j) ∧
      ∃! B : Matrix (Fin ω) (Fin k) K,
        (H.submatrix id j) * B = H ∧ B.submatrix id j = 1 := by
  classical
  have hdim : Module.finrank K (Submodule.span K (Set.range H.col)) = ω :=
    (Matrix.rank_eq_finrank_span_cols H).symm.trans hω
  obtain ⟨idx, hj, hli⟩ := exists_injective_linearIndependent H.col hdim
  let j : Fin ω ↪ Fin k := ⟨idx, hj⟩
  let X := H.submatrix id j
  have hXcol : X.col = H.col ∘ idx := rfl
  have hliX : LinearIndependent K X.col := hXcol.symm ▸ hli
  have hspan : Submodule.span K (Set.range X.col) = Submodule.span K (Set.range H.col) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨idx i, rfl⟩
    · rw [finrank_span_eq_card hliX, Fintype.card_fin, hdim]
  have hcols (i : Fin k) : ∃ b : Fin ω → K, X *ᵥ b = H.col i := by
    have hi : H.col i ∈ Submodule.span K (Set.range H.col) := Submodule.subset_span ⟨i, rfl⟩
    rw [← hspan, ← Matrix.range_mulVecLin] at hi
    exact hi
  choose coeff hcoeff using hcols
  let B : Matrix (Fin ω) (Fin k) K := fun a i => coeff i a
  have hXB : X * B = H := by
    ext a i
    exact congrFun (hcoeff i) a
  have hcancel {p : ℕ} (B₁ B₂ : Matrix (Fin ω) (Fin p) K)
      (h : X * B₁ = X * B₂) : B₁ = B₂ := by
    have hinj : Function.Injective (X *ᵥ ·) := Matrix.mulVec_injective_iff.mpr hliX
    ext a i
    have hcol : X *ᵥ B₁.col i = X *ᵥ B₂.col i := by
      funext b
      exact congrFun (congrFun h b) i
    exact congrFun (hinj hcol) a
  have hunit : B.submatrix id j = 1 := by
    apply hcancel
    rw [Matrix.mul_one]
    ext a i
    exact congrFun (congrFun hXB a) (j i)
  exact ⟨j, hli, B, ⟨hXB, hunit⟩, fun B' hB' => hcancel B' B (hB'.1.trans hXB.symm)⟩

/-- Selecting identity columns of the coordinate matrix recovers the
reduced matrix. Right multiplication by the coordinate matrix preserves rank. -/
theorem rank_mul_of_identity_pivot {K : Type*} [Field K] {q k ω : ℕ}
    (P : Matrix (Fin q) (Fin ω) K) (B : Matrix (Fin ω) (Fin k) K)
    (j : Fin ω → Fin k) (hj : B.submatrix id j = 1) :
    (P * B).rank = P.rank := by
  classical
  have hsub : (P * B).submatrix id j = P * B.submatrix id j := by
    ext i l
    rfl
  rw [hj, Matrix.mul_one] at hsub
  have h := Matrix.rank_submatrix_le (P * B) id j
  rw [hsub] at h
  exact le_antisymm (Matrix.rank_mul_le_left P B) h

/-- If the two full matrices have common column coordinates, their reduced
pencil has the same rank at each frequency over the base field. -/
theorem rank_pencil_of_identity_pivot {K : Type*} [Field K] {q k ω : ℕ}
    (X G : Matrix (Fin q) (Fin ω) K) (B : Matrix (Fin ω) (Fin k) K)
    (j : Fin ω → Fin k) (hj : B.submatrix id j = 1) (t : K) :
    (t • (X * B) - G * B).rank = (t • X - G).rank := by
  rw [← Matrix.smul_mul, ← Matrix.sub_mul]
  exact rank_mul_of_identity_pivot (t • X - G) B j hj

end Q1.Section03_ParametricComplexity.Subsection02_FixedOrder.PivotFactorization
