import Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.R00_02_01_AttainablePairs.MatrixBridge

/-! 04.03.02 的行提升接口。 -/

namespace Q1.Section04_MinimalOrder.Subsection03_Construction.Construction040302

noncomputable def liftRows {I E V : Type*} (ρ : E → V) (z : I → V)
    (hz : ∀ i, z i ∈ Set.range ρ) : I → E := fun i => (hz i).choose

theorem liftRows_spec {I E V : Type*} (ρ : E → V) (z : I → V)
    (hz : ∀ i, z i ∈ Set.range ρ) (i : I) : ρ (liftRows ρ z hz i) = z i :=
  (hz i).choose_spec

open Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion
open Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.AttainablePairs

/-- Every list of target rows in the row space of `M` has a preimage
with exactly the same number of rows, including an empty list. -/
theorem exists_matrix_lift {K I n k : Type*} [Field K] [Fintype n] [Fintype k]
    (M : Matrix n k K) (Z : Matrix I k K) (hZ : ∀ i, Z i ∈ rowSpace M) :
    ∃ R : Matrix I n K, R * M = Z := by
  classical
  have hpre : ∀ i, Z i ∈ Set.range M.transpose.mulVecLin := by
    intro i
    have h := hZ i
    rw [rowSpace_eq_range_transpose_mulVecLin] at h
    exact h
  refine ⟨liftRows M.transpose.mulVecLin Z hpre, ?_⟩
  ext i j
  have h := congrFun (liftRows_spec M.transpose.mulVecLin Z hpre i) j
  change Matrix.vecMul (liftRows M.transpose.mulVecLin Z hpre i) M j = Z i j
  simpa [Matrix.mulVec, dotProduct, mul_comm] using h

/-- A supplied generalized inverse gives the lifted rows by one matrix
multiplication. -/
theorem matrix_lift_with_generalized_inverse {K I n k : Type*} [Field K]
    [Fintype n] [Fintype k] (M : Matrix n k K) (G : Matrix k n K)
    (Z : Matrix I k K) (hG : M * G * M = M) (hZ : ∀ i, Z i ∈ rowSpace M) :
    (Z * G) * M = Z := by
  obtain ⟨R, hR⟩ := exists_matrix_lift M Z hZ
  rw [← hR, Matrix.mul_assoc R M G, Matrix.mul_assoc R (M * G) M, hG]

/-- Splitting the range inclusion and the surjection onto the range
gives a generalized inverse over the input field. -/
theorem exists_matrix_generalized_inverse {K n k : Type*} [Field K]
    [Fintype n] [Fintype k] (M : Matrix n k K) :
    ∃ G : Matrix k n K, M * G * M = M := by
  classical
  let F := Matrix.toLin' M
  let P := F.rangeRestrict
  let J := F.range.subtype
  obtain ⟨T, hT⟩ := LinearMap.exists_leftInverse_of_injective J
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hP : Function.Surjective P := by
    rintro ⟨y, x, hx⟩
    exact ⟨x, Subtype.ext hx⟩
  obtain ⟨S, hS⟩ := LinearMap.exists_rightInverse_of_surjective P
    (LinearMap.range_eq_top.mpr hP)
  refine ⟨LinearMap.toMatrix' (S.comp T), Matrix.toLin'.injective ?_⟩
  simp only [Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
  apply LinearMap.ext
  intro x
  change F (S (T (F x))) = F x
  have ht : T (F x) = P x := LinearMap.congr_fun hT (P x)
  rw [ht]
  exact congrArg Subtype.val (LinearMap.congr_fun hS (P x))

end Q1.Section04_MinimalOrder.Subsection03_Construction.Construction040302
