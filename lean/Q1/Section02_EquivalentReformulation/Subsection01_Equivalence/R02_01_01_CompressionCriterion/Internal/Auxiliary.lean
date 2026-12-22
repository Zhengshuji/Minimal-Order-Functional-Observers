import Q1.Section02_EquivalentReformulation.Subsection01_Equivalence.R02_01_01_CompressionCriterion.Statements

/-! R02_01_01_CompressionCriterion 的辅助引理。 -/

namespace Q1.Section02_EquivalentReformulation.Subsection01_Equivalence.CompressionCriterion

open Matrix
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion
open Q1.Section02_EquivalentReformulation.Tools.GeneralizedInverse
variable {K : Type*} [Field K]

theorem kernelBasisN_mulVecLin {p n : ℕ} (C : Matrix (Fin p) (Fin n) K)
    (A : Matrix (Fin n) (Fin n) K) :
    (kernelBasisN C A).mulVecLin =
      (LinearMap.ker (Matrix.fromRows (C * A) C).mulVecLin).subtype.comp
        ((Module.finBasis K (LinearMap.ker (Matrix.fromRows (C * A) C).mulVecLin)).equivFun.symm.toLinearMap) := by
  classical
  let T := Matrix.fromRows (C * A) C
  let b := Module.finBasis K (LinearMap.ker T.mulVecLin)
  apply LinearMap.ext
  intro c
  ext i
  change (kernelBasisN C A *ᵥ c) i = (b.equivFun.symm c : Fin n → K) i
  simp [kernelBasisN, b, T, Matrix.mulVec, b.equivFun_symm_apply, dotProduct, mul_comm]

/-- 02.01.01.2：`col N = ker [C A; C]`。 -/
theorem kernelBasisN_range {p n : ℕ} (C : Matrix (Fin p) (Fin n) K)
    (A : Matrix (Fin n) (Fin n) K) :
    (kernelBasisN C A).mulVecLin.range =
      (Matrix.fromRows (C * A) C).mulVecLin.ker := by
  classical
  rw [kernelBasisN_mulVecLin, LinearMap.range_comp]
  have hsurj : Function.Surjective
      ((Module.finBasis K (LinearMap.ker (Matrix.fromRows (C * A) C).mulVecLin)).equivFun.symm :
        ((Fin (Module.finrank K (LinearMap.ker (Matrix.fromRows (C * A) C).mulVecLin))) → K) →
          LinearMap.ker (Matrix.fromRows (C * A) C).mulVecLin) :=
    (Module.finBasis K (LinearMap.ker (Matrix.fromRows (C * A) C).mulVecLin)).equivFun.symm.surjective
  rw [LinearMap.range_eq_top.mpr hsurj, Submodule.map_top, Submodule.range_subtype]

/-- 02.01.01.2：`N` 的列线性无关。 -/
theorem kernelBasisN_injective {p n : ℕ} (C : Matrix (Fin p) (Fin n) K)
    (A : Matrix (Fin n) (Fin n) K) :
    Function.Injective (kernelBasisN C A).mulVecLin := by
  classical
  rw [kernelBasisN_mulVecLin]
  intro c d h
  have h' : (Module.finBasis K (LinearMap.ker (Matrix.fromRows (C * A) C).mulVecLin)).equivFun.symm c =
      (Module.finBasis K (LinearMap.ker (Matrix.fromRows (C * A) C).mulVecLin)).equivFun.symm d :=
    Subtype.val_injective h
  exact (Module.finBasis K (LinearMap.ker (Matrix.fromRows (C * A) C).mulVecLin)).equivFun.symm.injective h'

/-- 02.01.01.9：行对矩阵与块列矩阵 `[N  AN]` 的同一性。 -/
theorem rowPairMatrix_eq_fromCols {n k : Type*} [Fintype n] [Fintype k]
    (N : Matrix n k K) (A : Matrix n n K) :
    Q1.Tools.LinearAlgebra.Subsection02_Subspaces.AttainablePairs.rowPairMatrix N A =
      Matrix.fromCols N (A * N) := by
  ext i j
  cases j <;> rfl

/-- 公式 `R = [H_f  H_{A,f}] M_pair^†` 给出的自由行满足两条压缩行等式。 -/
theorem liftFreeRows_spec {r n k : ℕ}
    (N : Matrix (Fin n) (Fin k) K) (A : Matrix (Fin n) (Fin n) K)
    (Hf HAf : Matrix (Fin r) (Fin k) K)
    (Md : Matrix (Fin k ⊕ Fin k) (Fin n) K)
    (hMd : Q1.Tools.LinearAlgebra.Subsection02_Subspaces.AttainablePairs.rowPairMatrix N A *
        Md * Q1.Tools.LinearAlgebra.Subsection02_Subspaces.AttainablePairs.rowPairMatrix N A =
      Q1.Tools.LinearAlgebra.Subsection02_Subspaces.AttainablePairs.rowPairMatrix N A)
    (hpair : rowSpace (Matrix.fromCols Hf HAf) ≤
      rowSpace (Q1.Tools.LinearAlgebra.Subsection02_Subspaces.AttainablePairs.rowPairMatrix N A)) :
    let R := liftFreeRows Hf HAf Md
    R * N = Hf ∧ R * A * N = HAf := by
  classical
  let Z : Matrix (Fin r) (Fin k ⊕ Fin k) K := Matrix.fromCols Hf HAf
  have hZ : ∀ i, Z i ∈ rowSpace
      (Q1.Tools.LinearAlgebra.Subsection02_Subspaces.AttainablePairs.rowPairMatrix N A) :=
    fun i => hpair (Submodule.subset_span ⟨i, rfl⟩)
  have hlift : (Z * Md) *
      Q1.Tools.LinearAlgebra.Subsection02_Subspaces.AttainablePairs.rowPairMatrix N A = Z :=
    Q1.Section02_EquivalentReformulation.Tools.GeneralizedInverse.matrix_lift_with_generalized_inverse
      (Q1.Tools.LinearAlgebra.Subsection02_Subspaces.AttainablePairs.rowPairMatrix N A) Md Z hMd hZ
  let R : Matrix (Fin r) (Fin n) K := Z * Md
  have hrow : Q1.Tools.LinearAlgebra.Subsection02_Subspaces.AttainablePairs.rowPairMatrix N A =
      Matrix.fromCols N (A * N) := rowPairMatrix_eq_fromCols N A
  have hlift' : Matrix.fromCols (R * N) (R * (A * N)) = Matrix.fromCols Hf HAf := by
    have h := hlift
    rw [hrow, show Z * Md = R from rfl, Matrix.mul_fromCols] at h
    simpa [Z] using h
  have hRN : R * N = Hf := by
    have h := congrArg Matrix.toCols₁ hlift'
    simpa using h
  have hRAN : R * (A * N) = HAf := by
    have h := congrArg Matrix.toCols₂ hlift'
    simpa using h
  refine ⟨hRN, ?_⟩
  rw [Matrix.mul_assoc]
  simpa [liftFreeRows, R, Z] using hRAN

/-- 02.01.01.9：提升条件等价于底部行对落在 `row M_pair` 中。 -/
theorem lift_compressed_data_iff {r n k : ℕ}
    (N : Matrix (Fin n) (Fin k) K) (A : Matrix (Fin n) (Fin n) K)
    (Hf HAf : Matrix (Fin r) (Fin k) K) :
    (∃ R : Matrix (Fin r) (Fin n) K, R * N = Hf ∧ R * A * N = HAf) ↔
      rowSpace (Matrix.fromCols Hf HAf) ≤
        rowSpace (Q1.Tools.LinearAlgebra.Subsection02_Subspaces.AttainablePairs.rowPairMatrix N A) := by
  classical
  constructor
  · rintro ⟨R, hRN, hRAN⟩
    have hrow : Q1.Tools.LinearAlgebra.Subsection02_Subspaces.AttainablePairs.rowPairMatrix N A =
        Matrix.fromCols N (A * N) := rowPairMatrix_eq_fromCols N A
    have hRAN' : R * (A * N) = HAf := by
      simpa [Matrix.mul_assoc] using hRAN
    have hZ : R *
        Q1.Tools.LinearAlgebra.Subsection02_Subspaces.AttainablePairs.rowPairMatrix N A =
        Matrix.fromCols Hf HAf := by
      rw [hrow, Matrix.mul_fromCols, hRN, hRAN']
    rw [← hZ]
    exact Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion.rowSpace_mul_le
      R (Q1.Tools.LinearAlgebra.Subsection02_Subspaces.AttainablePairs.rowPairMatrix N A)
  · intro hpair
    obtain ⟨Md, hMd⟩ := exists_matrix_generalized_inverse
      (Q1.Tools.LinearAlgebra.Subsection02_Subspaces.AttainablePairs.rowPairMatrix N A)
    exact ⟨liftFreeRows Hf HAf Md, liftFreeRows_spec N A Hf HAf Md hMd hpair⟩

end Q1.Section02_EquivalentReformulation.Subsection01_Equivalence.CompressionCriterion
