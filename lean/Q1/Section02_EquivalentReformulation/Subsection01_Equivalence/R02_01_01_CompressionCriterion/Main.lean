import Q1.Section00_EquivalentReformulation.Subsection01_Compression.R00_01_01_RankIdentity.Main
import Q1.Section00_EquivalentReformulation.Subsection01_Compression.R00_01_02_CompressionCriterion.Main
import Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.R00_02_01_AttainablePairs.Main
import Q1.Tools.RowSpace
import Q1.Section02_EquivalentReformulation.Tools.GeneralizedInverse

/-! 02.01.01：压缩判据（含秩恒等式）的 Section 02 接口。 -/

namespace Q1.Section02_EquivalentReformulation.Subsection01_Equivalence.CompressionCriterion

open Matrix
open Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion
open Q1.Section02_EquivalentReformulation.Tools.GeneralizedInverse

variable {K : Type*} [Field K]

/-- 02.01.01.1：秩恒等式。 -/
theorem rank_fromRows_eq_rank_add_rank_mul {m n p r : Type*}
    [Fintype m] [Fintype n] [Fintype p] [Fintype r]
    (P : Matrix m n K) (M : Matrix p n K) (N : Matrix n r K)
    (hN : N.mulVecLin.range = P.mulVecLin.ker) :
    (Matrix.fromRows P M).rank = P.rank + (M * N).rank :=
  Q1.Section00_EquivalentReformulation.Subsection01_Compression.RankIdentity.rank_fromRows_eq_rank_add_rank_mul
    P M N hN

/-- 02.01.01.4：`(5a)` 的行空间形式。 -/
theorem rawAlgebraic_iff_rowSpace {p q n k : Type*}
    [Fintype p] [Fintype q] [Fintype n] [Fintype k]
    (C CA : Matrix p n K) (L LA : Matrix q n K) (N : Matrix n k K)
    (hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker) :
    Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion.rawAlgebraic
        C CA L LA ↔
      Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion.rowSpace
        (LA * N) ≤
      Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion.rowSpace
        (L * N) :=
  Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion.rawAlgebraic_iff_rowSpace
    C CA L LA N hN

/-- 02.01.01.5：`(5a)` 的矩阵因子化形式。 -/
theorem algFactor_iff_rowSpace {p q n k : Type*}
    [Fintype p] [Fintype q] [Fintype n] [Fintype k] [DecidableEq q]
    (C CA : Matrix p n K) (L LA : Matrix q n K) (N : Matrix n k K)
    (hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker) :
    Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion.rawAlgebraic
        C CA L LA ↔
      ∃ F : Matrix q q K, LA * N = F * (L * N) := by
  constructor
  · intro h
    exact Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion.claim2_factor
      C CA L LA N hN h
  · rintro ⟨F, hF⟩
    apply (rawAlgebraic_iff_rowSpace C CA L LA N hN).mpr
    rw [hF]
    exact Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion.rowSpace_mul_le F (L * N)

/-- 02.01.01.6：`(5b)` 的逐点秩形式。 -/
theorem rawSpectral_iff_pointwiseRank {p q n k : Type*}
    [Fintype p] [Fintype q] [Fintype n] [Fintype k]
    (C CA : Matrix p n K) (L LA : Matrix q n K) (N : Matrix n k K)
    (hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker) :
    Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion.rawSpectral
        C CA L LA ↔
      ∀ lam : K, (lam • (L * N) - LA * N).rank = (L * N).rank :=
  Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion.rawSpectral_iff_compressed
    C CA L LA N hN

/-- 02.01.01.7：`(5b)` 蕴涵 `rank H_A = rank H`。 -/
theorem rank_HA_eq_rank_H {p q n k : Type*}
    [Fintype p] [Fintype q] [Fintype n] [Fintype k]
    (C CA : Matrix p n K) (L LA : Matrix q n K) (N : Matrix n k K)
    (hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker)
    (h : Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion.rawSpectral
      C CA L LA) :
    (LA * N).rank = (L * N).rank :=
  Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion.rank_HA_eq_rank_H_of_rawSpectral
    C CA L LA N hN h

/-- 02.01.01.8：行对矩阵 `M_pair`。列指标采用等价的 `k ⊕ k` 表示。 -/
abbrev pairMatrix {n k : Type*} [Fintype n] [Fintype k]
    (N : Matrix n k K) (A : Matrix n n K) : Matrix n (k ⊕ k) K :=
  Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.AttainablePairs.rowPairMatrix N A


/-- 02.01.01.3：压缩数据与矩阵束。 -/
structure CompressionData (q k : Type*) [Fintype q] [Fintype k] where
  H : Matrix q k K
  HA : Matrix q k K
  omega : ℕ
  homega : omega = H.rank

/-- 02.01.01.3：矩阵束 `P(λ) = λH - H_A`。 -/
def CompressionData.pencil {q k : Type*} [Fintype q] [Fintype k]
    (D : CompressionData (K := K) q k) (lam : K) : Matrix q k K :=
  lam • D.H - D.HA

/-- 02.01.01.3：由 `L,N,A` 取压缩数据；`ω = rank H`。 -/
noncomputable def compressionDataOf {q n k : Type*} [Fintype q] [Fintype n] [Fintype k]
    (L : Matrix q n K) (N : Matrix n k K) (A : Matrix n n K) :
    CompressionData (K := K) q k where
  H := L * N
  HA := L * A * N
  omega := (L * N).rank
  homega := rfl


/-- 02.01.01.2：核空间基矩阵 `N` 的构造。 -/
noncomputable def kernelBasisN {p n : ℕ} (C : Matrix (Fin p) (Fin n) K)
    (A : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n)
      (Fin (Module.finrank K
        (LinearMap.ker (Matrix.fromRows (C * A) C).mulVecLin))) K := by
  classical
  let T := Matrix.fromRows (C * A) C
  let b := Module.finBasis K (LinearMap.ker T.mulVecLin)
  exact fun i j => (b j : Fin n → K) i

private theorem kernelBasisN_mulVecLin {p n : ℕ} (C : Matrix (Fin p) (Fin n) K)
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
    Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.AttainablePairs.rowPairMatrix N A =
      Matrix.fromCols N (A * N) := by
  ext i j
  cases j <;> rfl

/-- 02.01.01.9：由块行 `[H_f  H_{A,f}]` 与内逆恢复自由行。 -/
def liftFreeRows {r n k : ℕ}
    (Hf HAf : Matrix (Fin r) (Fin k) K)
    (Md : Matrix (Fin k ⊕ Fin k) (Fin n) K) : Matrix (Fin r) (Fin n) K :=
  Matrix.fromCols Hf HAf * Md

/-- 公式 `R = [H_f  H_{A,f}] M_pair^†` 给出的自由行满足两条压缩行等式。 -/
theorem liftFreeRows_spec {r n k : ℕ}
    (N : Matrix (Fin n) (Fin k) K) (A : Matrix (Fin n) (Fin n) K)
    (Hf HAf : Matrix (Fin r) (Fin k) K)
    (Md : Matrix (Fin k ⊕ Fin k) (Fin n) K)
    (hMd : Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.AttainablePairs.rowPairMatrix N A *
        Md * Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.AttainablePairs.rowPairMatrix N A =
      Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.AttainablePairs.rowPairMatrix N A)
    (hpair : rowSpace (Matrix.fromCols Hf HAf) ≤
      rowSpace (Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.AttainablePairs.rowPairMatrix N A)) :
    let R := liftFreeRows Hf HAf Md
    R * N = Hf ∧ R * A * N = HAf := by
  classical
  let Z : Matrix (Fin r) (Fin k ⊕ Fin k) K := Matrix.fromCols Hf HAf
  have hZ : ∀ i, Z i ∈ rowSpace
      (Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.AttainablePairs.rowPairMatrix N A) :=
    fun i => hpair (Submodule.subset_span ⟨i, rfl⟩)
  have hlift : (Z * Md) *
      Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.AttainablePairs.rowPairMatrix N A = Z :=
    Q1.Section02_EquivalentReformulation.Tools.GeneralizedInverse.matrix_lift_with_generalized_inverse
      (Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.AttainablePairs.rowPairMatrix N A) Md Z hMd hZ
  let R : Matrix (Fin r) (Fin n) K := Z * Md
  have hrow : Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.AttainablePairs.rowPairMatrix N A =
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
        rowSpace (Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.AttainablePairs.rowPairMatrix N A) := by
  classical
  constructor
  · rintro ⟨R, hRN, hRAN⟩
    have hrow : Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.AttainablePairs.rowPairMatrix N A =
        Matrix.fromCols N (A * N) := rowPairMatrix_eq_fromCols N A
    have hRAN' : R * (A * N) = HAf := by
      simpa [Matrix.mul_assoc] using hRAN
    have hZ : R *
        Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.AttainablePairs.rowPairMatrix N A =
        Matrix.fromCols Hf HAf := by
      rw [hrow, Matrix.mul_fromCols, hRN, hRAN']
    rw [← hZ]
    exact Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion.rowSpace_mul_le
      R (Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.AttainablePairs.rowPairMatrix N A)
  · intro hpair
    obtain ⟨Md, hMd⟩ := exists_matrix_generalized_inverse
      (Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.AttainablePairs.rowPairMatrix N A)
    exact ⟨liftFreeRows Hf HAf Md, liftFreeRows_spec N A Hf HAf Md hMd hpair⟩

/-- 02.01.01.9：由底部块恢复 `L = [L_0; R]` 的完整压缩等式。 -/
theorem lift_compressed_data {r0 r n k : ℕ}
    (L0 : Matrix (Fin r0) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K) (A : Matrix (Fin n) (Fin n) K)
    (Hf HAf : Matrix (Fin r) (Fin k) K)
    (Md : Matrix (Fin k ⊕ Fin k) (Fin n) K)
    (hMd : Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.AttainablePairs.rowPairMatrix N A *
        Md * Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.AttainablePairs.rowPairMatrix N A =
      Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.AttainablePairs.rowPairMatrix N A)
    (hpair : rowSpace (Matrix.fromCols Hf HAf) ≤
      rowSpace (Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.AttainablePairs.rowPairMatrix N A)) :
    let R := liftFreeRows Hf HAf Md
    (Matrix.fromRows L0 R) * N = Matrix.fromRows (L0 * N) Hf ∧
      (Matrix.fromRows L0 R) * A * N = Matrix.fromRows (L0 * A * N) HAf := by
  obtain ⟨hRN, hRAN⟩ := liftFreeRows_spec N A Hf HAf Md hMd hpair
  constructor
  · rw [Matrix.fromRows_mul, hRN]
  · rw [Matrix.fromRows_mul, Matrix.fromRows_mul, hRAN]

end Q1.Section02_EquivalentReformulation.Subsection01_Equivalence.CompressionCriterion
