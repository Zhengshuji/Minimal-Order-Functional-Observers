import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
`Q1/Section02_FeasibilityCertificates/Subsection01_RankConsistency/R02_01_01_RankConsistency/Auxiliary.lean`

04.01.01 的辅助层（实矩阵）：增广列 `[M  c]`、其 Gram 矩阵 `MMᵀ + ccᵀ`，
以及"增广列不升秩 ⟺ c 在 M 的像中"。
-/

open Matrix Module LinearMap

namespace Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.RankGram.RankConsistency

/-- 列向量 `c` 看作 `m × 1` 矩阵。 -/
def colMatrix {m : ℕ} (c : Fin m → ℝ) : Matrix (Fin m) (Fin 1) ℝ :=
  Matrix.vecMulVec c (fun _ : Fin 1 => (1 : ℝ))

/-- 在 `M` 后面接一列 `c`。 -/
def augment {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ) :
    Matrix (Fin m) (Fin n ⊕ Fin 1) ℝ :=
  M.fromCols (colMatrix c)

/-- `c cᵀ` 是列向量与转置之积。 -/
theorem colMatrix_mul_transpose {m : ℕ} (c : Fin m → ℝ) :
    colMatrix c * (colMatrix c)ᵀ = Matrix.vecMulVec (m := Fin m) (n := Fin m) c c := by
  ext i j
  simp [colMatrix, Matrix.mul_apply, Matrix.vecMulVec, Matrix.transpose_apply]

/-- 增广矩阵的 Gram 矩阵是 `MMᵀ + ccᵀ`。 -/
theorem augment_mul_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ) :
    augment M c * (augment M c)ᵀ = M * Mᵀ + Matrix.vecMulVec (m := Fin m) (n := Fin m) c c := by
  rw [augment, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows,
    colMatrix_mul_transpose]

/-- 增广矩阵乘向量按列块展开。 -/
theorem augment_mulVec {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
    (u : Fin n → ℝ) (v : Fin 1 → ℝ) :
    (augment M c).mulVec (Sum.elim u v) = M.mulVec u + (colMatrix c).mulVec v := by
  rw [augment, Matrix.fromCols_mulVec]
  simp

/-- 附加列的乘法：`c * v = v 0 • c`。 -/
theorem colMatrix_mulVec {m : ℕ} (c : Fin m → ℝ) (v : Fin 1 → ℝ) :
    (colMatrix c).mulVec v = v 0 • c := by
  funext i
  show (∑ j : Fin 1, colMatrix c i j * v j) = v 0 * c i
  rw [Fin.sum_univ_one]
  simp [colMatrix, Matrix.vecMulVec, mul_comm]

/-- 线性映射形式的块展开。 -/
theorem augment_mulVecLin {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
    (w : Fin n ⊕ Fin 1 → ℝ) :
    (augment M c).mulVecLin w
      = M.mulVecLin (fun j => w (Sum.inl j)) + w (Sum.inr 0) • c := by
  have hw : w = Sum.elim (fun j => w (Sum.inl j)) (fun k => w (Sum.inr k)) := by
    funext x
    cases x <;> rfl
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, hw, augment_mulVec, colMatrix_mulVec]
  simp

/-- 接一列不改变秩，当且仅当 `c` 已在 `M` 的像中。 -/
theorem rank_augment_eq_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ) :
    (augment M c).rank = M.rank ↔ c ∈ LinearMap.range M.mulVecLin := by
  constructor
  · intro h
    have hle : M.mulVecLin.range ≤ (augment M c).mulVecLin.range := by
      rintro _ ⟨u, rfl⟩
      refine ⟨Sum.elim u 0, ?_⟩
      rw [augment_mulVecLin]
      simp
    have hfin : Module.finrank ℝ ↥(M.mulVecLin.range)
        = Module.finrank ℝ ↥((augment M c).mulVecLin.range) := by
      simpa [Matrix.rank] using h.symm
    have heq : M.mulVecLin.range = (augment M c).mulVecLin.range :=
      Submodule.eq_of_le_of_finrank_eq hle hfin
    have hc : c ∈ (augment M c).mulVecLin.range := by
      refine ⟨Pi.single (Sum.inr 0) (1 : ℝ), ?_⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
      ext i
      simp [augment, Matrix.col, Matrix.fromCols_apply_inr, colMatrix, Matrix.vecMulVec]
    rw [← heq] at hc
    exact hc
  · intro hc
    obtain ⟨b, hb⟩ := hc
    have hle : (augment M c).mulVecLin.range ≤ M.mulVecLin.range := by
      rintro _ ⟨w, rfl⟩
      rw [augment_mulVecLin, ← hb]
      refine ⟨fun j => w (Sum.inl j) + w (Sum.inr 0) * b j, ?_⟩
      have hsplit : (fun j => w (Sum.inl j) + w (Sum.inr 0) * b j)
          = (fun j => w (Sum.inl j)) + w (Sum.inr 0) • b := rfl
      rw [hsplit, map_add, map_smul]
    have hle' : M.mulVecLin.range ≤ (augment M c).mulVecLin.range := by
      rintro _ ⟨u, rfl⟩
      exact ⟨Sum.elim u 0, by rw [augment_mulVecLin]; simp⟩
    have heq : M.mulVecLin.range = (augment M c).mulVecLin.range := le_antisymm hle' hle
    rw [Matrix.rank, Matrix.rank, ← heq]

/-- 线性系统相容 ⟺ 右端在像中。 -/
theorem exists_solution_iff_mem_range {K E F : Type*} [Field K]
    [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
    (T : E →ₗ[K] F) (c : F) :
    (∃ b : E, T b = c) ↔ c ∈ LinearMap.range T :=
  LinearMap.mem_range.symm

/-- **Gram 秩判据**：`M b = c` 有解 ⟺ `rank (MMᵀ) = rank (MMᵀ + ccᵀ)`。 -/
theorem exists_mulVec_eq_iff_rank_gram {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (c : Fin m → ℝ) :
    (∃ b : Fin n → ℝ, M.mulVec b = c) ↔
      (M * Mᵀ).rank = (M * Mᵀ + Matrix.vecMulVec c c).rank := by
  have h1 : (M * Mᵀ).rank = M.rank := Matrix.rank_self_mul_transpose M
  have h2 : (M * Mᵀ + Matrix.vecMulVec c c).rank = (augment M c).rank := by
    rw [← augment_mul_transpose, Matrix.rank_self_mul_transpose]
  have hiff : M.rank = (augment M c).rank ↔ c ∈ LinearMap.range M.mulVecLin := by
    rw [eq_comm]
    exact rank_augment_eq_iff M c
  rw [h1, h2, hiff]
  exact (exists_solution_iff_mem_range M.mulVecLin c).symm

end Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.RankGram.RankConsistency
