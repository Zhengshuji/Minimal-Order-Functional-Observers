import Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.R01_01_01_SystemModel.Main
import Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.R01_01_02_InputEncoding.Main
import Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.R01_03_02_ModelRelationsAndReductions.Auxiliary
import Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.R01_03_02_ModelRelationsAndReductions.Stack
import Q1.Tools.Complexity.PolynomialTime

/-!
`Q1/Section01_ProblemDefinition/Subsection03_OtherModelsAndReductions/R01_03_02_ModelRelationsAndReductions/BitLength.lean`

01.03.02 的位长/输出规模部分：行堆叠不改变两份矩阵的总位长，而是把两份
位长相加；因此行堆叠映射是一个多项式规模的映射。这里尚不声称多项式时间可计算性；
后者需要额外的执行语义/图灵机证书。
-/

namespace Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.ModelRelationsAndReductions

open Matrix
open Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.InputEncoding
open Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.SystemModel
open Q1.Tools.Complexity

/-- `rowStack M N` 的总位长等于两份矩阵总位长之和。 -/
theorem bitsMatrix_rowStack {m k n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℚ) (N : Matrix (Fin k) (Fin n) ℚ) :
    bitsMatrix (rowStack M N) = bitsMatrix M + bitsMatrix N := by
  unfold rowStack
  exact bitsMatrix_fromRows_fin M N

/-- 行堆叠的最大分量位长等于两块中的较大者。 -/
theorem BitsMatrix_rowStack {m k n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℚ) (N : Matrix (Fin k) (Fin n) ℚ) :
    BitsMatrix (rowStack M N) = max (BitsMatrix M) (BitsMatrix N) := by
  apply le_antisymm
  · unfold rowStack
    exact BitsMatrix_fromRows_fin_le M N
  · refine max_le ?_ ?_
    · have hMsub : (rowStack M N).submatrix
          (fun i : Fin m => finSumFinEquiv (Sum.inl i)) id = M := by
        ext i j
        simp [rowStack, Matrix.reindex_apply, Matrix.submatrix, Matrix.fromRows_apply_inl]
      have h := BitsMatrix_submatrix_le (rowStack M N)
        (fun i : Fin m => finSumFinEquiv (Sum.inl i)) id
      rw [hMsub] at h
      exact h
    · have hNsub : (rowStack M N).submatrix
          (fun i : Fin k => finSumFinEquiv (Sum.inr i)) id = N := by
        ext i j
        simp [rowStack, Matrix.reindex_apply, Matrix.submatrix, Matrix.fromRows_apply_inr]
      have h := BitsMatrix_submatrix_le (rowStack M N)
        (fun i : Fin k => finSumFinEquiv (Sum.inr i)) id
      rw [hNsub] at h
      exact h

/-- 将两块有理矩阵行堆叠，在“两份输入位长之和 → 输出位长”的规模度量下是多项式规模映射。 -/
theorem polySizeMap_rowStack {m k n : ℕ} :
    PolySizeMap
      (fun X : Matrix (Fin m) (Fin n) ℚ × Matrix (Fin k) (Fin n) ℚ =>
        bitsMatrix X.1 + bitsMatrix X.2)
      (fun M : Matrix (Fin (m + k)) (Fin n) ℚ => bitsMatrix M)
      (fun X : Matrix (Fin m) (Fin n) ℚ × Matrix (Fin k) (Fin n) ℚ =>
        rowStack X.1 X.2) := by
  refine ⟨1, 1, by decide, ?_⟩
  intro X
  rcases X with ⟨M, N⟩
  simp [bitsMatrix_rowStack]

/-- 带位长计算的有理系统数据。实际模型使用实数矩阵；这里的有理数据层用于
01.01.02 的位长尺度与 01.03.02 的复杂度/规模估计。 -/
structure RatSystemData (n p r0 : ℕ) where
  A : Matrix (Fin n) (Fin n) ℚ
  C : Matrix (Fin p) (Fin n) ℚ
  L0 : Matrix (Fin r0) (Fin n) ℚ

/-- 有理系统数据的输入总位长 $\mathcal L$。 -/
def RatSystemData.inputBits {n p r0 : ℕ} (D : RatSystemData n p r0) : ℕ :=
  Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.InputEncoding.inputBits D.A D.C D.L0

/-- 有理系统数据的最大分量位长尺度。 -/
def RatSystemData.inputMaxBits {n p r0 : ℕ} (D : RatSystemData n p r0) : ℕ :=
  Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.InputEncoding.inputMaxBits
    D.A D.C D.L0

/-- 有理实例前端的行堆叠：把 `C` 并入固定行块，`r₀' = r₀ + p`。 -/
def ratStackData {n p r0 : ℕ} (D : RatSystemData n p r0) :
    RatSystemData n p (r0 + p) where
  A := D.A
  C := D.C
  L0 := rowStack D.L0 D.C

/-- 固定行块前 `r₀` 行（反向删去 `C` 块时使用）。 -/
def ratUnstackData {n p r0 : ℕ} (D : RatSystemData n p (r0 + p)) :
    RatSystemData n p r0 where
  A := D.A
  C := D.C
  L0 := D.L0.submatrix (Fin.castLE (Nat.le_add_right r0 p)) id

/-- 有理矩阵逐项嵌入实数不改变行堆叠。 -/
theorem map_rowStack {R S : Type*} (f : R → S) {m k n : ℕ}
    (M : Matrix (Fin m) (Fin n) R) (N : Matrix (Fin k) (Fin n) R) :
    (rowStack M N).map f = rowStack (M.map f) (N.map f) := by
  ext i j
  rcases h : finSumFinEquiv.symm i with a | b <;>
    simp [rowStack, Matrix.reindex_apply, Matrix.submatrix, Matrix.fromRows_apply_inl,
      Matrix.fromRows_apply_inr, h]

/-- 有理系统数据逐项嵌入 `ℝ`，得到 01.01.01 的实系统数据。 -/
noncomputable def RatSystemData.toReal {n p r0 : ℕ} (D : RatSystemData n p r0) :
    SystemData n p r0 where
  A := D.A.map (fun q : ℚ => (q : ℝ))
  C := D.C.map (fun q : ℚ => (q : ℝ))
  L0 := D.L0.map (fun q : ℚ => (q : ℝ))

/-- 有理层的行堆叠与实语义层的 `stackData` 相容。 -/
theorem toReal_ratStackData {n p r0 : ℕ} (D : RatSystemData n p r0) :
    (ratStackData D).toReal = stackData D.toReal := by
  cases D with
  | mk A C L0 =>
    simp only [RatSystemData.toReal, ratStackData, stackData]
    rw [map_rowStack]

/-- 有理层先堆叠再取回前 `r₀` 行，恢复原数据。 -/
theorem ratUnstackData_stackData {n p r0 : ℕ} (D : RatSystemData n p r0) :
    ratUnstackData (ratStackData D) = D := by
  cases D with
  | mk A C L0 =>
    simp only [ratUnstackData, ratStackData]
    have h := firstRows_rowStack L0 C
    simpa [firstRows] using h

/-- 逐项映射与子矩阵交换。 -/
theorem map_submatrix {R S : Type*} (f : R → S) {m n m' n' : Type*}
    (M : Matrix m n R) (r : m' → m) (c : n' → n) :
    (M.submatrix r c).map f = (M.map f).submatrix r c := by
  ext i j
  rfl

/-- 有理层的取前 `r₀` 行与实语义层的 `unstackData` 相容。 -/
theorem toReal_ratUnstackData {n p r0 : ℕ} (D : RatSystemData n p (r0 + p)) :
    (ratUnstackData D).toReal = unstackData D.toReal := by
  cases D with
  | mk A C L0 =>
    simp [RatSystemData.toReal, ratUnstackData, unstackData, firstRows,
      map_submatrix]

/-- 行堆叠后的输入总位长恰为原输入位长加 `bits(C)`。 -/
theorem inputBits_ratStackData {n p r0 : ℕ} (D : RatSystemData n p r0) :
    (ratStackData D).inputBits = D.inputBits + bitsMatrix D.C := by
  unfold RatSystemData.inputBits ratStackData inputBits
  rw [bitsMatrix_rowStack]
  ring

/-- 01.03.02 中前向实例映射的位长估计：输出位长不超过输入位长的两倍。 -/
theorem inputBits_ratStackData_le_two {n p r0 : ℕ} (D : RatSystemData n p r0) :
    (ratStackData D).inputBits ≤ 2 * D.inputBits := by
  rw [inputBits_ratStackData]
  have hC : bitsMatrix D.C ≤ D.inputBits := by
    unfold RatSystemData.inputBits inputBits
    omega
  omega

/-- 反向删去 `C` 块不增加输入总位长。 -/
theorem inputBits_ratUnstackData_le {n p r0 : ℕ} (D : RatSystemData n p (r0 + p)) :
    (ratUnstackData D).inputBits ≤ D.inputBits := by
  change bitsMatrix D.A + bitsMatrix D.C +
      bitsMatrix (D.L0.submatrix (Fin.castLE (Nat.le_add_right r0 p)) id) ≤
    bitsMatrix D.A + bitsMatrix D.C + bitsMatrix D.L0
  have hL0 := bitsMatrix_submatrix_le D.L0
    (Fin.castLE (Nat.le_add_right r0 p)) id
    (Fin.castLE_injective _) (by intro x y h; exact h)
  omega

/-- 行堆叠不改变最大分量位长尺度。 -/
theorem inputMaxBits_ratStackData {n p r0 : ℕ} (D : RatSystemData n p r0) :
    (ratStackData D).inputMaxBits = D.inputMaxBits := by
  unfold RatSystemData.inputMaxBits ratStackData inputMaxBits
  rw [BitsMatrix_rowStack]
  simp only [max_assoc, max_comm, max_left_comm]
  simp

/-- 反向删行不增加最大分量位长尺度。 -/
theorem inputMaxBits_ratUnstackData_le {n p r0 : ℕ} (D : RatSystemData n p (r0 + p)) :
    (ratUnstackData D).inputMaxBits ≤ D.inputMaxBits := by
  unfold RatSystemData.inputMaxBits ratUnstackData inputMaxBits
  dsimp only
  have hL0 := BitsMatrix_submatrix_le D.L0
    (Fin.castLE (Nat.le_add_right r0 p)) id
  -- 记三个最大分量位长为原子，直接由 `max` 的单调性完成。
  have hA : BitsMatrix D.A ≤ max (BitsMatrix D.A)
      (max (BitsMatrix D.C) (BitsMatrix D.L0)) := le_max_left _ _
  have hC : BitsMatrix D.C ≤ max (BitsMatrix D.A)
      (max (BitsMatrix D.C) (BitsMatrix D.L0)) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hL : BitsMatrix (D.L0.submatrix (Fin.castLE (Nat.le_add_right r0 p)) id) ≤
      max (BitsMatrix D.A) (max (BitsMatrix D.C) (BitsMatrix D.L0)) :=
    le_trans hL0 (le_trans (le_max_right _ _) (le_max_right _ _))
  exact max_le hA (max_le hC hL)

/-- 前向行堆叠实例映射是多项式规模映射（输入为原两矩阵输入尺度之和）。 -/
theorem polySizeMap_ratStackData {n p r0 : ℕ} :
    PolySizeMap
      (fun D : RatSystemData n p r0 => D.inputBits)
      (fun D : RatSystemData n p (r0 + p) => D.inputBits)
      (ratStackData (n := n) (p := p) (r0 := r0)) := by
  refine ⟨2, 1, by decide, ?_⟩
  intro D
  have h := inputBits_ratStackData_le_two D
  simp only [pow_one]
  omega

/-- 反向删行实例映射是多项式规模映射。 -/
theorem polySizeMap_ratUnstackData {n p r0 : ℕ} :
    PolySizeMap
      (fun D : RatSystemData n p (r0 + p) => D.inputBits)
      (fun D : RatSystemData n p r0 => D.inputBits)
      (ratUnstackData (n := n) (p := p) (r0 := r0)) := by
  refine ⟨1, 1, by decide, ?_⟩
  intro D
  have h := inputBits_ratUnstackData_le D
  simp only [pow_one, one_mul]
  omega

end Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.ModelRelationsAndReductions
