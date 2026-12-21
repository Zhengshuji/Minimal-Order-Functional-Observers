import Mathlib

/-!
05.01.01 的切片坐标与方向空间部分。

文件由旧 `Section05_FibreGeometry` 的 `R05_01_01_FreeRowFibre.RowFibre` 迁入，
保留逐行纤维、左逆切片与 `Tker` 的行空间表示证明；新 Result 中其余
`W(U)`、规定行压缩矩阵与行对空间恒等式尚未形式化，见同目录 `TODO_LEAN.md`。
-/

namespace Q1.Section05_FibreGeometryGreedyAlgorithm.Subsection01_CompressedCoordinatesAndSpaceSpectrum.SliceDirectionRowPair

open Module LinearMap

variable {K E F : Type*} [Field K]
  [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]

/-- `S` 是 `N` 的左逆。 -/
def IsLeftInverse {n k : ℕ} (N : Matrix (Fin n) (Fin k) K)
    (S : Matrix (Fin k) (Fin n) K) : Prop :=
  S * N = 1

/-- 左逆切片矩阵 `Z_S = S * (A * N)`。 -/
noncomputable def sliceMatrix {n k : ℕ} (N : Matrix (Fin n) (Fin k) K)
    (A : Matrix (Fin n) (Fin n) K) (S : Matrix (Fin k) (Fin n) K) :
    Matrix (Fin k) (Fin k) K :=
  S * (A * N)

/-- **逐行纤维**：固定 `h = f l₀` 后，所有满足 `f l = h` 的 `g l`
构成 `g l₀ + g(ker f)`。 -/
theorem rowFibre_eq_coset (f g : E →ₗ[K] F) {h : F} {l0 : E} (hl0 : f l0 = h) :
    {y : F | ∃ l : E, f l = h ∧ g l = y}
      = {y : F | ∃ z : E, z ∈ LinearMap.ker f ∧ y = g l0 + g z} := by
  ext y
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨l - l0, ?_, by simp⟩
    rw [LinearMap.mem_ker]
    simp [hl, hl0]
  · rintro ⟨z, hz, rfl⟩
    refine ⟨l0 + z, ?_, by simp⟩
    rw [map_add, hl0, LinearMap.mem_ker.mp hz, add_zero]

/-- **逐行乘积**：固定各行 `h i` 后，所有可达的第二坐标行组是逐行的
`g (l₀ i) + g(ker f)`。 -/
theorem rowFibre_prod_eq_coset {q : ℕ} (f g : E →ₗ[K] F)
    (h : Fin q → F) (l0 : Fin q → E) (hl0 : ∀ i, f (l0 i) = h i) :
    {y : Fin q → F | ∃ l : Fin q → E,
        (∀ i, f (l i) = h i) ∧ ∀ i, g (l i) = y i}
      = {y : Fin q → F | ∃ z : Fin q → E,
          (∀ i, z i ∈ LinearMap.ker f) ∧ ∀ i, y i = g (l0 i) + g (z i)} := by
  ext y
  constructor
  · rintro ⟨l, hl, hy⟩
    refine ⟨fun i => l i - l0 i, ?_, ?_⟩
    · intro i
      rw [LinearMap.mem_ker]
      simp [hl i, hl0 i]
    · intro i
      rw [← hy i]
      simp
  · rintro ⟨z, hz, hy⟩
    refine ⟨fun i => l0 i + z i, ?_, ?_⟩
    · intro i
      rw [map_add, hl0 i, LinearMap.mem_ker.mp (hz i), add_zero]
    · intro i
      rw [hy i]
      simp

/-- **矩阵切片**：固定 `H = L₀ N` 后，所有可达的 `H_A = L (A N)`
构成 `H_A^0 + (ker(rowMul N)).map (rowMul (A N))`。 -/
theorem matrix_rowFibre_eq_coset {n k q : ℕ}
    (N : Matrix (Fin n) (Fin k) K) (A : Matrix (Fin n) (Fin n) K)
    (H : Fin q → Fin k → K) (L0 : Fin q → Fin n → K)
    (hL0 : ∀ i, Matrix.vecMul (L0 i) N = H i) :
    {HA : Fin q → Fin k → K | ∃ L : Fin q → Fin n → K,
        (∀ i, Matrix.vecMul (L i) N = H i) ∧
          ∀ i, Matrix.vecMul (L i) (A * N) = HA i}
      = {HA : Fin q → Fin k → K | ∃ Z : Fin q → Fin n → K,
          (∀ i, Matrix.vecMul (Z i) N = 0) ∧
            ∀ i, HA i = Matrix.vecMul (L0 i) (A * N) + Matrix.vecMul (Z i) (A * N)} := by
  simpa [Matrix.vecMulLinear_apply] using
    (rowFibre_prod_eq_coset (Matrix.vecMulLinear N) (Matrix.vecMulLinear (A * N)) H L0 hL0)

/-- **左逆切片表示**：取 `N` 的左逆 `S`（`S*N=1`），固定 `H` 后纤维的基点可写成
`H ᵥ* (S * (A*N)) = H ᵥ* (S*A*N)`。 -/
theorem matrix_rowFibre_eq_coset_leftInverse {n k q : ℕ}
    (N : Matrix (Fin n) (Fin k) K) (A : Matrix (Fin n) (Fin n) K)
    (S : Matrix (Fin k) (Fin n) K) (hS : S * N = 1)
    (H : Fin q → Fin k → K) :
    {HA : Fin q → Fin k → K | ∃ L : Fin q → Fin n → K,
        (∀ i, Matrix.vecMul (L i) N = H i) ∧
          ∀ i, Matrix.vecMul (L i) (A * N) = HA i}
      = {HA : Fin q → Fin k → K | ∃ Z : Fin q → Fin n → K,
          (∀ i, Matrix.vecMul (Z i) N = 0) ∧
            ∀ i, HA i = Matrix.vecMul (H i) (S * (A * N)) + Matrix.vecMul (Z i) (A * N)} := by
  have hL0 : ∀ i, Matrix.vecMul (Matrix.vecMul (H i) S) N = H i := by
    intro i
    rw [Matrix.vecMul_vecMul, hS]
    simp
  have h := matrix_rowFibre_eq_coset N A H (fun i => Matrix.vecMul (H i) S) hL0
  simpa [Matrix.vecMul_vecMul] using h

/-- `T_ker = {l (A*N) | l N = 0}`，作为 `Fin k → K` 的子空间。 -/
def Tker {n k : ℕ} (N : Matrix (Fin n) (Fin k) K) (A : Matrix (Fin n) (Fin n) K) :
    Submodule K (Fin k → K) :=
  (LinearMap.ker (Matrix.vecMulLinear N)).map (Matrix.vecMulLinear (A * N))

/-- `T_ker` 的方向空间别名。 -/
abbrev directionSpace {n k : ℕ} (N : Matrix (Fin n) (Fin k) K)
    (A : Matrix (Fin n) (Fin n) K) : Submodule K (Fin k → K) :=
  Tker N A

/-- 具体左逆下的 `T_ker` 行空间表示：`T_ker = row((I-N*S)*(A*N))`。 -/
theorem Tker_eq_rowSpace {n k : ℕ} (N : Matrix (Fin n) (Fin k) K)
    (A : Matrix (Fin n) (Fin n) K) (S : Matrix (Fin k) (Fin n) K)
    (hS : S * N = 1) :
    Tker N A = Submodule.span K
      (Set.range (((1 : Matrix (Fin n) (Fin n) K) - N * S) * (A * N)).row) := by
  classical
  let M : Matrix (Fin n) (Fin k) K := ((1 : Matrix (Fin n) (Fin n) K) - N * S) * (A * N)
  ext v
  constructor
  · rintro ⟨l, hl, rfl⟩
    have hl0 : Matrix.vecMul l N = 0 := by
      simpa [Matrix.vecMulLinear_apply] using hl
    have hzero : Matrix.vecMul l (N * S) = 0 := by
      rw [← Matrix.vecMul_vecMul, hl0]
      simp
    have hl' : l = Matrix.vecMul l ((1 : Matrix (Fin n) (Fin n) K) - N * S) := by
      rw [Matrix.vecMul_sub, Matrix.vecMul_one, hzero, sub_zero]
    change Matrix.vecMul l (A * N) ∈ Submodule.span K (Set.range M.row)
    rw [hl', Matrix.vecMul_vecMul]
    rw [Matrix.vecMul_eq_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro hv
    refine Submodule.span_le.mpr ?_ hv
    rintro _ ⟨j, rfl⟩
    refine ⟨Matrix.vecMul (Pi.single j 1) ((1 : Matrix (Fin n) (Fin n) K) - N * S), ?_, ?_⟩
    · change Matrix.vecMul (Matrix.vecMul (Pi.single j 1) ((1 : Matrix (Fin n) (Fin n) K) - N * S)) N = 0
      rw [Matrix.vecMul_vecMul]
      have hzero : ((1 : Matrix (Fin n) (Fin n) K) - N * S) * N = 0 := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hS, Matrix.mul_one, sub_self]
      rw [hzero]
      simp
    · change Matrix.vecMul (Matrix.vecMul (Pi.single j 1) ((1 : Matrix (Fin n) (Fin n) K) - N * S)) (A * N) = M.row j
      rw [Matrix.vecMul_vecMul, Matrix.single_one_vecMul]

end Q1.Section05_FibreGeometryGreedyAlgorithm.Subsection01_CompressedCoordinatesAndSpaceSpectrum.SliceDirectionRowPair
