import Mathlib
import Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.R03_01_04_CauchyBinet.Auxiliary

/-!
`Q1/Section02_FeasibilityCertificates/Subsection02_SpectralForms/R02_02_03_GramKernel/Degree.lean`

02.02.03 的辅助层（二）：矩阵束 `λH − H_A` 与极大子式的次数界。
-/

open Matrix Polynomial

namespace Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.CauchyBinet.GramKernel

variable {K : Type*} [Field K]

/-- 矩阵束 `λ H - H_A` 作为多项式矩阵。 -/
noncomputable def pencil {q k : ℕ} (H HA : Matrix (Fin q) (Fin k) K) :
    Matrix (Fin q) (Fin k) K[X] :=
  fun i j => Polynomial.C (H i j) * Polynomial.X - Polynomial.C (HA i j)

/-- 在 `z` 处求值给出 `z • H - H_A`。 -/
theorem pencil_map_eval {q k : ℕ} (H HA : Matrix (Fin q) (Fin k) K) (z : K) :
    (pencil H HA).map (Polynomial.eval z) = z • H - HA := by
  ext i j
  simp only [pencil, Matrix.map_apply, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- 行列式的次数界：元素次数 ≤ `d` 时，`det` 的次数 ≤ `n·d`。 -/
theorem natDegree_det_le {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n K[X])
    {d : ℕ} (h : ∀ i j, (M i j).natDegree ≤ d) :
    M.det.natDegree ≤ Fintype.card n * d := by
  classical
  rw [Matrix.det_apply']
  refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ
    (fun σ : Equiv.Perm n => ((Equiv.Perm.sign σ : ℤ) : K[X]) * ∏ i, M (σ i) i)
    (fun σ _ => ?_)
  have hε : (((Equiv.Perm.sign σ : ℤ) : K[X])).natDegree ≤ 0 := by
    simp
  have hprod : (∏ i : n, M (σ i) i).natDegree ≤ Fintype.card n * d := by
    refine le_trans (Polynomial.natDegree_prod_le (s := Finset.univ) (f := fun i => M (σ i) i)) ?_
    have hsum : (∑ i : n, (M (σ i) i).natDegree) ≤ ∑ _i : n, d :=
      Finset.sum_le_sum (fun i _ => h (σ i) i)
    simpa [Finset.sum_const, Finset.card_univ, smul_eq_mul] using hsum
  calc (((Equiv.Perm.sign σ : ℤ) : K[X]) * ∏ i, M (σ i) i).natDegree
      ≤ (((Equiv.Perm.sign σ : ℤ) : K[X])).natDegree
          + (∏ i : n, M (σ i) i).natDegree := Polynomial.natDegree_mul_le
    _ ≤ 0 + Fintype.card n * d := Nat.add_le_add hε hprod
    _ = Fintype.card n * d := Nat.zero_add _

/-- 矩阵束元素的次数 ≤ 1。 -/
theorem pencil_natDegree_le {q k : ℕ} (H HA : Matrix (Fin q) (Fin k) K) (i : Fin q)
    (j : Fin k) :
    ((pencil H HA) i j).natDegree ≤ 1 := by
  have hsub : (pencil H HA) i j
      = Polynomial.C (H i j) * Polynomial.X - Polynomial.C (HA i j) := rfl
  rw [hsub]
  refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
  rw [max_le_iff]
  constructor
  · refine le_trans (Polynomial.natDegree_mul_le) ?_
    simp
  · simp

/-- 矩阵束的极大子式次数 ≤ `ω`。 -/
theorem natDegree_maximalMinor_le {q k : ℕ} (H HA : Matrix (Fin q) (Fin k) K) {ω : ℕ}
    (ρ : Fin ω → Fin q) (κ : Fin ω → Fin k) :
    (maximalMinor (pencil H HA) ρ κ).natDegree ≤ ω := by
  rw [maximalMinor]
  have h : ∀ i j, ((pencil H HA).submatrix ρ κ i j).natDegree ≤ 1 :=
    fun i j => pencil_natDegree_le H HA (ρ i) (κ j)
  have := natDegree_det_le ((pencil H HA).submatrix ρ κ) h
  simpa using this

end Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.CauchyBinet.GramKernel
