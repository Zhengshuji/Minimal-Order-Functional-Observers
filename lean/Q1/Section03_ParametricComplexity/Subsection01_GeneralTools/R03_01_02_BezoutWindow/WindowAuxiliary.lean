import Mathlib
import Q1.Tools.RowSpace

/-!
`Q1/Section02_FeasibilityCertificates/Subsection02_SpectralForms/R02_02_02_WindowMatrix/Auxiliary.lean`

01.01.04 的辅助层：窗口矩阵 `Z`（行 `(i,j)`，列 `t`，元素 `c_{i,t−j}`），
行 `(i,j)` 是 `λ^j f_i` 的系数窗口，以及 `row Z` = 这些窗口的张成。
首次出现 `DEC → Foundations` 的跨分支 import（行空间 API）。
-/

open Polynomial Matrix
open scoped BigOperators
open Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion

set_option linter.unusedSectionVars false

namespace Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.BezoutWindow.WindowMatrix

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]

/-- Mathlib 的系数窗口：`toFn N p` 的第 `i` 项是 `p` 的 `λ^i` 系数。 -/
@[simp] theorem toFn_apply (N : ℕ) (p : K[X]) (i : Fin N) :
    Polynomial.toFn N p i = p.coeff (i : ℕ) := rfl

/-- 窗口矩阵 `Z`：行 `(i, j)`（`j < ω`），列 `t < 2ω`，元素 `c_{i, t−j}`；
`t < j` 时取 `0`。 -/
noncomputable def windowMatrix (f : ι → K[X]) (ω : ℕ) :
    Matrix (ι × Fin ω) (Fin (2 * ω)) K :=
  fun p t => if (p.2 : ℕ) ≤ (t : ℕ) then (f p.1).coeff ((t : ℕ) - (p.2 : ℕ)) else 0

omit [Fintype ι] in
/-- 第 `(i,j)` 行是 `λ^j f_i` 的系数窗口。 -/
theorem windowMatrix_apply (f : ι → K[X]) (ω : ℕ) (p : ι × Fin ω) (t : Fin (2 * ω)) :
    windowMatrix f ω p t
      = Polynomial.toFn (2 * ω) ((X : K[X]) ^ (p.2 : ℕ) * f p.1) t := by
  rw [windowMatrix]
  have h : Polynomial.toFn (2 * ω) ((X : K[X]) ^ (p.2 : ℕ) * f p.1) t
      = ((X : K[X]) ^ (p.2 : ℕ) * f p.1).coeff (t : ℕ) := rfl
  rw [h, Polynomial.coeff_X_pow_mul']

omit [Fintype ι] in
/-- 第 `(i,j)` 行，写成向量。 -/
theorem windowMatrix_row (f : ι → K[X]) (ω : ℕ) (p : ι × Fin ω) :
    windowMatrix f ω p
      = Polynomial.toFn (2 * ω) ((X : K[X]) ^ (p.2 : ℕ) * f p.1) :=
  funext (windowMatrix_apply f ω p)

omit [Fintype ι] in
/-- 次数记账：`deg p ≤ ω`、`ω ≥ 1`、`j < ω` 时 `deg (λ^j p) ≤ 2ω − 1`。 -/
theorem natDegree_X_pow_mul_le {ω : ℕ} (hω : 1 ≤ ω) {p : K[X]} (hp : p.natDegree ≤ ω)
    (j : Fin ω) :
    ((X : K[X]) ^ (j : ℕ) * p).natDegree ≤ 2 * ω - 1 := by
  calc ((X : K[X]) ^ (j : ℕ) * p).natDegree
      ≤ ((X : K[X]) ^ (j : ℕ)).natDegree + p.natDegree := Polynomial.natDegree_mul_le
    _ = (j : ℕ) + p.natDegree := by rw [Polynomial.natDegree_X_pow]
    _ ≤ (ω - 1) + ω := by
        have hj : (j : ℕ) ≤ ω - 1 := by omega
        omega
    _ = 2 * ω - 1 := by omega

/-- 窗口矩阵的行空间是各平移 `λ^j f_i` 的系数窗口的张成。 -/
theorem rowSpace_windowMatrix_eq_span_shift (f : ι → K[X]) (ω : ℕ) :
    rowSpace (windowMatrix f ω)
      = Submodule.span K (Set.range (fun p : ι × Fin ω =>
          Polynomial.toFn (2 * ω) ((X : K[X]) ^ (p.2 : ℕ) * f p.1))) := by
  rw [rowSpace]
  have h : (fun p : ι × Fin ω => windowMatrix f ω p)
      = fun p : ι × Fin ω =>
          Polynomial.toFn (2 * ω) ((X : K[X]) ^ (p.2 : ℕ) * f p.1) :=
    funext (windowMatrix_row f ω)
  rw [h]

end Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.BezoutWindow.WindowMatrix
