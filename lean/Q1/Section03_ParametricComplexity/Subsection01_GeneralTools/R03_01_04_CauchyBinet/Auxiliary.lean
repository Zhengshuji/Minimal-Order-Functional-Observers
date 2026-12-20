import Mathlib
import Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.R03_01_04_CauchyBinet.CauchyBinet

/-!
`Q1/Section02_FeasibilityCertificates/Subsection02_SpectralForms/R02_02_03_GramKernel/Auxiliary.lean`

02.02.03 的辅助层：多项式矩阵的极大子式、求值、列选择与行/列嵌入。
-/

open Matrix Polynomial
open scoped BigOperators

namespace Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.CauchyBinet.GramKernel

variable {K : Type*} [Field K]

/-- 多项式矩阵的 `ω × ω` 子式（行嵌入 `r`、列嵌入 `c`）。 -/
noncomputable def maximalMinor {m n : Type*} (P : Matrix m n K[X]) {ω : ℕ}
    (r : Fin ω → m) (c : Fin ω → n) : K[X] :=
  (P.submatrix r c).det

/-- 子式求值 = 求值后取子式。 -/
theorem eval_maximalMinor {m n : Type*} (P : Matrix m n K[X]) {ω : ℕ}
    (r : Fin ω → m) (c : Fin ω → n) (z : K) :
    (maximalMinor P r c).eval z = ((P.map (Polynomial.eval z)).submatrix r c).det := by
  have hM1 : (P.submatrix r c).map (Polynomial.eval z)
      = (Polynomial.evalRingHom z).mapMatrix (P.submatrix r c) := by
    ext i j
    rfl
  have hM2 : (P.map (Polynomial.eval z)).submatrix r c
      = (P.submatrix r c).map (Polynomial.eval z) := by
    ext i j
    rfl
  have hdet : Matrix.det ((Polynomial.evalRingHom z).mapMatrix (P.submatrix r c))
      = ((P.submatrix r c).det).eval z := by
    rw [← RingHom.map_det]
    rfl
  rw [maximalMinor, hM2, hM1, hdet]

/-- 行子集的递增嵌入。 -/
noncomputable def rowEmb {q ω : ℕ} (I : Set.powersetCard (Fin q) ω) : Fin ω → Fin q :=
  (I : Finset (Fin q)).orderEmbOfFin (Set.powersetCard.card_eq I)

/-- 列子集的递增嵌入。 -/
noncomputable def colEmb {ℓ ω : ℕ} (J : Set.powersetCard (Fin ℓ) ω) : Fin ω → Fin ℓ :=
  (J : Finset (Fin ℓ)).orderEmbOfFin (Set.powersetCard.card_eq J)

/-- 由列集 `J` 选出的列，按递增顺序。 -/
noncomputable def selectedCols {q ℓ ω : ℕ} (P : Matrix (Fin q) (Fin ℓ) K[X])
    (J : Set.powersetCard (Fin ℓ) ω) : Matrix (Fin q) (Fin ω) K[X] :=
  P.submatrix id (colEmb J)

@[simp]
theorem selectedCols_apply {q ℓ ω : ℕ} (P : Matrix (Fin q) (Fin ℓ) K[X])
    (J : Set.powersetCard (Fin ℓ) ω) :
    selectedCols P J = P.submatrix id (colEmb J) := rfl

end Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.CauchyBinet.GramKernel
