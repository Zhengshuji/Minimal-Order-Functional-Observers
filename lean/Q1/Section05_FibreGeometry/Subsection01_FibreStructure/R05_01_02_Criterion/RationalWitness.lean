import Mathlib

/-!
`Q1/Section05_FibreGeometry/Subsection01_FibreStructure/R05_01_02_Criterion/RationalWitness.lean`

结论 48 的有理见证部分：无限域上非零多元多项式存在取值非零的点。
位长部分仍未形式化。
-/

namespace Q1.Section05_FibreGeometry.Subsection01_FibreStructure.Criterion

open MvPolynomial

/-- 无限整环上，非零多元多项式存在一个取值非零的点。 -/
theorem exists_eval_ne_zero {σ R : Type*} [CommRing R] [IsDomain R] [Infinite R]
    (p : MvPolynomial σ R) (hp : p ≠ 0) :
    ∃ x : σ → R, MvPolynomial.eval x p ≠ 0 := by
  by_contra h
  apply hp
  apply MvPolynomial.funext
  intro x
  by_contra hx
  exact h ⟨x, hx⟩

/-- 有理系数情形：非零多项式存在有理取值非零点。 -/
theorem exists_rational_eval_ne_zero {σ : Type*}
    (p : MvPolynomial σ ℚ) (hp : p ≠ 0) :
    ∃ x : σ → ℚ, MvPolynomial.eval x p ≠ 0 :=
  exists_eval_ne_zero p hp

end Q1.Section05_FibreGeometry.Subsection01_FibreStructure.Criterion
