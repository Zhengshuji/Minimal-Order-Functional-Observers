import Mathlib

open Matrix Polynomial

namespace Q1.Tools.NormalRank

/-- Normal rank over the rational function field `ℂ(X)`. -/
noncomputable def normalRank {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℂ[X]) : ℕ :=
  (H.map (algebraMap ℂ[X] (FractionRing ℂ[X]))).rank

/-- Complexification of a real degree-≤-1 matrix pencil `H0 + X • H1`. -/
noncomputable def realPencilToComplex {m n : ℕ}
    (H0 H1 : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℂ[X] :=
  (H0.map Polynomial.C + (Polynomial.X : ℝ[X]) • H1.map Polynomial.C).map
    (Polynomial.map (algebraMap ℝ ℂ))

end Q1.Tools.NormalRank
