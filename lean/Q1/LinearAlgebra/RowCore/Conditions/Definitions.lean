import Mathlib
namespace Q1.LinearAlgebra.RowCore

open Matrix

variable {K : Type*} [Field K]

/-- [Definition] (5a) 原始形式：`rank [LA; L; CA; C] = rank [L; CA; C]`。 -/
def rawAlgebraic {p q n : Type*} [Fintype p] [Fintype q] [Fintype n]
    (C CA : Matrix p n K) (L LA : Matrix q n K) : Prop :=
  (Matrix.fromRows LA (Matrix.fromRows L (Matrix.fromRows CA C))).rank =
    (Matrix.fromRows L (Matrix.fromRows CA C)).rank

/-- [Definition] (5b) 原始形式：对每个 `λ`，`rank [λL − LA; CA; C] = rank [L; CA; C]`。 -/
def rawSpectral {p q n : Type*} [Fintype p] [Fintype q] [Fintype n]
    (C CA : Matrix p n K) (L LA : Matrix q n K) : Prop :=
  ∀ lam : K,
    (Matrix.fromRows (lam • L - LA) (Matrix.fromRows CA C)).rank =
      (Matrix.fromRows L (Matrix.fromRows CA C)).rank

end Q1.LinearAlgebra.RowCore
