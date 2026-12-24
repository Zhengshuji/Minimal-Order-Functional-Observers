import Q1.Observer.Optimization.Definitions

namespace Q1.Observer.Search
open Matrix

/-- 给自由行块补一行零行。 -/
def zeroPadRows {r n : ℕ} (R : Matrix (Fin r) (Fin n) ℝ) :
    Matrix (Fin (r + 1)) (Fin n) ℝ :=
  Matrix.of (fun i j => if h : (i : ℕ) < r then R ⟨i, h⟩ j else 0)

end Q1.Observer.Search
