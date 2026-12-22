import Mathlib

namespace Q1.Section04_KroneckerDynamicProgramming.Subsection01_KroneckerDecomposition.RationalExtraction

/-- Standard-block dimensions of the truncated kernel and its old part. -/
def kernelDim (d : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: as => (d + 1 - a) + kernelDim d as

def oldDim (d : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: as => (if a < d then d + 1 - a else 0) + oldDim d as

/-- The zero index is excluded for a space of pairs. -/
def fromIncrements (δ : ℕ → ℕ) (a : ℕ) : ℕ :=
  if a = 0 then 0 else δ (a + 2) - δ (a + 3)

end Q1.Section04_KroneckerDynamicProgramming.Subsection01_KroneckerDecomposition.RationalExtraction
