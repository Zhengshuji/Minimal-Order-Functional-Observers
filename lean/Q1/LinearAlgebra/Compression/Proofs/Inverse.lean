import Q1.LinearAlgebra.Compression.Statements
import Q1.LinearAlgebra.Compression.Internal.Lifting

/-! 02.01.01 §3.9 内逆给出的恢复公式。 -/

namespace Q1.LinearAlgebra.Compression

open Matrix
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion

/-- 02.01.01.9：任一内逆都给出同一个提升公式。 -/
theorem generalizedInverse_lift {K : Type*} [Field K] {n m r : Type*}
    [Fintype n] [Fintype m] [Fintype r]
    (B : Matrix n m K) (G : Matrix m n K) (Y : Matrix r m K)
    (hG : B * G * B = B) (hY : rowSpace Y ≤ rowSpace B) :
    (Y * G) * B = Y := by
  obtain ⟨X, hX⟩ := exists_mul_eq_of_rowSpace_le B Y hY
  rw [← hX]
  calc
    ((X * B) * G) * B = (X * B) * (G * B) := by rw [Matrix.mul_assoc]
    _ = X * (B * (G * B)) := by rw [Matrix.mul_assoc]
    _ = X * ((B * G) * B) := by rw [← Matrix.mul_assoc B G B]
    _ = X * B := by rw [hG]

example : generalizedInverse_lift_statement := @generalizedInverse_lift

end Q1.LinearAlgebra.Compression
