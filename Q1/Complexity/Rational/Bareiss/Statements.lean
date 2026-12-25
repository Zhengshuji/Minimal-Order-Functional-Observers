import Q1.Complexity.Rational.Bareiss.Definitions
import Q1.Complexity.InputEncoding.Definitions

/-!
# 02.05.01 §3.4 Bareiss：子式高度的 Lean 陈述
-/

namespace Q1.Complexity.Rational.Bareiss

open Matrix
open Q1.Complexity.InputEncoding

/-- 02.05.01 §3.4：Bareiss 相关子式的统一阶数高度界。 -/
abbrev bitsInt_bMinor_le_size_statement : Prop :=
  ∀ {N : ℕ} (M : Matrix (Fin N) (Fin N) ℤ) {ω : ℕ}
    (r c : Fin ω → Fin N) {b : ℕ}
    (_hM : ∀ i j, |M i j| < (2 : ℤ) ^ b) (_hω : ω ≤ N),
    bitsInt (bMinor M r c) ≤ N * b + N * N.size + 1

end Q1.Complexity.Rational.Bareiss
