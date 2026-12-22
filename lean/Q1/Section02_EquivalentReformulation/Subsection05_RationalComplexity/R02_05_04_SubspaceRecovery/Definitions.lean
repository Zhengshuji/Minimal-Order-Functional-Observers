import Q1.Complexity.InputEncoding.Main

/-! R02_05_04_SubspaceRecovery 的定义层。 -/

namespace Q1.Section02_EquivalentReformulation.Subsection05_RationalComplexity.SubspaceRecovery

open Q1.Complexity.InputEncoding
/-- 02.05.04.1：给定有理行基矩阵 `B_W` 时子空间的编码位长。 -/
def subspaceBasisBits {t k : ℕ} (B_W : Matrix (Fin t) (Fin (2 * k)) ℚ) : ℕ :=
  bitsMatrix B_W

end Q1.Section02_EquivalentReformulation.Subsection05_RationalComplexity.SubspaceRecovery
