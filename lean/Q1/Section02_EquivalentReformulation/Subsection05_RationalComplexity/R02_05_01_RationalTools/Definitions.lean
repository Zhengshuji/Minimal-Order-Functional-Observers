import Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.R01_01_02_InputEncoding.Main
import Q1.Section02_EquivalentReformulation.Tools.RationalBitLenAdd

/-! R02_05_01_RationalTools 的定义层。 -/

namespace Q1.Section02_EquivalentReformulation.Subsection05_RationalComplexity.RationalTools

open Matrix
open Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.InputEncoding
open Q1.Section02_EquivalentReformulation.Tools.RationalBitLen
open scoped BigOperators
noncomputable def rowDen {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ) (i : Fin m) : ℕ :=
  Finset.univ.lcm (fun j : Fin n => (M i j).den)

noncomputable def rowClear {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ) :
    Matrix (Fin m) (Fin n) ℤ :=
  fun i j => (M i j).num * ((rowDen M i / (M i j).den : ℕ) : ℤ)

end Q1.Section02_EquivalentReformulation.Subsection05_RationalComplexity.RationalTools
