import Mathlib

/-! 06.01.02 的证明起点。剩余步骤见同目录 TODO_LEAN.md。 -/

namespace Q1.Section06_Kronecker.Subsection01_GeometricReduction.GeometricReduction060102

def sectionDimension (degrees : List ℕ) : ℕ := (degrees.map (· + 1)).sum

theorem sectionDimension_cons (e : ℕ) (es : List ℕ) :
    sectionDimension (e :: es) = e + 1 + sectionDimension es := rfl

end Q1.Section06_Kronecker.Subsection01_GeometricReduction.GeometricReduction060102
