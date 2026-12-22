import Q1.Section04_KroneckerDynamicProgramming.Subsection01_KroneckerDecomposition.R04_01_02_RationalExtraction.Statements
import Q1.Section04_KroneckerDynamicProgramming.Subsection01_KroneckerDecomposition.R04_01_01_KroneckerDecomposition.ChainIncrement

namespace Q1.Section04_KroneckerDynamicProgramming.Subsection01_KroneckerDecomposition.RationalExtraction

open Q1.Section04_KroneckerDynamicProgramming.Subsection01_KroneckerDecomposition.KroneckerDecomposition.PinnedChains

theorem dimensionIdentity (d : ℕ) (xs : List ℕ) : DimensionIdentity d xs := by
  unfold DimensionIdentity
  induction xs with
  | nil => simp [kernelDim, oldDim]
  | cons a xs ih =>
    by_cases h : a = d
    · subst a
      simp [kernelDim, oldDim, ih] <;> omega
    · have h' : d ≠ a := Ne.symm h
      by_cases lt : a < d <;>
        simp [kernelDim, oldDim, ih, h, h', lt] <;> omega

theorem truncatedMultiplicity (d : ℕ) (xs : List ℕ) :
    kernelDim d xs - oldDim d xs = xs.count d := by
  have h := dimensionIdentity d xs
  unfold DimensionIdentity at h
  omega

theorem chainMultiplicity (ν : List ℕ) (a : ℕ) :
    fromIncrements (chainIncrement ν) a =
      if a = 0 then 0 else blockCount ν a := by
  rw [fromIncrements, blockCount_eq_increment_diff]

end Q1.Section04_KroneckerDynamicProgramming.Subsection01_KroneckerDecomposition.RationalExtraction
