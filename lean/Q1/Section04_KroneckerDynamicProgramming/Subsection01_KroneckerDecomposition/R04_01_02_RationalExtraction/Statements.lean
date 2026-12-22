import Q1.Section04_KroneckerDynamicProgramming.Subsection01_KroneckerDecomposition.R04_01_02_RationalExtraction.Definitions

namespace Q1.Section04_KroneckerDynamicProgramming.Subsection01_KroneckerDecomposition.RationalExtraction

def DimensionIdentity (d : ℕ) (xs : List ℕ) : Prop :=
  kernelDim d xs = oldDim d xs + xs.count d

end Q1.Section04_KroneckerDynamicProgramming.Subsection01_KroneckerDecomposition.RationalExtraction
