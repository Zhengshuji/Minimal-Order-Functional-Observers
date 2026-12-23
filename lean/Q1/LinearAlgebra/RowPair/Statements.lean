import Q1.LinearAlgebra.RowPair.Definitions
import Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion.Definitions

/-!
# 02.01.02 子空间表示与投影条件：独立陈述

复域上的行对空间 `W = row [H, H_A]` 与投影 `π₁, π₂, π_λ, π_∞`。
量词逐条写在命题中；`L, L_A` 在第一、二、三个陈述中保持独立，正文取
`L_A = L A`。
-/

namespace Q1.LinearAlgebra.RowPair

open Matrix
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion

/-- 02.01.02 §3.5：`(5a)` 的投影形式。 -/
abbrev condA_via_W_statement : Prop :=
  ∀ {p q n k : Type*} [Fintype p] [Fintype q] [Fintype n] [Fintype k]
    (C CA : Matrix p n ℂ) (L LA : Matrix q n ℂ) (N : Matrix n k ℂ)
    (_hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker),
    rawAlgebraic C CA L LA ↔
      pi2 (pairRowSpace (L * N) (LA * N)) ≤ pi1 (pairRowSpace (L * N) (LA * N))

/-- 02.01.02 §3.6：`(5b)` 的投影形式。 -/
abbrev condB_via_W_statement : Prop :=
  ∀ {p q n k : Type*} [Fintype p] [Fintype q] [Fintype n] [Fintype k]
    (C CA : Matrix p n ℂ) (L LA : Matrix q n ℂ) (N : Matrix n k ℂ)
    (_hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker),
    rawSpectral C CA L LA ↔
      ∀ lam : ℂ, Module.finrank ℂ ↥(piLam lam (pairRowSpace (L * N) (LA * N)))
        = Module.finrank ℂ ↥(pi1 (pairRowSpace (L * N) (LA * N)))

/-- 02.01.02 §3.7：关键等式 `(5a) ∧ (5b)` 当且仅当各投影都等于 `U`。 -/
abbrev pi1_eq_pi2_eq_piLam_iff_statement : Prop :=
  ∀ {p q n k : Type*} [Fintype p] [Fintype q] [Fintype n] [Fintype k]
    (C CA : Matrix p n ℂ) (L LA : Matrix q n ℂ) (N : Matrix n k ℂ)
    (_hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker),
    (rawAlgebraic C CA L LA ∧ rawSpectral C CA L LA) ↔
      (pi1 (pairRowSpace (L * N) (LA * N)) = pi2 (pairRowSpace (L * N) (LA * N)) ∧
        ∀ lam : ℂ, piLam lam (pairRowSpace (L * N) (LA * N))
          = pi1 (pairRowSpace (L * N) (LA * N)))

/-- 02.01.02 §3.8：含 `π_∞` 的等价形式。 -/
abbrev projections_eq_U_iff_statement : Prop :=
  ∀ {p q n k : Type*} [Fintype p] [Fintype q] [Fintype n] [Fintype k]
    (C CA : Matrix p n ℂ) (L : Matrix q n ℂ) (N : Matrix n k ℂ)
    (A : Matrix n n ℂ)
    (_hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker),
    (rawAlgebraic C CA L (L * A) ∧ rawSpectral C CA L (L * A)) ↔
      ((∀ lam : ℂ, piLam lam (compressedPairSpace L N A) = projectionU L N A) ∧
        piInf (compressedPairSpace L N A) = projectionU L N A)

end Q1.LinearAlgebra.RowPair
