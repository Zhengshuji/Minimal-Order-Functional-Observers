import Architect
import Q1.Observer.MinimalOrder.Spectral.Statements
import Q1.LinearAlgebra.RealPairComplex
import Q1.LinearAlgebra.RowPair.Structure
import Q1.LinearAlgebra.RowPair.Internal.Projections

/-!
# 02.04.02 §3.2 谱下界

复情形直接由通用结构界 `ω+1 ≤ dim W` 与 `π₁W₀+π₂W₀ ≤ π₁W` 得到：
`a+1-s₀ ≤ dim W-s₀`。实情形先用 `real_structure_bound` 把复谱条件搬到
复化 `pairComplex W`，再作同样的维数比较。
-/

namespace Q1.Observer.MinimalOrder.Spectral

open Module Matrix
open Q1.LinearAlgebra.RowPair
open Q1.LinearAlgebra.RealPairComplex

section ComplexSpectral
variable {F : Type*} [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
local instance (priority := 10000) complexProdModule : Module ℂ (F × F) := Prod.instModule

/-- 02.04.02 §3.2：复空间上的谱下界。 -/
@[blueprint "spectral.lowerBound"
  (title := /-- 02.04.02 §3.2 谱下界（复形式） -/)
  (statement := /-- 设 $W_0\ne0$、$W_0\subseteq W$、$\pi_2W\subseteq\pi_1W$，且 $W$ 对所有复谱频率满足投影维数条件，则 $\dim(\pi_1W_0+\pi_2W_0)+1-\dim W_0\le\dim W-\dim W_0$。 -/)
  (proof := /-- 由结构下界 $\omega+1\le\dim W$ 与 $\pi_1W_0+\pi_2W_0\le\pi_1W$，比较 $\dim W_0\le\dim W$ 后的自然数减法。 -/)
  (hasProof := true) (latexEnv := "proposition")]
theorem spectral_extension_lower_bound {W0 W : Submodule ℂ (F × F)}
    (hne : W0 ≠ ⊥) (hsub : W0 ≤ W)
    (hle : pi2 (K := ℂ) W ≤ pi1 (K := ℂ) W)
    (hspec : ∀ z : ℂ, Module.finrank ℂ ↥(piLam (K := ℂ) z W) =
      Module.finrank ℂ ↥(pi1 (K := ℂ) W)) :
    Module.finrank ℂ ↥(pi1 (K := ℂ) W0 ⊔ pi2 (K := ℂ) W0) + 1 -
        Module.finrank ℂ ↥W0 ≤
      Module.finrank ℂ ↥W - Module.finrank ℂ ↥W0 := by
  have hdim0 : Module.finrank ℂ ↥W0 ≤ Module.finrank ℂ ↥W :=
    Submodule.finrank_mono hsub
  have hne0 : Module.finrank ℂ ↥W0 ≠ 0 := fun h =>
    hne (Submodule.finrank_eq_zero.mp h)
  have hposW : 0 < Module.finrank ℂ ↥W :=
    lt_of_lt_of_le (Nat.pos_of_ne_zero hne0) hdim0
  have hdim2 : Module.finrank ℂ ↥(pi2 (K := ℂ) W) ≤
      Module.finrank ℂ ↥(pi1 (K := ℂ) W) := Submodule.finrank_mono hle
  have hsum := Q1.LinearAlgebra.RowPair.Structure.finrank_le_pi1_add_pi2 W
  have hω : 0 < Module.finrank ℂ ↥(pi1 (K := ℂ) W) := by omega
  have hlow := Q1.LinearAlgebra.RowPair.Structure.finrank_add_one_le_of_spectral
    hle hω hspec
  have ha_le : Module.finrank ℂ ↥(pi1 (K := ℂ) W0 ⊔ pi2 (K := ℂ) W0) ≤
      Module.finrank ℂ ↥(pi1 (K := ℂ) W) := by
    apply Submodule.finrank_mono
    refine sup_le ?_ ?_
    · exact Submodule.map_mono hsub
    · exact (Submodule.map_mono hsub).trans hle
  have hmain : Module.finrank ℂ ↥(pi1 (K := ℂ) W0 ⊔ pi2 (K := ℂ) W0) + 1 ≤
      Module.finrank ℂ ↥W := by omega
  have := Nat.sub_le_sub_right hmain (Module.finrank ℂ ↥W0)
  simpa [Nat.sub_add_eq] using this

example : spectral_extension_lower_bound_statement := @spectral_extension_lower_bound

end ComplexSpectral

/-- 02.04.02 §3.2：实空间上的谱下界上下界形式。 -/
@[blueprint "spectral.extensionBounds"
  (title := /-- 02.04.02 §3.2 谱下界（实空间） -/)
  (statement := /-- 设 $W_0\ne0$、$W_0\subseteq W$、$\pi_2W\subseteq\pi_1W$，且 $W$ 的复化对所有复频率满足谱条件，则 $a\le\omega<\dim W$（等价于 $\omega\le s_0+t-1$）。 -/)
  (proof := /-- 把实投影与复谱条件经 pairComplex 搬到复空间，用 real_structure_bound 得到 $\omega+1\le\dim W$；又 $\pi_1W_0+\pi_2W_0\le\pi_1W$。 -/)
  (hasProof := true) (latexEnv := "proposition")]
theorem spectral_extension_bounds {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {W0 W : Submodule ℝ (E × E)}
    (hne : W0 ≠ ⊥) (hsub : W0 ≤ W)
    (hle : pi2 (K := ℝ) W ≤ pi1 (K := ℝ) W)
    (hspec : ∀ z : ℂ, Module.finrank ℂ ↥(piLam z (pairComplex W)) =
      Module.finrank ℂ ↥(pi1 (pairComplex W))) :
    Module.finrank ℝ ↥(pi1 (K := ℝ) W0 ⊔ pi2 (K := ℝ) W0) ≤
        Module.finrank ℝ ↥(pi1 (K := ℝ) W) ∧
      Module.finrank ℝ ↥(pi1 (K := ℝ) W) <
        Module.finrank ℝ ↥W0 + (Module.finrank ℝ ↥W - Module.finrank ℝ ↥W0) := by
  have hdim0 : Module.finrank ℝ ↥W0 ≤ Module.finrank ℝ ↥W :=
    Submodule.finrank_mono hsub
  have hne0 : Module.finrank ℝ ↥W0 ≠ 0 := fun h =>
    hne (Submodule.finrank_eq_zero.mp h)
  have hposW : 0 < Module.finrank ℝ ↥W :=
    lt_of_lt_of_le (Nat.pos_of_ne_zero hne0) hdim0
  have hdim2 : Module.finrank ℝ ↥(pi2 (K := ℝ) W) ≤
      Module.finrank ℝ ↥(pi1 (K := ℝ) W) := Submodule.finrank_mono hle
  have hsum := Q1.LinearAlgebra.RowPair.Structure.finrank_le_pi1_add_pi2 W
  have hω : 0 < Module.finrank ℝ ↥(pi1 (K := ℝ) W) := by omega
  have hstruct := real_structure_bound hle hω hspec
  constructor
  · apply Submodule.finrank_mono
    refine sup_le ?_ ?_
    · exact Submodule.map_mono hsub
    · exact (Submodule.map_mono hsub).trans hle
  · omega

example : spectral_extension_bounds_statement := @spectral_extension_bounds

end Q1.Observer.MinimalOrder.Spectral
