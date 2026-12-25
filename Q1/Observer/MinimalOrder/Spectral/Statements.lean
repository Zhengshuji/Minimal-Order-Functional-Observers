import Q1.Observer.MinimalOrder.Spectral.Definitions

/-!
# 02.04.02 谱下界：独立陈述
-/

namespace Q1.Observer.MinimalOrder.Spectral

open Module Matrix
open Q1.LinearAlgebra.RowPair
open Q1.LinearAlgebra.Complexification
open Q1.LinearAlgebra.RealPairComplex

/-- 02.04.02 §3.2：复空间上的谱下界。 -/
abbrev spectral_extension_lower_bound_statement : Prop :=
  ∀ {F : Type*} [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F],
    letI : Module ℂ (F × F) := Prod.instModule;
    ∀ {W0 W : Submodule ℂ (F × F)}
    (hne : W0 ≠ ⊥) (hsub : W0 ≤ W)
    (hle : pi2 (K := ℂ) W ≤ pi1 (K := ℂ) W)
    (hspec : ∀ z : ℂ, Module.finrank ℂ ↥(piLam (K := ℂ) z W) =
      Module.finrank ℂ ↥(pi1 (K := ℂ) W)),
    Module.finrank ℂ ↥(pi1 (K := ℂ) W0 ⊔ pi2 (K := ℂ) W0) + 1 -
        Module.finrank ℂ ↥W0 ≤
      Module.finrank ℂ ↥W - Module.finrank ℂ ↥W0

/-- 02.04.02 §3.2：实空间上的谱下界上下界形式。 -/
abbrev spectral_extension_bounds_statement : Prop :=
  ∀ {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E],
    letI : Module ℂ
      (Q1.LinearAlgebra.Complexification E × Q1.LinearAlgebra.Complexification E) :=
      Prod.instModule;
    ∀ {W0 W : Submodule ℝ (E × E)}
    (hne : W0 ≠ ⊥) (hsub : W0 ≤ W)
    (hle : pi2 (K := ℝ) W ≤ pi1 (K := ℝ) W)
    (hspec : ∀ z : ℂ, Module.finrank ℂ ↥(piLam z (pairComplex W)) =
      Module.finrank ℂ ↥(pi1 (pairComplex W))),
    Module.finrank ℝ ↥(pi1 (K := ℝ) W0 ⊔ pi2 (K := ℝ) W0) ≤
        Module.finrank ℝ ↥(pi1 (K := ℝ) W) ∧
      Module.finrank ℝ ↥(pi1 (K := ℝ) W) <
        Module.finrank ℝ ↥W0 + (Module.finrank ℝ ↥W - Module.finrank ℝ ↥W0)

/-- 02.04.02 §3.5：紧性的投影维数等价形式。 -/
abbrev tight_iff_projection_dim_statement : Prop :=
  ∀ {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E],
    letI : Module ℂ
      (Q1.LinearAlgebra.Complexification E × Q1.LinearAlgebra.Complexification E) :=
      Prod.instModule;
    ∀ {W0 T : Submodule ℝ (E × E)}
    (hne : W0 ≠ ⊥)
    (hpos : 0 < Module.finrank ℝ ↥(pi1 W0 ⊔ pi2 W0) + 1 - Module.finrank ℝ ↥W0),
    IsLeast {t : ℕ | ∃ W, FeasiblePairSpace W0 T W ∧
        t = Module.finrank ℝ ↥W - Module.finrank ℝ ↥W0}
      (Module.finrank ℝ ↥(pi1 W0 ⊔ pi2 W0) + 1 - Module.finrank ℝ ↥W0) ↔
    ∃ W, FeasiblePairSpace W0 T W ∧
      pi1 W = pi1 W0 ⊔ pi2 W0 ∧
      pi2 W = pi1 W0 ⊔ pi2 W0 ∧
      Module.finrank ℝ ↥W = Module.finrank ℝ ↥(pi1 W0 ⊔ pi2 W0) + 1 ∧
      ∀ z : ℂ, Module.finrank ℂ ↥(piLam z (pairComplex W)) =
        Module.finrank ℝ ↥(pi1 W0 ⊔ pi2 W0)

/-- 02.04.02 §3.2：谱下界的最小阶形式。 -/
abbrev qMin_spectral_lower_bound_statement : Prop :=
  ∀ {n p r0 k : ℕ} (D : Q1.Observer.Model.SystemData n p r0)
    (N : Matrix (Fin n) (Fin k) ℝ)
    (hN : N.mulVecLin.range = (Matrix.fromRows (D.C * D.A) D.C).mulVecLin.ker)
    (hW0 : Q1.Observer.Subspace.fixedRowPairSpace (K := ℝ) D.L0 N D.A ≠ ⊥),
    (((r0 + (targetDimension (K := ℝ)
        (Q1.Observer.Subspace.fixedRowPairSpace (K := ℝ) D.L0 N D.A) + 1 -
      fixedDimension (K := ℝ)
        (Q1.Observer.Subspace.fixedRowPairSpace (K := ℝ) D.L0 N D.A))) : ℕ) : WithTop ℕ) ≤
      Q1.Observer.Model.qMin D

/-- 02.04.02 §3.6：实图空间等于图参数化线性映射的像。 -/
abbrev graphSubspace_eq_graphMap_range_statement : Prop :=
  ∀ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : E →ₗ[ℝ] E) (b : E),
    graphSubspace G b = (graphMap G b).range

/-- 02.04.02 §3.7：图空间的复谱条件等价于显式秩条件。 -/
abbrev graph_spectral_iff_rank_statement : Prop :=
  ∀ {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E],
    letI : Module ℂ
      (Q1.LinearAlgebra.Complexification E × Q1.LinearAlgebra.Complexification E) :=
      Prod.instModule;
    ∀ (G : E →ₗ[ℝ] E) (b : E),
    (∀ z : ℂ, Module.finrank ℂ ↥(piLam z (pairComplex (graphMap G b).range)) =
        Module.finrank ℂ ↥(pi1 (pairComplex (graphMap G b).range))) ↔
      ∀ z : ℂ, graphRank G b z = Module.finrank ℝ E

/-- 02.04.02 §3.7：一般的图扩张紧性判据。 -/
abbrev tight_graph_iff_statement : Prop :=
  ∀ {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E],
    letI : Module ℂ
      (Q1.LinearAlgebra.Complexification E × Q1.LinearAlgebra.Complexification E) :=
      Prod.instModule;
    ∀ (W0 T : Submodule ℝ (E × E))
    (hW0 : W0 ≠ ⊥)
    (hpos : 0 < Module.finrank ℝ ↥(pi1 W0 ⊔ pi2 W0) + 1 - Module.finrank ℝ ↥W0),
    IsLeast {t : ℕ | ∃ W, FeasiblePairSpace W0 T W ∧
        t = Module.finrank ℝ ↥W - Module.finrank ℝ ↥W0}
      (Module.finrank ℝ ↥(pi1 W0 ⊔ pi2 W0) + 1 - Module.finrank ℝ ↥W0) ↔
    ∃ (G : ↥(pi1 W0 ⊔ pi2 W0) →ₗ[ℝ] ↥(pi1 W0 ⊔ pi2 W0))
      (b : ↥(pi1 W0 ⊔ pi2 W0)), b ≠ 0 ∧
      FeasiblePairSpace W0 T
        ((graphMap G b).range.map
          (LinearMap.prodMap (pi1 W0 ⊔ pi2 W0).subtype (pi1 W0 ⊔ pi2 W0).subtype))

/-- 02.04.02 §3.7：紧性判据的显式秩形式（`U=⊤` 情形）。 -/
abbrev tight_iff_exists_graph_rank_statement : Prop :=
  ∀ {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E],
    letI : Module ℂ
      (Q1.LinearAlgebra.Complexification E × Q1.LinearAlgebra.Complexification E) :=
      Prod.instModule;
    ∀ {W0 T : Submodule ℝ (E × E)}
    (hU : pi1 W0 ⊔ pi2 W0 = ⊤) (hW0 : W0 ≠ ⊥)
    (hpos : 0 < Module.finrank ℝ E + 1 - Module.finrank ℝ ↥W0),
    IsLeast {t : ℕ | ∃ W, FeasiblePairSpace W0 T W ∧
        t = Module.finrank ℝ ↥W - Module.finrank ℝ ↥W0}
      (Module.finrank ℝ E + 1 - Module.finrank ℝ ↥W0) ↔
    ∃ (G : E →ₗ[ℝ] E) (b : E), b ≠ 0 ∧
      W0 ≤ (graphMap G b).range ∧ (graphMap G b).range ≤ T ∧
      ∀ z : ℂ, graphRank G b z = Module.finrank ℝ E

end Q1.Observer.MinimalOrder.Spectral
