import Q1.Section02_EquivalentReformulation.Subsection04_MinimalOrder.R02_04_02_SpectralTightness.Definitions

/-! R02_04_02_SpectralTightness 的独立命题（初步迁移）。 -/

namespace Q1.Section02_EquivalentReformulation.Subsection04_MinimalOrder.SpectralTightness

open Module Matrix
open Q1.Tools.LinearAlgebra.Subsection03_Projections.RowSpaceForm
open Q1.Tools.LinearAlgebra.Subsection03_Projections.StructureBound
open Q1.Tools
open Q1.Tools.Complexification
open Q1.Section02_EquivalentReformulation.Tools.GraphExpansion
open Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.SystemModel
open Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.QuotientFreeRows
/--
02.04.02.2 谱下界。

原声明注释：02.04.02.2：谱下界（复形式）。

形式化约定：`spectral_extension_lower_bound_statement` 与原定理共享完整类型，变量、实例与假设由 `∀` 显式绑定；该声明只表达本条目已形式化的版本。

覆盖范围与接口说明见 [Section 02 迁移记录](../../../../lean/docs/Section02迁移记录.md)。
-/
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

/--
02.04.02.2 谱下界的实空间上下界形式。

纸面：设 $W_0\ne0$、$W_0\subseteq W$、$\pi_2W\subseteq\pi_1W$，且 $W$ 满足复谱条件。
则 $a\le\omega\le s_0+t-1$，其中 $a=\dim(\pi_1W_0+\pi_2W_0)$、$s_0=\dim W_0$、$t=\dim W$。
-/
abbrev spectral_extension_bounds_statement : Prop :=
  ∀ {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E],
    letI : Module ℂ (Complexification E × Complexification E) := Prod.instModule;
    ∀ {W0 W : Submodule ℝ (E × E)}
    (hne : W0 ≠ ⊥) (hsub : W0 ≤ W)
    (hle : pi2 (K := ℝ) W ≤ pi1 (K := ℝ) W)
    (hspec : ∀ z : ℂ, Module.finrank ℂ ↥(piLam z (pairComplex W)) =
      Module.finrank ℂ ↥(pi1 (pairComplex W))),
    Module.finrank ℝ ↥(pi1 (K := ℝ) W0 ⊔ pi2 (K := ℝ) W0) ≤
        Module.finrank ℝ ↥(pi1 (K := ℝ) W) ∧
      Module.finrank ℝ ↥(pi1 (K := ℝ) W) <
        Module.finrank ℝ ↥W0 + (Module.finrank ℝ ↥W - Module.finrank ℝ ↥W0)

/--
02.04.02.2 谱下界的最小阶形式。

纸面：设 $a=\dim(\pi_1W_0\sqcup\pi_2W_0)$、$s_0=\dim W_0$，则
$q_{\min}\ge r_0+\max(0,a-s_0+1)$。Lean 用自然数减法将 $\max(0,a-s_0+1)$ 写成
$a+1-s_0$。
-/
abbrev qMin_spectral_lower_bound_statement : Prop :=
  ∀ {n p r0 k : ℕ} (D : SystemData n p r0)
    (N : Matrix (Fin n) (Fin k) ℝ)
    (hN : N.mulVecLin.range = (Matrix.fromRows (D.C * D.A) D.C).mulVecLin.ker)
    (hW0 : fixedRowPairSpace (K := ℝ) D.L0 N D.A ≠ ⊥),
    (((r0 + (targetDimension (K := ℝ) (fixedRowPairSpace (K := ℝ) D.L0 N D.A) + 1 -
      fixedDimension (K := ℝ) (fixedRowPairSpace (K := ℝ) D.L0 N D.A))) : ℕ) : WithTop ℕ) ≤ qMin D

/--
02.04.02.5 紧性的等价形式。

形式化约定：`tight_iff_projection_dim_statement` 与原定理共享完整类型，变量、实例与假设由 `∀` 显式绑定；该声明只表达本条目已形式化的版本。

覆盖范围与接口说明见 [Section 02 迁移记录](../../../../lean/docs/Section02迁移记录.md)。
-/
abbrev tight_iff_projection_dim_statement : Prop :=
  ∀ {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E],
    letI : Module ℂ (Complexification E × Complexification E) := Prod.instModule;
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

/--
02.04.02.7 紧性判据。

形式化约定：`tight_graph_iff_statement` 与原定理共享完整类型，变量、实例与假设由 `∀` 显式绑定；该声明只表达本条目已形式化的版本。

覆盖范围与接口说明见 [Section 02 迁移记录](../../../../lean/docs/Section02迁移记录.md)。
-/
abbrev tight_graph_iff_statement : Prop :=
  ∀ {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E],
    letI : Module ℂ (Complexification E × Complexification E) := Prod.instModule;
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

/--
02.04.02.6 实图空间与线性映射像的等价性。

纸面：实图空间 $W(G,b)=\{(h,Gh+\alpha b):h\in E,\ \alpha\in\mathbb R\}$ 是线性映射
$(h,\alpha)\mapsto(h,Gh+\alpha b)$ 的像。形式化取实空间上的 `graphMap`，并另用
`graphRank` 表示复化后的显式秩条件。
-/
abbrev graphSubspace_eq_graphMap_range_statement : Prop :=
  ∀ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : E →ₗ[ℝ] E) (b : E),
    graphSubspace G b = (graphMap G b).range

/--
02.04.02.7 图空间的复谱条件与显式秩条件的等价性。

纸面：对实图空间 $W(G,b)$，其复化上的谱条件
$\dim_{\mathbb C}\pi_\lambda(W(G,b)_{\mathbb C})=a$
等价于复矩阵块 $[\lambda I-G\ \ b]$ 的秩等于 $a$（对所有 $\lambda\in\mathbb C$）。
`graphRank` 是该秩条件的无坐标形式。
-/
abbrev graph_spectral_iff_rank_statement : Prop :=
  ∀ {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E],
    letI : Module ℂ (Complexification E × Complexification E) := Prod.instModule;
    ∀ (G : E →ₗ[ℝ] E) (b : E),
    (∀ z : ℂ, Module.finrank ℂ ↥(piLam z (pairComplex (graphMap G b).range)) =
        Module.finrank ℂ ↥(pi1 (pairComplex (graphMap G b).range))) ↔
      ∀ z : ℂ, graphRank G b z = Module.finrank ℝ E

/--
02.04.02.7 紧性判据的显式秩形式（核心情形 $E=\pi_1W_0\sqcup\pi_2W_0$）。

纸面：设 $W_0\ne0$ 且 $a-s_0+1>0$，其中 $a=\dim E$、$s_0=\dim W_0$。则
$t_{\min}=a-s_0+1$ 当且仅当存在 $b\in E$、$b\ne0$ 与线性映射 $G:E\to E$，使
$W_0\subseteq W(G,b)\subseteq\mathcal T_{\mathrm{pair}}$ 且
$\operatorname{rank}[\lambda I-G\ \ b]=a$ 对所有 $\lambda\in\mathbb C$ 成立。
Lean 中的 `hU` 把环境空间识别为 $\pi_1W_0\sqcup\pi_2W_0$；一般环境空间上的
`tight_graph_iff_statement` 仍保留。
-/
abbrev tight_iff_exists_graph_rank_statement : Prop :=
  ∀ {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E],
    letI : Module ℂ (Complexification E × Complexification E) := Prod.instModule;
    ∀ {W0 T : Submodule ℝ (E × E)}
    (hU : pi1 W0 ⊔ pi2 W0 = ⊤) (hW0 : W0 ≠ ⊥)
    (hpos : 0 < Module.finrank ℝ E + 1 - Module.finrank ℝ ↥W0),
    IsLeast {t : ℕ | ∃ W, FeasiblePairSpace W0 T W ∧
        t = Module.finrank ℝ ↥W - Module.finrank ℝ ↥W0}
      (Module.finrank ℝ E + 1 - Module.finrank ℝ ↥W0) ↔
    ∃ (G : E →ₗ[ℝ] E) (b : E), b ≠ 0 ∧
      W0 ≤ (graphMap G b).range ∧ (graphMap G b).range ≤ T ∧
      ∀ z : ℂ, graphRank G b z = Module.finrank ℝ E

end Q1.Section02_EquivalentReformulation.Subsection04_MinimalOrder.SpectralTightness
