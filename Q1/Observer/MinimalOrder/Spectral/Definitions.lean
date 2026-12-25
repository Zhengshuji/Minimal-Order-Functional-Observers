import Architect
import Q1.LinearAlgebra.RealPairComplex.Definitions
import Q1.Observer.Subspace.Definitions

/-!
# 02.04.02 谱下界与紧性：共同定义

给定实行对子空间 `W0`，`a = dim(π₁ W0 ⊔ π₂ W0)` 是固定投影生成的
目标空间维数，`s0 = dim W0`。`FeasiblePairSpace W0 T W` 刻画满足
`W0 ≤ W ≤ T`、`π₂ W ≤ π₁ W` 与复谱条件的可行扩张空间。
-/

namespace Q1.Observer.MinimalOrder.Spectral

open Module Matrix
open Q1.LinearAlgebra.RowPair
open Q1.LinearAlgebra.RealPairComplex

variable {K : Type*} [Field K]

/-- 02.04.02.1：目标空间维数 `a = dim(π₁ W0 ⊔ π₂ W0)`。 -/
@[blueprint "def.targetDimension"
  (title := /-- 02.04.02 §3.1 目标空间维数 -/)
  (statement := /-- 对固定行对空间 $W_0$，定义 $a=\dim(\pi_1 W_0+\pi_2 W_0)$。 -/)
  (hasProof := false) (latexEnv := "definition")]
noncomputable def targetDimension {F : Type*} [AddCommGroup F] [Module K F]
    (W0 : Submodule K (F × F)) : ℕ :=
  Module.finrank K ↥(pi1 W0 ⊔ pi2 W0)

/-- 02.04.02.1：固定行空间的维数 `s₀`。 -/
@[blueprint "def.fixedDimension"
  (title := /-- 02.04.02 §3.1 固定空间维数 -/)
  (statement := /-- 对固定行对空间 $W_0$，定义 $s_0=\dim W_0$。 -/)
  (hasProof := false) (latexEnv := "definition")]
noncomputable def fixedDimension {F : Type*} [AddCommGroup F] [Module K F]
    (W0 : Submodule K (F × F)) : ℕ :=
  Module.finrank K ↥W0

/-- 可行扩张空间（实投影条件 + 复谱条件）。 -/
def FeasiblePairSpace {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (W0 T W : Submodule ℝ (E × E)) : Prop :=
  W0 ≤ W ∧ W ≤ T ∧ pi2 W ≤ pi1 W ∧
    ∀ z : ℂ, Module.finrank ℂ ↥(piLam z (pairComplex W)) =
      Module.finrank ℂ ↥(pi1 (pairComplex W))

/-- 02.04.02.6：图扩张的像集 `{(h, Gh + αb)}`。 -/
def graphWithInput {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : E →ₗ[ℝ] E) (b : E) : Set (E × E) :=
  {p | ∃ α : ℝ, p.2 = G p.1 + α • b}

/-- 02.04.02.6：图扩张的线性参数化 `(h, α) ↦ (h, Gh + αb)`。 -/
def graphMap {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : E →ₗ[ℝ] E) (b : E) : (E × ℝ) →ₗ[ℝ] E × E where
  toFun p := (p.1, G p.1 + p.2 • b)
  map_add' p q := by
    ext
    · simp
    · simp only [Prod.fst_add, Prod.snd_add, map_add, add_smul]
      module
  map_smul' c p := by
    ext
    · simp
    · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, smul_smul, RingHom.id_apply]
      ring

/-- 02.04.02.6：实图空间 `W(G,b) = {(h, Gh + αb) : h ∈ E, α ∈ ℝ}`。 -/
@[blueprint "def.graphSubspace"
  (title := /-- 02.04.02 §3.6 图扩张 -/)
  (statement := /-- 对线性映射 $G:E\to E$ 与 $b\in E$，定义实图空间 $W(G,b)=\{(h, Gh+\alpha b):h\in E, \alpha\in\mathbb R\}$. 其中 $G,b$ 均取在实空间 $E$ 上；其复化用于涉及复频率 $\lambda$ 的条件。 -/)
  (hasProof := false) (latexEnv := "definition")]
def graphSubspace {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : E →ₗ[ℝ] E) (b : E) : Submodule ℝ (E × E) :=
  Submodule.span ℝ (Set.range (fun p : E × ℝ => (p.1, G p.1 + p.2 • b)))

/-- 02.04.02.7：图扩张的复谱秩条件 `(zI-G)E + span{b}` 的维数。 -/
noncomputable def graphRank {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : E →ₗ[ℝ] E) (b : E) (z : ℂ) : ℕ :=
  Module.finrank ℂ ↥(((z • LinearMap.id - complexifyLinear G).range) ⊔
    Submodule.span ℂ
      ({((b, (0 : E)) : Q1.LinearAlgebra.Complexification E)} :
        Set (Q1.LinearAlgebra.Complexification E)))

end Q1.Observer.MinimalOrder.Spectral
