import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Prod

/-!
`Q1/Section00_EquivalentReformulation/Subsection02_Subspaces/R00_02_01_AttainablePairs/Auxiliary.lean`

00.02.01 的抽象层：行对映射 `x ↦ (f x, g x)`、自由行对空间
`range (pairMap f g)`、有效坐标数 `kappaObs r f g = r * finrank (range pairMap)`。
-/

set_option linter.unusedSectionVars false

namespace Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.AttainablePairs

open Module LinearMap

variable {K E F : Type*} [Field K]
  [AddCommGroup E] [Module K E] [FiniteDimensional K E]
  [AddCommGroup F] [Module K F] [FiniteDimensional K F]

/-- [Definition] 行对映射 `x ↦ (f x, g x)`，即 `(N, A ∘ N)` 的抽象形式。 -/
def pairMap (f g : E →ₗ[K] F) : E →ₗ[K] F × F :=
  f.prod g

@[simp]
theorem pairMap_apply (f g : E →ₗ[K] F) (x : E) :
    pairMap f g x = (f x, g x) :=
  rfl

/-- [Lemma] 行对映射的核是两个核的交。 -/
theorem ker_pairMap (f g : E →ₗ[K] F) :
    LinearMap.ker (pairMap f g) = LinearMap.ker f ⊓ LinearMap.ker g := by
  ext x
  simp [pairMap, LinearMap.mem_ker]

/-- [Lemma] 秩–零化度（加法形式）。 -/
theorem finrank_ker_add_finrank_range (T : E →ₗ[K] F) :
    finrank K (LinearMap.ker T) + finrank K (LinearMap.range T)
      = finrank K E := by
  have h := LinearMap.finrank_range_add_finrank_ker T
  omega

/-- [Definition] 自由行对空间：`range (pairMap f g)`，即 `row [N  AN]` 的抽象形式。 -/
def freePairSpace (f g : E →ₗ[K] F) : Submodule K (F × F) :=
  LinearMap.range (pairMap f g)

/-- [Lemma] 属于自由行对空间当且仅当是某个 `x` 的像。 -/
theorem mem_freePairSpace_iff (f g : E →ₗ[K] F) (y : F × F) :
    y ∈ freePairSpace f g ↔ ∃ x : E, (f x, g x) = y :=
  Iff.rfl

/-- [Lemma] 自由行对空间的维数加上公共核的维数等于状态维数。 -/
theorem finrank_freePairSpace_add_ker (f g : E →ₗ[K] F) :
    finrank K (freePairSpace f g)
        + finrank K ↥(LinearMap.ker f ⊓ LinearMap.ker g) = finrank K E := by
  rw [freePairSpace]
  have h := finrank_ker_add_finrank_range (pairMap f g)
  rw [ker_pairMap] at h
  omega

/-- [Definition] 有效坐标数：`kappa_obs = r * dim (range pairMap)`。 -/
noncomputable def kappaObs (r : ℕ) (f g : E →ₗ[K] F) : ℕ :=
  r * finrank K (LinearMap.range (pairMap f g))

/-- [Lemma] `kappa_obs` 等于 `r` 乘自由行对空间的维数。 -/
theorem kappaObs_eq_mul_freePairSpace (r : ℕ) (f g : E →ₗ[K] F) :
    kappaObs r f g = r * finrank K (freePairSpace f g) :=
  rfl

/-- [Lemma] `range f` 的维数不超过自由行对空间的维数。 -/
theorem finrank_range_le_freePairSpace (f g : E →ₗ[K] F) :
    finrank K (LinearMap.range f) ≤ finrank K (freePairSpace f g) := by
  have h : LinearMap.range f = (freePairSpace f g).map (LinearMap.fst K F F) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨(f x, g x), ⟨x, rfl⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      rcases hp with ⟨x, rfl⟩
      exact ⟨x, rfl⟩
  rw [h]
  exact Submodule.finrank_map_le _ _

/-- [Lemma] `f` 满射（例如 `N` 列满秩）时，`dim F ≤ d₀`（即 `k ≤ d₀`）。 -/
theorem finrank_le_freePairSpace_of_surjective (f g : E →ₗ[K] F)
    (hf : Function.Surjective f) :
    finrank K F ≤ finrank K (freePairSpace f g) := by
  have htop : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hf
  have h : finrank K F = finrank K (LinearMap.range f) := by
    rw [htop]
    exact (finrank_top K F).symm
  rw [h]
  exact finrank_range_le_freePairSpace f g

/-- [Lemma] `d₀ ≤ 2k`：自由行对空间的维数不超过 `2 * dim F`。 -/
theorem finrank_freePairSpace_le_two_mul (f g : E →ₗ[K] F) :
    finrank K (freePairSpace f g) ≤ 2 * finrank K F := by
  calc finrank K (freePairSpace f g)
      ≤ finrank K (F × F) := Submodule.finrank_le _
    _ = finrank K F + finrank K F := Module.finrank_prod
    _ = 2 * finrank K F := by omega

end Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.AttainablePairs
