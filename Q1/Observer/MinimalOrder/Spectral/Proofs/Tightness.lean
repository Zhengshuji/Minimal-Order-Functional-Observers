import Architect
import Q1.Observer.MinimalOrder.Spectral.Statements
import Q1.Observer.MinimalOrder.Spectral.Proofs.LowerBound
import Q1.LinearAlgebra.RealPairComplex

/-!
# 02.04.02 §3.5 紧性的投影维数等价形式

若存在达到谱下界的可行 `W`，则 `dim W = a+1`，由谱下界和结构上界挤压出
`π₁ W = π₂ W = a`；反之，若投影等于固定目标空间且维数为 `a+1`，则相对维数
正好达到下界，且任意可行扩张的相对维数都不小于它。
-/

namespace Q1.Observer.MinimalOrder.Spectral

open Module Matrix
open Q1.LinearAlgebra.RowPair
open Q1.LinearAlgebra.Complexification
open Q1.LinearAlgebra.RealPairComplex

section RealProjectionTightness
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

local instance (priority := 10000) realPairProdModule :
    Module ℂ
      (Q1.LinearAlgebra.Complexification E × Q1.LinearAlgebra.Complexification E) :=
      Prod.instModule

/-- 02.04.02 §3.5：紧性等价于存在投影为 `E`、维数 `a+1` 的可行扩张。 -/
@[blueprint "spectral.tightIffProjectionDim"
  (title := /-- 02.04.02 §3.5 紧性的等价形式 -/)
  (statement := /-- 设 $W_0\ne0$ 且 $a-s_0+1>0$，下界取到（最小相对维数为 $a-s_0+1$）当且仅当存在可行 $W$ 满足 $\pi_1W=\pi_2W=\pi_1W_0+\pi_2W_0$、$\dim W=a+1$ 且所有复频率投影维数为 $a$。 -/)
  (proof := /-- 由 IsLeast 取达到下界的 $W$，用谱下界与结构上界挤压出 $\dim W=a+1$ 及两个投影等于 $E$；反过来验证该 $W$ 达到下界，且任意可行扩张由谱下界给出相对维数不小于下界。 -/)
  (hasProof := true) (latexEnv := "proposition")]
theorem tight_iff_projection_dim {W0 T : Submodule ℝ (E × E)}
    (hne : W0 ≠ ⊥)
    (hpos : 0 < Module.finrank ℝ ↥(pi1 W0 ⊔ pi2 W0) + 1 - Module.finrank ℝ ↥W0) :
    IsLeast {t : ℕ | ∃ W, FeasiblePairSpace W0 T W ∧
        t = Module.finrank ℝ ↥W - Module.finrank ℝ ↥W0}
      (Module.finrank ℝ ↥(pi1 W0 ⊔ pi2 W0) + 1 - Module.finrank ℝ ↥W0) ↔
    ∃ W, FeasiblePairSpace W0 T W ∧
      pi1 W = pi1 W0 ⊔ pi2 W0 ∧
      pi2 W = pi1 W0 ⊔ pi2 W0 ∧
      Module.finrank ℝ ↥W = Module.finrank ℝ ↥(pi1 W0 ⊔ pi2 W0) + 1 ∧
      ∀ z : ℂ, Module.finrank ℂ ↥(piLam z (pairComplex W)) =
        Module.finrank ℝ ↥(pi1 W0 ⊔ pi2 W0) := by
  classical
  let a := Module.finrank ℝ ↥(pi1 W0 ⊔ pi2 W0)
  let s := Module.finrank ℝ ↥W0
  constructor
  · intro hleast
    obtain ⟨W, hf, ht⟩ := hleast.1
    rcases hf with ⟨hsub, hT, hle, hspec⟩
    have hlow0 := spectral_extension_bounds hne hsub hle hspec
    have hlow : a + 1 - s ≤ Module.finrank ℝ ↥W - s := by
      have hw0 : s ≤ Module.finrank ℝ ↥W := Submodule.finrank_mono hsub
      have h1 : a ≤ Module.finrank ℝ ↥(pi1 (K := ℝ) W) := hlow0.1
      have h2 : Module.finrank ℝ ↥(pi1 (K := ℝ) W) <
          s + (Module.finrank ℝ ↥W - s) := hlow0.2
      omega
    have hs0leW : s ≤ Module.finrank ℝ ↥W := Submodule.finrank_mono hsub
    have hdim : Module.finrank ℝ ↥W = a + 1 := by
      dsimp [a, s] at hpos ht hlow
      omega
    have hEleq : pi1 W0 ⊔ pi2 W0 ≤ pi1 (K := ℝ) W := by
      refine sup_le (Submodule.map_mono hsub) ?_
      exact (Submodule.map_mono hsub).trans hle
    have hωpos : 0 < Module.finrank ℝ ↥(pi1 (K := ℝ) W) := by
      by_contra hnot
      have hωzero : Module.finrank ℝ ↥(pi1 (K := ℝ) W) = 0 :=
        Nat.eq_zero_of_not_pos hnot
      have hpi1bot : pi1 (K := ℝ) W = ⊥ := Submodule.finrank_eq_zero.mp hωzero
      have hpi2bot : pi2 (K := ℝ) W = ⊥ :=
        le_bot_iff.mp (hle.trans (le_of_eq hpi1bot))
      have hWbot : W = ⊥ := by
        apply le_bot_iff.mp
        intro p hp
        have h1 : p.1 ∈ pi1 (K := ℝ) W := ⟨p, hp, rfl⟩
        have h2 : p.2 ∈ pi2 (K := ℝ) W := ⟨p, hp, rfl⟩
        rw [hpi1bot] at h1
        rw [hpi2bot] at h2
        have h1' : p.1 = 0 := by simpa using h1
        have h2' : p.2 = 0 := by simpa using h2
        rw [Submodule.mem_bot]
        ext <;> assumption
      have hW0bot : W0 = ⊥ :=
        le_bot_iff.mp (hsub.trans (le_of_eq hWbot))
      exact hne hW0bot
    have hb := real_structure_bound hle hωpos hspec
    have hωeq : Module.finrank ℝ ↥(pi1 (K := ℝ) W) =
        Module.finrank ℝ ↥(pi1 W0 ⊔ pi2 W0) := by
      have hEledim := Submodule.finrank_mono hEleq
      dsimp [a] at hdim ⊢
      omega
    have hpi1eq : pi1 (K := ℝ) W = pi1 W0 ⊔ pi2 W0 :=
      eq_of_le_of_finrank_eq hEleq hωeq.symm
    have hspec0 := hspec 0
    rw [piLam_zero] at hspec0
    have hdim2C : Module.finrank ℂ ↥(pi2 (K := ℂ) (pairComplex W)) =
        Module.finrank ℂ ↥(pi1 (K := ℂ) (pairComplex W)) := hspec0
    have hdim2R : Module.finrank ℝ ↥(pi2 (K := ℝ) W) =
        Module.finrank ℝ ↥(pi1 (K := ℝ) W) := by
      have h2 : Module.finrank ℂ ↥(pi2 (K := ℂ) (pairComplex W)) =
          Module.finrank ℝ ↥(pi2 (K := ℝ) W) := by
        rw [pi2_pairComplex,
          Q1.LinearAlgebra.Complexification.finrank_complexifySubmodule]
      have h1 : Module.finrank ℂ ↥(pi1 (K := ℂ) (pairComplex W)) =
          Module.finrank ℝ ↥(pi1 (K := ℝ) W) := by
        rw [pi1_pairComplex,
          Q1.LinearAlgebra.Complexification.finrank_complexifySubmodule]
      rw [h2, h1] at hdim2C
      exact hdim2C
    have hpi2eq : pi1 (K := ℝ) W = pi2 (K := ℝ) W :=
      pi1_eq_pi2_of_le_of_finrank_eq hle hdim2R
    have hpi2 : pi2 (K := ℝ) W = pi1 W0 ⊔ pi2 W0 := by
      rw [← hpi1eq]
      exact hpi2eq.symm
    have hspecE : ∀ z : ℂ, Module.finrank ℂ ↥(piLam z (pairComplex W)) =
        Module.finrank ℝ ↥(pi1 W0 ⊔ pi2 W0) := by
      intro z
      have hz := hspec z
      rw [pi1_pairComplex,
        Q1.LinearAlgebra.Complexification.finrank_complexifySubmodule] at hz
      rw [hz, ← hpi1eq]
    refine ⟨W, ⟨hsub, hT, hle, hspec⟩, hpi1eq, hpi2, ?_, hspecE⟩
    dsimp [a] at hdim
    exact hdim
  · rintro ⟨W, hf, hpi1, hpi2, hdim, hspecE⟩
    rcases hf with ⟨hsub, hT, hle, hspec⟩
    constructor
    · refine ⟨W, ⟨hsub, hT, hle, hspec⟩, ?_⟩
      rw [hdim]
    · rintro t ⟨V, hV, rfl⟩
      rcases hV with ⟨hV0, hVT, hVle, hVspec⟩
      have hlow0 := spectral_extension_bounds hne hV0 hVle hVspec
      have hlow : a + 1 - s ≤ Module.finrank ℝ ↥V - s := by
        have hw0 : s ≤ Module.finrank ℝ ↥V := Submodule.finrank_mono hV0
        have h1 : a ≤ Module.finrank ℝ ↥(pi1 (K := ℝ) V) := hlow0.1
        have h2 : Module.finrank ℝ ↥(pi1 (K := ℝ) V) <
            s + (Module.finrank ℝ ↥V - s) := hlow0.2
        omega
      dsimp [a, s] at hlow ⊢
      exact hlow

end RealProjectionTightness

end Q1.Observer.MinimalOrder.Spectral
