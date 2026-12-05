import Mathlib

/-! 06.01.02 的证明起点。剩余步骤见同目录 TODO_LEAN.md。 -/

namespace Q1.Section06_Kronecker.Subsection01_GeometricReduction.GeometricReduction060102

def sectionDimension (degrees : List ℕ) : ℕ := (degrees.map (· + 1)).sum

theorem sectionDimension_cons (e : ℕ) (es : List ℕ) :
    sectionDimension (e :: es) = e + 1 + sectionDimension es := rfl

open Module

/-- The dimension of the quotient section space from a surjective section map. -/
theorem finrank_section_quotient {K E F : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] [FiniteDimensional K E]
    (q : E →ₗ[K] F) (es : List ℕ) (hq : Function.Surjective q)
    (hker : finrank K ↥q.ker = sectionDimension es) :
    finrank K F = finrank K E - sectionDimension es := by
  have h := LinearMap.finrank_range_add_finrank_ker q
  rw [LinearMap.range_eq_top.mpr hq, finrank_top, hker] at h
  omega

/-- Existence and uniqueness of the induced multiplication on quotient sections. -/
theorem sections_multiplication_descends {K E₁ E₀ F₁ F₀ : Type*} [Field K]
    [AddCommGroup E₁] [Module K E₁] [AddCommGroup E₀] [Module K E₀]
    [AddCommGroup F₁] [Module K F₁] [AddCommGroup F₀] [Module K F₀]
    (q₁ : E₁ →ₗ[K] F₁) (q₀ : E₀ →ₗ[K] F₀) (m : E₁ →ₗ[K] E₀)
    (hsurj : q₁.range = ⊤) (hker : q₁.ker ≤ (q₀.comp m).ker) :
    ∃! mQ : F₁ →ₗ[K] F₀, mQ.comp q₁ = q₀.comp m := by
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective q₁ hsurj
  let g := q₀.comp m
  have hsplit (y : F₁) : q₁ (s y) = y := LinearMap.congr_fun hs y
  refine ⟨g.comp s, ?_, ?_⟩
  · ext x
    change g (s (q₁ x)) = g x
    have hz : s (q₁ x) - x ∈ q₁.ker := by
      rw [LinearMap.mem_ker, map_sub, hsplit, sub_self]
    exact sub_eq_zero.mp (by simpa [map_sub, g] using LinearMap.mem_ker.mp (hker hz))
  · intro f hf
    ext y
    have h := LinearMap.congr_fun hf (s y)
    change f (q₁ (s y)) = g (s y) at h
    rwa [hsplit] at h

/-- Injectivity follows from the reverse inclusion of the two kernels. -/
theorem quotient_multiplication_injective {K E₁ E₀ F₁ F₀ : Type*} [Field K]
    [AddCommGroup E₁] [Module K E₁] [AddCommGroup E₀] [Module K E₀]
    [AddCommGroup F₁] [Module K F₁] [AddCommGroup F₀] [Module K F₀]
    (q₁ : E₁ →ₗ[K] F₁) (q₀ : E₀ →ₗ[K] F₀) (m : E₁ →ₗ[K] E₀)
    (mQ : F₁ →ₗ[K] F₀) (hsurj : Function.Surjective q₁)
    (hcomm : mQ.comp q₁ = q₀.comp m) (hker : (q₀.comp m).ker ≤ q₁.ker) :
    Function.Injective mQ := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  rintro y hy
  obtain ⟨x, rfl⟩ := hsurj y
  have hx : x ∈ (q₀.comp m).ker := by
    rw [← hcomm]
    exact hy
  have hy0 := LinearMap.mem_ker.mp (hker hx)
  simpa using hy0

/-- The image of the dual of a section map is the whole first-twist
dual quotient when multiplication has precisely the required kernel.
This is the finite-dimensional transfer used in H3. -/
theorem dual_section_projection_eq {K E₁ E₀ F₁ F₀ : Type*} [Field K]
    [AddCommGroup E₁] [Module K E₁] [AddCommGroup E₀] [Module K E₀]
    [AddCommGroup F₁] [Module K F₁] [AddCommGroup F₀] [Module K F₀]
    (q₁ : E₁ →ₗ[K] F₁) (q₀ : E₀ →ₗ[K] F₀) (m : E₁ →ₗ[K] E₀)
    (hsurj : Function.Surjective q₁) (hker : (q₀.comp m).ker = q₁.ker) :
    q₀.dualMap.range.map m.dualMap = q₁.dualMap.range := by
  obtain ⟨mQ, hcomm, _⟩ := sections_multiplication_descends q₁ q₀ m
    (LinearMap.range_eq_top.mpr hsurj) hker.ge
  have hinj := quotient_multiplication_injective q₁ q₀ m mQ hsurj hcomm hker.le
  have hsurjQ := LinearMap.dualMap_surjective_of_injective hinj
  have he (g : Module.Dual K F₀) :
      m.dualMap (q₀.dualMap g) = q₁.dualMap (mQ.dualMap g) := by
    apply LinearMap.ext
    intro x
    change g (q₀ (m x)) = g (mQ (q₁ x))
    exact congrArg g (LinearMap.congr_fun hcomm x).symm
  ext y
  constructor
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨mQ.dualMap g, (he g).symm⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨g, hg⟩ := hsurjQ z
    exact ⟨q₀.dualMap g, ⟨g, rfl⟩, (he g).trans (congrArg q₁.dualMap hg)⟩

/-- A two-generator homogeneous pencil covers every projective direction,
including the infinite one, under the section-kernel criterion. -/
theorem dual_section_pencil_eq {K E₁ E₀ F₁ F₀ : Type*} [Field K]
    [AddCommGroup E₁] [Module K E₁] [AddCommGroup E₀] [Module K E₀]
    [AddCommGroup F₁] [Module K F₁] [AddCommGroup F₀] [Module K F₀]
    (q₁ : E₁ →ₗ[K] F₁) (q₀ : E₀ →ₗ[K] F₀) (m₀ m₁ : E₁ →ₗ[K] E₀)
    (hsurj : Function.Surjective q₁)
    (hker : ∀ a b : K, (a, b) ≠ (0, 0) → (q₀.comp (a • m₀ + b • m₁)).ker = q₁.ker) :
    ∀ a b : K, (a, b) ≠ (0, 0) →
      q₀.dualMap.range.map ((a • m₀ + b • m₁).dualMap) = q₁.dualMap.range :=
  fun a b h => dual_section_projection_eq q₁ q₀ _ hsurj (hker a b h)

theorem sectionDimension_eq_sum_add_length (a : List ℕ) :
    sectionDimension a = a.sum + a.length := by
  induction a with
  | nil => rfl
  | cons e es ih =>
      simp only [sectionDimension_cons, ih, List.sum_cons, List.length_cons]
      omega

theorem finrank_dualAnnihilator {K : Type*} [Field K] {E : Type*} [AddCommGroup E]
    [Module K E] [FiniteDimensional K E] (M : Submodule K E) :
    finrank K M.dualAnnihilator = finrank K E - finrank K M := by
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq M
  omega

theorem le_dualAnnihilator_iff {K : Type*} [Field K] {E : Type*} [AddCommGroup E]
    [Module K E] (W₀ : Submodule K (Module.Dual K E)) (M : Submodule K E) :
    W₀ ≤ M.dualAnnihilator ↔ M ≤ W₀.dualCoannihilator :=
  Submodule.le_dualAnnihilator_iff_le_dualCoannihilator (U := W₀) (V := M)

theorem dim_dualAnnihilator_section (a es : List ℕ)
    (M : Submodule ℚ (Fin (sectionDimension a) → ℚ))
    (hM : finrank ℚ M = sectionDimension es) :
    finrank ℚ M.dualAnnihilator = (a.sum + a.length) - sectionDimension es := by
  rw [finrank_dualAnnihilator, hM, sectionDimension_eq_sum_add_length]
  simp

/-- 满射的对偶像等于核的零化子。 -/
theorem range_dualMap_eq_dualAnnihilator_ker {K : Type*} [Field K]
    {E : Type*} [AddCommGroup E] [Module K E]
    {F : Type*} [AddCommGroup F] [Module K F]
    (q : E →ₗ[K] F) (hq : Function.Surjective q) :
    q.dualMap.range = q.ker.dualAnnihilator :=
  LinearMap.range_dualMap_eq_dualAnnihilator_ker_of_surjective q hq

/-- 对偶像的维数 = `dim E − dim ker q`，与 `finrank_section_quotient` 同一恒等式。 -/
theorem finrank_range_dualMap_eq {K : Type*} [Field K]
    {E : Type*} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    {F : Type*} [AddCommGroup F] [Module K F]
    (q : E →ₗ[K] F) (hq : Function.Surjective q) :
    finrank K q.dualMap.range = finrank K E - finrank K q.ker := by
  rw [range_dualMap_eq_dualAnnihilator_ker q hq, finrank_dualAnnihilator]

end Q1.Section06_Kronecker.Subsection01_GeometricReduction.GeometricReduction060102
