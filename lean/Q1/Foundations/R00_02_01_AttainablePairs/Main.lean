import Q1.Foundations.R00_02_01_AttainablePairs.Auxiliary

/-!
`Q1/Foundations/R00_02_01_AttainablePairs/Main.lean`

00.02.01 结论 3（可达行对与有效维数）：
`kappa_obs = r d₀`；可行行对恰是行对映射的像；`k ≤ d₀`；`r ≥ 1` 时 `d₀ ≤ kappa_obs`。
-/

namespace Q1.Foundations.AttainablePairs

open Module LinearMap

variable {K E F : Type*} [Field K]
  [AddCommGroup E] [Module K E] [FiniteDimensional K E]
  [AddCommGroup F] [Module K F] [FiniteDimensional K F]

/-- **结论 3（可达行对与有效维数）**。设 `f` 单射（`N` 列满秩），则

1. `kappa_obs = r · d₀`，其中 `d₀ = finrank (freePairSpace f g)`；
2. `y` 属于自由行对空间当且仅当它是某个 `x` 的像 `(f x, g x)`；
3. `finrank E ≤ d₀`（即 `k ≤ d₀`）；
4. `r ≥ 1` 时 `d₀ ≤ kappa_obs`。
-/
theorem attainable_pairs (r : ℕ) (f g : E →ₗ[K] F) (hf : Function.Injective f) :
    kappaObs r f g = r * finrank K (freePairSpace f g) ∧
    (∀ y : F × F, y ∈ freePairSpace f g ↔ ∃ x : E, (f x, g x) = y) ∧
    finrank K E ≤ finrank K (freePairSpace f g) ∧
    (1 ≤ r → finrank K (freePairSpace f g) ≤ kappaObs r f g) := by
  refine ⟨kappaObs_eq_mul_freePairSpace r f g, ?_,
    finrank_domain_le_freePairSpace f g hf, ?_⟩
  · intro y
    exact mem_freePairSpace_iff f g y
  · intro hr
    rw [kappaObs_eq_mul_freePairSpace]
    exact Nat.le_mul_of_pos_left _ hr

end Q1.Foundations.AttainablePairs
