import Mathlib

/-! 04.03.02 的证明起点。剩余步骤见同目录 TODO_LEAN.md。 -/

namespace Q1.Section04_MinimalOrder.Subsection03_Construction.Construction040302

noncomputable def liftRows {I E V : Type*} (ρ : E → V) (z : I → V)
    (hz : ∀ i, z i ∈ Set.range ρ) : I → E := fun i => (hz i).choose

theorem liftRows_spec {I E V : Type*} (ρ : E → V) (z : I → V)
    (hz : ∀ i, z i ∈ Set.range ρ) (i : I) : ρ (liftRows ρ z hz i) = z i :=
  (hz i).choose_spec

end Q1.Section04_MinimalOrder.Subsection03_Construction.Construction040302
