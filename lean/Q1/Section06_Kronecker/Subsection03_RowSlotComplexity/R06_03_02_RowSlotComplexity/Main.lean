import Mathlib

/-! 06.03.02 的证明起点。剩余步骤见同目录 TODO_LEAN.md。 -/

namespace Q1.Section06_Kronecker.Subsection03_RowSlotComplexity.RowSlotComplexity060302

inductive OrderConvention | slot | independentRows | independentOutputs

def acceptsDimension (model : OrderConvention) (fixedRowsOK fixedOutputsOK : Prop)
    (r₀ s₀ w κ p q : ℕ) : Prop :=
  s₀ ≤ w ∧ r₀ + (w - s₀) ≤ q ∧ (match model with
    | .slot => True
    | .independentRows => fixedRowsOK ∧ q ≤ w + κ
    | .independentOutputs => fixedOutputsOK ∧ q + p ≤ w + κ)


/-- 行槽约定：只要求 `s₀ ≤ w` 与 `r₀ + (w - s₀) ≤ q`。 -/
theorem acceptsDimension_slot_iff {r0 s0 w κ p q : ℕ} {fixedRowsOK fixedOutputsOK : Prop} :
    acceptsDimension .slot fixedRowsOK fixedOutputsOK r0 s0 w κ p q
      ↔ s0 ≤ w ∧ r0 + (w - s0) ≤ q := by
  simp [acceptsDimension]

/-- 补零行槽从首个可行阶起逐阶可行。 -/
theorem acceptsDimension_slot_succ {r0 s0 w κ p q : ℕ} {fixedRowsOK fixedOutputsOK : Prop}
    (h : acceptsDimension .slot fixedRowsOK fixedOutputsOK r0 s0 w κ p q) :
    acceptsDimension .slot fixedRowsOK fixedOutputsOK r0 s0 w κ p (q + 1) := by
  rw [acceptsDimension_slot_iff] at h ⊢
  omega

/-- 行满秩约定强于行槽约定。 -/
theorem acceptsDimension_independentRows_imp_slot {r0 s0 w κ p q : ℕ}
    {fixedRowsOK fixedOutputsOK : Prop}
    (h : acceptsDimension .independentRows fixedRowsOK fixedOutputsOK r0 s0 w κ p q) :
    acceptsDimension .slot fixedRowsOK fixedOutputsOK r0 s0 w κ p q := by
  rw [acceptsDimension_slot_iff]
  exact ⟨h.1, h.2.1⟩

end Q1.Section06_Kronecker.Subsection03_RowSlotComplexity.RowSlotComplexity060302
