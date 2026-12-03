import Q1.Tools.RowSpace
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


/-- 固定行秩不足时，任何补行都无法让总行满秩：`rank L ≤ rank L₀ + #R`。 -/
theorem rank_fromRows_le {K : Type*} [Field K] {r0 r n : ℕ} (L0 : Matrix (Fin r0) (Fin n) K)
    (R : Matrix (Fin r) (Fin n) K) :
    (Matrix.fromRows L0 R).rank ≤ L0.rank + R.rank := by
  rw [Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion.rank_eq_finrank_rowSpace,
    Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion.rank_eq_finrank_rowSpace,
    Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion.rank_eq_finrank_rowSpace,
    Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion.rowSpace_fromRows]
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion.rowSpace L0)
    (Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion.rowSpace R)
  omega

/-- **结论 71(1) 的退化分支**：若 `rank L₀ < r₀`，则 `q = r₀ + r` 行永远不可能行满秩。 -/
theorem rank_fromRows_lt_of_rank_lt {K : Type*} [Field K] {r0 r n : ℕ} (L0 : Matrix (Fin r0) (Fin n) K)
    (R : Matrix (Fin r) (Fin n) K) (h : L0.rank < r0) :
    (Matrix.fromRows L0 R).rank < r0 + r := by
  have h1 := rank_fromRows_le L0 R
  have h2 : R.rank ≤ r := by
    simpa using Matrix.rank_le_card_height R
  omega

end Q1.Section06_Kronecker.Subsection03_RowSlotComplexity.RowSlotComplexity060302
