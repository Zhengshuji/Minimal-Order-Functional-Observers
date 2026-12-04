import Q1.Section06_Kronecker.Subsection03_RowSlotComplexity.R06_03_02_RowSlotComplexity.PinnedLift
import Q1.Section06_Kronecker.Subsection03_RowSlotComplexity.R06_03_01_RowSlotOrder.PinnedOrder
import Q1.Section06_Kronecker.Subsection03_RowSlotComplexity.R06_03_01_RowSlotOrder.PinnedRankSurplus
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

open Module
open Q1.Section06_Kronecker.Subsection03_RowSlotComplexity.RowSlotOrder

/-- Exact interval for an independent lift of a specified attainable space. -/
theorem exists_independent_lift_iff {K V E : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup E] [Module K E] [FiniteDimensional K V] [FiniteDimensional K E]
    (ρ : V →ₗ[K] E) (A : Submodule K V) (W : Submodule K E)
    (hA : A.map ρ ≤ W) (hW : W ≤ LinearMap.range ρ) (q : ℕ) :
    (∃ X : Submodule K V, A ≤ X ∧ X.map ρ = W ∧ finrank K ↥X = q) ↔
      finrank K ↥A + (finrank K ↥W - finrank K ↥(A.map ρ)) ≤ q ∧
        q ≤ finrank K ↥W + finrank K ↥(LinearMap.ker ρ) := by
  let B := LinearMap.ker ρ
  let C := W.comap ρ
  have hAC : A ≤ C := Submodule.map_le_iff_le_comap.mp hA
  have hBC : B ≤ C := fun x hx => by
    change ρ x ∈ W
    rw [LinearMap.mem_ker.mp hx]
    exact W.zero_mem
  have hF (X : Submodule K V) : X.map ρ = W ↔ X ≤ C ∧ X ⊔ B = C := by
    constructor
    · intro h
      have hXC := Submodule.map_le_iff_le_comap.mp h.le
      refine ⟨hXC, le_antisymm (sup_le hXC hBC) ?_⟩
      intro x hx
      have hy : ρ x ∈ X.map ρ := h.symm ▸ hx
      obtain ⟨y, hyX, hyρ⟩ := Submodule.mem_map.mp hy
      have hzB : x - y ∈ B := by
        rw [LinearMap.mem_ker, map_sub, hyρ, sub_self]
      exact Submodule.mem_sup.mpr ⟨y, hyX, x - y, hzB, by abel⟩
    · rintro ⟨hXC, hX⟩
      refine le_antisymm (Submodule.map_le_iff_le_comap.mpr hXC) ?_
      intro w hw
      obtain ⟨x, rfl⟩ := hW hw
      have hx : x ∈ X ⊔ B := hX.symm ▸ hw
      obtain ⟨y, hyX, z, hzB, hsum⟩ := Submodule.mem_sup.mp hx
      exact Submodule.mem_map.mpr ⟨y, hyX, by rw [← hsum, map_add, LinearMap.mem_ker.mp hzB, add_zero]⟩
  have hdimC : finrank K ↥C = finrank K ↥W + finrank K ↥B := finrank_comap_eq ρ W hW
  have hρA := LinearMap.finrank_range_add_finrank_ker (ρ.comp A.subtype)
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp] at hρA
  have hker : finrank K ↥(B.comap A.subtype) = finrank K ↥(A ⊓ B) := by
    rw [show B.comap A.subtype = (A ⊓ B).comap A.subtype by ext x; exact ⟨fun hx => ⟨x.2, hx⟩, fun hx => hx.2⟩]
    exact finrank_comap_subtype_of_le inf_le_left
  change finrank K ↥(A.map ρ) + finrank K ↥(B.comap A.subtype) = finrank K ↥A at hρA
  rw [hker] at hρA
  have hmono := Submodule.finrank_mono hA
  constructor
  · rintro ⟨X, hAX, hmap, hdim⟩
    obtain ⟨hXC, hsup⟩ := (hF X).mp hmap
    obtain ⟨hlo, hhi⟩ := (pinned_lift_iff A B C hAC hBC q).mp ⟨X, hAX, hXC, hsup, hdim⟩
    change _ ≤ q ∧ q ≤ finrank K ↥W + finrank K ↥B
    exact ⟨by omega, by omega⟩
  · rintro ⟨hl, hu⟩
    change q ≤ finrank K ↥W + finrank K ↥B at hu
    obtain ⟨X, hAX, hXC, hsup, hdim⟩ := (pinned_lift_iff A B C hAC hBC q).mpr
      ⟨by omega, by omega⟩
    exact ⟨X, hAX, (hF X).mpr ⟨hXC, hsup⟩, hdim⟩

end Q1.Section06_Kronecker.Subsection03_RowSlotComplexity.RowSlotComplexity060302
