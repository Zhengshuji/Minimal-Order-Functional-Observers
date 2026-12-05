import Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.R00_02_02_Sandwich.Auxiliary

/-!
`Q1/Section00_EquivalentReformulation/Subsection02_Subspaces/R00_02_02_Sandwich/Sandwich.lean`

00.02.02 的 Claims：夹逼（Claim 1）、可实现性（Claim 2）与 `r = 0` 的边界。
-/

set_option linter.unnecessarySimpa false

namespace Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.Sandwich

open Module LinearMap
open Matrix
open Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion

variable {K : Type*} [Field K]

/-- [Claim 1] **Proposition 4，正向（夹逼）**：对 `L = [L₀; R]`，

`row (L₀ M) ⊆ row ([L₀;R] M) ⊆ row M`，且 `dim row([L₀;R] M) ≤ dim row(L₀ M) + r`；
并且 `T = row M` 的每个元素都是某个自由行的像。 -/
theorem sandwich {n0 r m n : Type*} [Fintype n0] [Fintype r] [Fintype m] [Fintype n]
    [DecidableEq m]
    (L0 : Matrix n0 m K) (R : Matrix r m K) (M : Matrix m n K) :
    rowSpace (L0 * M) ≤ rowSpace (Matrix.fromRows L0 R * M) ∧
    rowSpace (Matrix.fromRows L0 R * M) ≤ rowSpace M ∧
    Module.finrank K ↥(rowSpace (Matrix.fromRows L0 R * M))
      ≤ Module.finrank K ↥(rowSpace (L0 * M)) + Fintype.card r ∧
    (∀ w : n → K, w ∈ rowSpace M → ∃ u : m → K, Matrix.vecMul u M = w) := by
  have hW : rowSpace (Matrix.fromRows L0 R * M)
      = rowSpace (L0 * M) ⊔ rowSpace (R * M) := by
    rw [Matrix.fromRows_mul, rowSpace_fromRows]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hW]
    exact le_sup_left
  · rw [hW]
    exact sup_le (rowSpace_mul_le L0 M) (rowSpace_mul_le R M)
  · rw [hW]
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq
      (rowSpace (L0 * M)) (rowSpace (R * M))
    have hR : Module.finrank K ↥(rowSpace (R * M)) ≤ Fintype.card r := by
      rw [← rank_eq_finrank_rowSpace]
      exact Matrix.rank_le_card_height (R * M)
    omega
  · intro w hw
    exact (mem_rowSpace_iff_exists_vecMul M w).mp hw

/-- [Claim 2] **Proposition 4，逆向（可实现性）**：若 `W₀ ⊆ W ⊆ row M` 且
`dim W ≤ dim W₀ + r`，则存在恰有 `r` 行的 `R`，使
`row ([L₀;R] M) = W`。 -/
theorem sandwich_converse {r0 r n : ℕ} {m : Type*} [Fintype m]
    (L0 : Matrix (Fin r0) (Fin n) K)
    (M : Matrix (Fin n) m K) (W : Submodule K (m → K))
    (hW0 : rowSpace (L0 * M) ≤ W)
    (hWT : W ≤ rowSpace M)
    (hdim : Module.finrank K W ≤ Module.finrank K (rowSpace (L0 * M)) + r) :
    ∃ R : Matrix (Fin r) (Fin n) K,
      rowSpace (Matrix.fromRows L0 R * M) = W := by
  classical
  obtain ⟨V, hV⟩ := Submodule.exists_isCompl (rowSpace (L0 * M))
  have hdisj : rowSpace (L0 * M) ⊓ (W ⊓ V) = ⊥ := by
    refine le_antisymm ?_ bot_le
    refine le_trans (inf_le_inf_left _ inf_le_right) ?_
    exact le_of_eq (disjoint_iff.mp hV.disjoint)
  have hsup : rowSpace (L0 * M) ⊔ (W ⊓ V) = W := by
    refine le_antisymm (sup_le hW0 inf_le_left) ?_
    intro x hx
    have hx' : x ∈ rowSpace (L0 * M) ⊔ V := by
      rw [codisjoint_iff.mp hV.codisjoint]
      exact Submodule.mem_top
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx'
    have hbW : b ∈ W := by
      have h : b = (a + b) - a := by abel
      rw [h]
      exact Submodule.sub_mem W hx (hW0 ha)
    exact Submodule.add_mem_sup ha (Submodule.mem_inf.mpr ⟨hbW, hb⟩)
  have hfin : Module.finrank K W
      = Module.finrank K (rowSpace (L0 * M)) + Module.finrank K ↥(W ⊓ V) := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (rowSpace (L0 * M)) (W ⊓ V)
    rw [hsup, hdisj] at h
    simpa using h
  have hdr : Module.finrank K ↥(W ⊓ V) ≤ r := by omega
  let d := Module.finrank K ↥(W ⊓ V)
  have hdr' : d ≤ r := hdr
  let b : Basis (Fin d) K ↥(W ⊓ V) := Module.finBasis K ↥(W ⊓ V)
  let w : Fin r → (m → K) := fun i =>
    if h : (i : ℕ) < d then ((b ⟨i, h⟩) : m → K) else 0
  have hw : ∀ i : Fin r, w i ∈ rowSpace M := by
    intro i
    by_cases h : (i : ℕ) < d
    · have hmem : ((b ⟨i, h⟩) : m → K) ∈ W :=
        (Submodule.mem_inf.mp (b ⟨i, h⟩).2).1
      simpa [w, h] using hWT hmem
    · simp [w, h]
  obtain ⟨R, hR⟩ := exists_rows_mul_eq M w hw
  refine ⟨R, ?_⟩
  have hRU : rowSpace (R * M) = W ⊓ V := by
    refine le_antisymm ?_ ?_
    · rw [rowSpace, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      change (R * M) i ∈ (W ⊓ V)
      rw [hR i]
      by_cases h : (i : ℕ) < d
      · simpa [w, h] using (b ⟨i, h⟩).2
      · simp [w, h]
    · have himg : ⇑(W ⊓ V).subtype '' (Set.range ⇑b)
          = Set.range (fun i : Fin d => ((b i) : m → K)) := by
        ext x
        constructor
        · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
          exact ⟨i, rfl⟩
        · rintro ⟨i, rfl⟩
          exact ⟨_, ⟨i, rfl⟩, rfl⟩
      have hspan : Submodule.span K
          (Set.range (fun i : Fin d => ((b i) : m → K))) = W ⊓ V := by
        have h := congrArg (Submodule.map (W ⊓ V).subtype) b.span_eq
        rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, himg] at h
        exact h
      rw [← hspan, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      change ((b i) : m → K) ∈ rowSpace (R * M)
      have hi : (i : ℕ) < r := lt_of_lt_of_le i.isLt hdr'
      have hrow : (R * M) ⟨i, hi⟩ = ((b i) : m → K) := by
        rw [hR]
        simp [w, i.isLt]
      rw [← hrow]
      exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  rw [Matrix.fromRows_mul, rowSpace_fromRows, hRU, hsup]

/-- [Claim 2] `r = 0` 的逆命题：`W₀` 与 `row M` 之间、维数不超过 `dim W₀` 的 `W`
只能是 `W₀`。 -/
theorem sandwich_converse_zero {r0 n m : ℕ} (L0 : Matrix (Fin r0) (Fin n) K)
    (M : Matrix (Fin n) (Fin m) K) (W : Submodule K (Fin m → K))
    (hW0 : rowSpace (L0 * M) ≤ W)
    (hWT : W ≤ rowSpace M)
    (hdim : Module.finrank K W ≤ Module.finrank K (rowSpace (L0 * M))) :
    ∃ R : Matrix (Fin 0) (Fin n) K,
      rowSpace (Matrix.fromRows L0 R * M) = W :=
  sandwich_converse L0 M W hW0 hWT (by simpa using hdim)

end Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.Sandwich
