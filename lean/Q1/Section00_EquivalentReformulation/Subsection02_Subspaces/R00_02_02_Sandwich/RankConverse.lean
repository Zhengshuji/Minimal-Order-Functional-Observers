import Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.R00_02_02_Sandwich.Sandwich

/-!
`Q1/Section00_EquivalentReformulation/Subsection02_Subspaces/R00_02_02_Sandwich/RankConverse.lean`

00.02.02 的 Claim 2 加强：可实现性给出的 `R` 可以取成秩恰为 `dim (W / W₀)`，
并且 `row (R M)` 与 `row (L₀ M)` 在 `W` 中互补。
-/

namespace Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.Sandwich

open Module LinearMap
open Matrix
open Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion

variable {K : Type*} [Field K]

/-- [Claim 2 加强] 若 `W₀ ⊆ W ⊆ row M` 且 `dim W ≤ dim W₀ + r`，则存在恰有 `r` 行的 `R`，
使 `row ([L₀;R] M) = W`、`rank R = dim W − dim W₀`，且 `row (R M)` 与 `W₀` 在 `W` 中互补。 -/
theorem sandwich_converse_rank {r0 r n : ℕ} {m : Type*} [Fintype m]
    (L0 : Matrix (Fin r0) (Fin n) K) (M : Matrix (Fin n) m K)
    (W : Submodule K (m → K))
    (hW0 : rowSpace (L0 * M) ≤ W)
    (hWT : W ≤ rowSpace M)
    (hdim : Module.finrank K W ≤ Module.finrank K (rowSpace (L0 * M)) + r) :
    ∃ R : Matrix (Fin r) (Fin n) K,
      rowSpace (Matrix.fromRows L0 R * M) = W ∧
      Matrix.rank R = Module.finrank K W - Module.finrank K (rowSpace (L0 * M)) ∧
      Disjoint (rowSpace (L0 * M)) (rowSpace (R * M)) ∧
      rowSpace (L0 * M) ⊔ rowSpace (R * M) = W := by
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
  have hpre : ∀ i : Fin d, ∃ u : Fin n → K, Matrix.vecMul u M = ((b i) : m → K) := by
    intro i
    exact (mem_rowSpace_iff_exists_vecMul M ((b i) : m → K)).mp
      (hWT (Submodule.mem_inf.mp (b i).2).1)
  choose u hu using hpre
  let w : Fin r → (m → K) := fun i =>
    if h : (i : ℕ) < d then ((b ⟨i, h⟩) : m → K) else 0
  let R : Matrix (Fin r) (Fin n) K := fun i j =>
    if h : (i : ℕ) < d then u ⟨i, h⟩ j else 0
  have hRw : ∀ i, (R * M) i = w i := by
    intro i
    have h1 : (R * M) i = Matrix.vecMul (R i) M := by
      ext j
      simp [Matrix.mul_apply, Matrix.vecMul_apply_eq_sum]
    rw [h1]
    by_cases h : (i : ℕ) < d
    · have hRi : R i = u ⟨i, h⟩ := by funext j; simp [R, h]
      have hwi : w i = ((b ⟨i, h⟩) : m → K) := by simp [w, h]
      rw [hRi, hwi]
      exact hu ⟨i, h⟩
    · have hRi : R i = (0 : Fin n → K) := by funext j; simp [R, h]
      have hwi : w i = (0 : m → K) := by simp [w, h]
      rw [hRi, hwi]
      simp
  have hRU : rowSpace (R * M) = W ⊓ V := by
    refine le_antisymm ?_ ?_
    · rw [rowSpace, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      change (R * M) i ∈ (W ⊓ V)
      rw [hRw i]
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
      dsimp only
      change ((b i) : m → K) ∈ rowSpace (R * M)
      have hi : (i : ℕ) < r := lt_of_lt_of_le i.isLt hdr'
      have hrow : (R * M) ⟨i, hi⟩ = ((b i) : m → K) := by
        rw [hRw]
        simp [w, i.isLt]
      rw [← hrow]
      exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  have hspanU : Submodule.span K (Set.range (fun i : Fin d => u i)) = rowSpace R := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      dsimp only
      have hi : (i : ℕ) < r := lt_of_lt_of_le i.isLt hdr'
      have hrow : R ⟨i, hi⟩ = u i := by funext j; simp [R, i.isLt]
      rw [← hrow]
      exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    · rw [rowSpace, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      dsimp only
      by_cases h : (i : ℕ) < d
      · have hRi : R i = u ⟨i, h⟩ := by funext j; simp [R, h]
        rw [hRi]
        exact Submodule.subset_span ⟨⟨i, h⟩, rfl⟩
      · have hRi : R i = (0 : Fin n → K) := by funext j; simp [R, h]
        rw [hRi]
        exact Submodule.zero_mem _
  have hind : LinearIndependent K u := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have h1 : (∑ i : Fin d, g i • ((b i) : m → K)) = 0 := by
      have h0 : Matrix.vecMulLinear M (∑ i : Fin d, g i • u i) = 0 := by
        rw [hg]
        simp
      simpa [map_sum, map_smul, Matrix.vecMulLinear_apply, hu] using h0
    have h2 : (∑ i : Fin d, g i • b i : ↥(W ⊓ V)) = 0 := by
      refine Subtype.ext ?_
      simpa using h1
    exact (Fintype.linearIndependent_iff.mp b.linearIndependent) g h2 j
  have hrank : Matrix.rank R = d := by
    rw [rank_eq_finrank_rowSpace, ← hspanU, finrank_span_eq_card hind]
    simp
  refine ⟨R, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.fromRows_mul, rowSpace_fromRows, hRU, hsup]
  · rw [hrank]
    omega
  · rw [hRU]
    exact disjoint_iff.mpr hdisj
  · rw [hRU, hsup]

end Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.Sandwich
