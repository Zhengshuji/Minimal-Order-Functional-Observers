import Q1.LinearAlgebra.RowCore.Basic

/-!
# 行空间夹逼与可实现性

给定 `M`，`row (L₀ M) ⊆ row ([L₀;R] M) ⊆ row M`，且新增维数不超过 `r`；
反过来任一介于两者之间且新增维数不超过 `r` 的子空间都由某个 `R` 实现。
-/

namespace Q1.LinearAlgebra.RowSpace.Sandwich

/-!

00.02.02 的辅助层：右乘不放大行空间；给定一族自由行对的原像，可把它们
同时实现为一个 `R` 的压缩行。
-/


open Module LinearMap
open Matrix
open Q1.LinearAlgebra.RowCore

variable {K : Type*} [Field K]

/-- [Lemma] **一族可达行对的原像**：若每个 `w i` 都在 `row M` 里，则存在一个 `R`，
使 `(R * M) i = w i`。 -/
theorem exists_rows_mul_eq {t m n : Type*} [Fintype t] [Fintype m] [Fintype n]
    [DecidableEq m]
    (M : Matrix m n K) (w : t → (n → K)) (hw : ∀ i, w i ∈ rowSpace M) :
    ∃ R : Matrix t m K, ∀ i, (R * M) i = w i := by
  classical
  choose u hu using fun i => (mem_rowSpace_iff_exists_vecMul M (w i)).mp (hw i)
  refine ⟨Matrix.of u, fun i => ?_⟩
  have h1 : (Matrix.of u * M) i = Matrix.vecMul (u i) M := by
    ext j
    rw [Matrix.vecMul_apply_eq_sum, Matrix.mul_apply]
    rfl
  rw [h1]
  exact hu i

/-!

00.02.02 的 Claims：夹逼（Claim 1）、可实现性（Claim 2）与 `r = 0` 的边界。
-/

set_option linter.unnecessarySimpa false


open Module LinearMap
open Matrix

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

/-!

00.02.02 的 Claim 2 加强：可实现性给出的 `R` 可以取成秩恰为 `dim (W / W₀)`，
并且 `row (R M)` 与 `row (L₀ M)` 在 `W` 中互补。
-/


open Module LinearMap
open Matrix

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

end Q1.LinearAlgebra.RowSpace.Sandwich
