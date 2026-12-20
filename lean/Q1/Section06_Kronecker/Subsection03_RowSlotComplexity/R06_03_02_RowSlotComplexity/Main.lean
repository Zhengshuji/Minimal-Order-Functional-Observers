import Q1.Section06_Kronecker.Subsection03_RowSlotComplexity.R06_03_01_RowSlotOrder.ReachableDimension
import Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.R00_02_02_Sandwich.Main
import Q1.Section03_ParametricComplexity.Subsection00_FeasibleOrderLegacy.R03_01_01_MinimalOrderTheorem.Auxiliary
import Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.R00_02_02_Sandwich.Sandwich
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


/-- 规定行秩不足时，任何补行都无法让总行满秩：`rank L ≤ rank L₀ + #R`。 -/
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

open Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion
open Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.Sandwich

/-- An independent fixed prefix can be extended to any specified row space
of the required dimension. -/
theorem exists_fromRows_basis_of_le {K : Type*} [Field K] {r₀ r n : ℕ}
    (L₀ : Matrix (Fin r₀) (Fin n) K) (X : Submodule K (Fin n → K))
    (hL : rowSpace L₀ ≤ X) (hr₀ : L₀.rank = r₀)
    (hX : finrank K ↥X = r₀ + r) :
    ∃ R : Matrix (Fin r) (Fin n) K, rowSpace (Matrix.fromRows L₀ R) = X ∧
      (Matrix.fromRows L₀ R).rank = r₀ + r := by
  classical
  have hone : rowSpace (1 : Matrix (Fin n) (Fin n) K) = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_eq le_top
    rw [← rank_eq_finrank_rowSpace, Matrix.rank_one, finrank_top]
    simp [Module.finrank_pi_fintype]
  obtain ⟨R, hR⟩ := sandwich_converse L₀ (1 : Matrix (Fin n) (Fin n) K) X
    (by simpa using hL) (by rw [hone]; exact le_top) (by
      rw [Matrix.mul_one, ← rank_eq_finrank_rowSpace, hr₀, hX])
  rw [Matrix.mul_one] at hR
  exact ⟨R, hR, by rw [rank_eq_finrank_rowSpace, hR, hX]⟩

/-- An output subspace in the kernel consumes exactly its dimension from the
top end of the independent lifting interval. -/
theorem output_independent_subspace_iff {K V E : Type*} [Field K] [AddCommGroup V]
    [Module K V] [AddCommGroup E] [Module K E] [FiniteDimensional K V] [FiniteDimensional K E]
    (ρ : V →ₗ[K] E) (A Y : Submodule K V) (W : Submodule K E)
    (hY : Y ≤ LinearMap.ker ρ) (hAY : A ⊓ Y = ⊥) (hA : A.map ρ ≤ W)
    (hW : W ≤ LinearMap.range ρ) (q : ℕ) :
    (∃ X : Submodule K V, A ≤ X ∧ X.map ρ = W ∧ X ⊓ Y = ⊥ ∧ finrank K ↥X = q) ↔
      finrank K ↥A + (finrank K ↥W - finrank K ↥(A.map ρ)) ≤ q ∧
        q + finrank K ↥Y ≤ finrank K ↥W + finrank K ↥(LinearMap.ker ρ) := by
  have hmapY : Y.map ρ = ⊥ := by
    apply le_antisymm _ bot_le
    rintro _ ⟨y, hy, rfl⟩
    have hz := LinearMap.mem_ker.mp (hY hy)
    simpa using hz
  have hmap (X : Submodule K V) : (X ⊔ Y).map ρ = X.map ρ := by
    rw [Submodule.map_sup, hmapY, sup_bot_eq]
  have hdAY : finrank K ↥(A ⊔ Y) = finrank K ↥A + finrank K ↥Y :=
    finrank_sup_of_inf_bot hAY
  have hAYmap : (A ⊔ Y).map ρ ≤ W := by rwa [hmap]
  constructor
  · rintro ⟨X, hAX, hX, hXY, hq⟩
    have hdXY : finrank K ↥(X ⊔ Y) = q + finrank K ↥Y := by
      rw [finrank_sup_of_inf_bot hXY, hq]
    have h := (exists_independent_lift_iff ρ (A ⊔ Y) W hAYmap hW
      (q + finrank K ↥Y)).mp ⟨X ⊔ Y, sup_le_sup_right hAX _, (hmap X).trans hX, hdXY⟩
    rw [hdAY, hmap] at h
    exact ⟨by omega, h.2⟩
  · rintro ⟨hl, hu⟩
    obtain ⟨X', hAX', hmapX', hdX'⟩ :=
      (exists_independent_lift_iff ρ (A ⊔ Y) W hAYmap hW
        (q + finrank K ↥Y)).mpr ⟨by rw [hdAY, hmap]; omega, hu⟩
    obtain ⟨X, hAX, _, hsup, hdim⟩ :=
      (pinned_lift_iff A Y X' (le_sup_left.trans hAX') (le_sup_right.trans hAX') q).mpr
        ⟨by rw [hAY, hdX', finrank_bot, zero_add], by omega⟩
    have hfin := Submodule.finrank_sup_add_finrank_inf_eq X Y
    rw [hsup, hdX', hdim] at hfin
    have hdisj : X ⊓ Y = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    exact ⟨X, hAX, by rw [← hmap X, hsup, hmapX'], hdisj, hdim⟩

/-- A stacked matrix is full row rank precisely when each block is full
row rank and their row spaces intersect trivially. -/
theorem rank_fromRows_eq_card_iff {K I J V : Type*} [Field K]
    [Fintype I] [Fintype J] [Fintype V] (C : Matrix I V K) (L : Matrix J V K) :
    (Matrix.fromRows C L).rank = Fintype.card I + Fintype.card J ↔
      C.rank = Fintype.card I ∧ L.rank = Fintype.card J ∧
        rowSpace L ⊓ rowSpace C = ⊥ := by
  have hc := Matrix.rank_le_card_height C
  have hl := Matrix.rank_le_card_height L
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (rowSpace C) (rowSpace L)
  rw [← rowSpace_fromRows, ← rank_eq_finrank_rowSpace, ← rank_eq_finrank_rowSpace,
    ← rank_eq_finrank_rowSpace, inf_comm] at hdim
  constructor
  · intro h
    exact ⟨by omega, by omega, Submodule.finrank_eq_zero.mp (by omega)⟩
  · rintro ⟨hc', hl', he⟩
    rw [he, finrank_bot, add_zero, hc', hl'] at hdim
    exact hdim

/-- The matrix rank guard belonging to an order convention. -/
def matrixRankGuard {K : Type*} [Field K] {p r₀ r n : ℕ}
    (model : OrderConvention) (Cy : Matrix (Fin p) (Fin n) K)
    (L₀ : Matrix (Fin r₀) (Fin n) K) (R : Matrix (Fin r) (Fin n) K) : Prop :=
  let L := Matrix.fromRows L₀ R
  match model with
  | .slot => True
  | .independentRows => L.rank = r₀ + r
  | .independentOutputs => (Matrix.fromRows Cy L).rank = p + (r₀ + r)

/-- The three dimension filters are exact for actual matrices realizing
a prescribed compressed row space. -/
theorem accepts_iff_has_matrix {K : Type*} [Field K] {p r₀ r n m : ℕ}
    (model : OrderConvention) (Cy : Matrix (Fin p) (Fin n) K)
    (L₀ : Matrix (Fin r₀) (Fin n) K) (M : Matrix (Fin n) (Fin m) K)
    (W : Submodule K (Fin m → K)) (hA : rowSpace (L₀ * M) ≤ W)
    (hW : W ≤ rowSpace M) (hY : rowSpace Cy ≤ (Matrix.vecMulLinear M).ker) :
    acceptsDimension model (L₀.rank = r₀) ((Matrix.fromRows Cy L₀).rank = p + r₀)
        r₀ (finrank K ↥(rowSpace (L₀ * M))) (finrank K ↥W)
        (finrank K ↥(Matrix.vecMulLinear M).ker) p (r₀ + r) ↔
      ∃ R : Matrix (Fin r) (Fin n) K,
        rowSpace (Matrix.fromRows L₀ R * M) = W ∧ matrixRankGuard model Cy L₀ R := by
  classical
  let ρ := Matrix.vecMulLinear M
  let A := rowSpace L₀
  let Y := rowSpace Cy
  have hmap (I : Type) [Fintype I] (L : Matrix I (Fin n) K) :
      rowSpace (L * M) = (rowSpace L).map ρ :=
    Q1.Section03_ParametricComplexity.Subsection00_FeasibleOrderLegacy.MinimalOrderTheorem.rowSpace_mul_eq_map L M
  have hrange : ρ.range = rowSpace M := range_eq_rowSpace M
  have hAr : A.map ρ ≤ W := by simpa only [hmap] using hA
  have hWr : W ≤ ρ.range := hrange.symm ▸ hW
  have hsw := Submodule.finrank_mono hA
  cases model with
  | slot =>
    rw [acceptsDimension_slot_iff]
    constructor
    · rintro ⟨_, h⟩
      obtain ⟨R, hR⟩ := sandwich_converse (r := r) L₀ M W hA hW (by omega)
      exact ⟨R, hR, trivial⟩
    · rintro ⟨R, hR, _⟩
      have h := ((sandwich_criterion (r := r) L₀ M).1 R).2.2.1
      rw [hR] at h
      exact ⟨hsw, by omega⟩
  | independentRows =>
    constructor
    · rintro ⟨_, hl, hfixed, hu⟩
      have hAd : finrank K ↥A = r₀ := (rank_eq_finrank_rowSpace L₀).symm.trans hfixed
      obtain ⟨X, hAX, hX, hd⟩ := (exists_independent_lift_iff ρ A W hAr hWr (r₀ + r)).mpr
        ⟨by rwa [hAd, ← hmap _], hu⟩
      obtain ⟨R, hR, hr⟩ := exists_fromRows_basis_of_le L₀ X hAX hfixed hd
      exact ⟨R, by rw [hmap, hR, hX], hr⟩
    · rintro ⟨R, hR, hr⟩
      change (Matrix.fromRows L₀ R).rank = r₀ + r at hr
      have hfixed : L₀.rank = r₀ := by
        have h := Matrix.rank_le_card_height L₀
        simp only [Fintype.card_fin] at h
        by_contra hn
        exact (rank_fromRows_lt_of_rank_lt L₀ R (lt_of_le_of_ne h hn)).ne hr
      let X := rowSpace (Matrix.fromRows L₀ R)
      have hAX : A ≤ X := by dsimp [A, X]; rw [rowSpace_fromRows]; exact le_sup_left
      have hdim : finrank K ↥X = r₀ + r := (rank_eq_finrank_rowSpace _).symm.trans hr
      have h := (exists_independent_lift_iff ρ A W hAr hWr (r₀ + r)).mp
        ⟨X, hAX, by rw [hmap] at hR; exact hR, hdim⟩
      change finrank K ↥(rowSpace L₀) + _ ≤ _ ∧ _ at h
      rw [← rank_eq_finrank_rowSpace, hfixed, ← hmap _] at h
      exact ⟨hsw, h.1, hfixed, h.2⟩
  | independentOutputs =>
    have stack_fixed := rank_fromRows_eq_card_iff Cy L₀
    simp only [Fintype.card_fin] at stack_fixed
    constructor
    · rintro ⟨_, hl, hfixed, hu⟩
      obtain ⟨hCy, hL₀, hd⟩ := stack_fixed.mp hfixed
      have hAd : finrank K ↥A = r₀ := (rank_eq_finrank_rowSpace L₀).symm.trans hL₀
      have hYd : finrank K ↥Y = p := (rank_eq_finrank_rowSpace Cy).symm.trans hCy
      obtain ⟨X, hAX, hX, hXY, hdim⟩ :=
        (output_independent_subspace_iff ρ A Y W hY hd hAr hWr (r₀ + r)).mpr
          ⟨by rwa [hAd, ← hmap _], by rw [hYd]; exact hu⟩
      obtain ⟨R, hR, hr⟩ := exists_fromRows_basis_of_le L₀ X hAX hL₀ hdim
      refine ⟨R, by rw [hmap, hR, hX], ?_⟩
      have hout := rank_fromRows_eq_card_iff Cy (Matrix.fromRows L₀ R)
      simp only [Fintype.card_fin, Fintype.card_sum] at hout
      exact hout.mpr ⟨hCy, hr, by rw [hR]; exact hXY⟩
    · rintro ⟨R, hR, hr⟩
      let L := Matrix.fromRows L₀ R
      let X := rowSpace L
      change (Matrix.fromRows Cy L).rank = p + (r₀ + r) at hr
      have hout := rank_fromRows_eq_card_iff Cy L
      simp only [Fintype.card_fin, Fintype.card_sum] at hout
      obtain ⟨hCy, hL, hXY⟩ := hout.mp hr
      have hL₀ : L₀.rank = r₀ := by
        have h := Matrix.rank_le_card_height L₀
        simp only [Fintype.card_fin] at h
        by_contra hn
        exact (rank_fromRows_lt_of_rank_lt L₀ R (lt_of_le_of_ne h hn)).ne hL
      have hAX : A ≤ X := by dsimp [A, X, L]; rw [rowSpace_fromRows]; exact le_sup_left
      have hfix := stack_fixed.mpr ⟨hCy, hL₀, le_antisymm
        ((inf_le_inf_right Y hAX).trans hXY.le) bot_le⟩
      have hdim : finrank K ↥X = r₀ + r := (rank_eq_finrank_rowSpace L).symm.trans hL
      have h := (output_independent_subspace_iff ρ A Y W hY
        (stack_fixed.mp hfix).2.2 hAr hWr (r₀ + r)).mp
          ⟨X, hAX, by rw [hmap] at hR; exact hR, hXY, hdim⟩
      change finrank K ↥(rowSpace L₀) + _ ≤ _ ∧ _ + finrank K ↥(rowSpace Cy) ≤ _ at h
      have hYd : finrank K ↥(rowSpace Cy) = p := (rank_eq_finrank_rowSpace Cy).symm.trans hCy
      rw [← rank_eq_finrank_rowSpace, hL₀, ← hmap _, hYd] at h
      exact ⟨hsw, h.1, hfix, h.2⟩

/-- Once the DP dimension set is exact for the geometry, checking every
dimension against the chosen interval gives the original bounded matrix test. -/
theorem accepts_reachable_iff_has_bounded_matrix {K : Type*} [Field K] {p r₀ r n m : ℕ}
    (model : OrderConvention) (Cy : Matrix (Fin p) (Fin n) K)
    (L₀ : Matrix (Fin r₀) (Fin n) K) (M : Matrix (Fin n) (Fin m) K)
    (feasible : Submodule K (Fin m → K) → Prop) (dimensions : Finset ℕ)
    (hY : rowSpace Cy ≤ (Matrix.vecMulLinear M).ker)
    (hDims : ∀ w, w ∈ dimensions ↔ ∃ W, feasible W ∧ rowSpace (L₀ * M) ≤ W ∧
      W ≤ rowSpace M ∧ finrank K ↥W = w) :
    (r₀ + r ≤ n ∧ ∃ w ∈ dimensions,
      acceptsDimension model (L₀.rank = r₀) ((Matrix.fromRows Cy L₀).rank = p + r₀)
        r₀ (finrank K ↥(rowSpace (L₀ * M))) w (finrank K ↥(Matrix.vecMulLinear M).ker)
        p (r₀ + r)) ↔
      r₀ + r ≤ n ∧ ∃ W, feasible W ∧ rowSpace (L₀ * M) ≤ W ∧ W ≤ rowSpace M ∧
        ∃ R : Matrix (Fin r) (Fin n) K,
          rowSpace (Matrix.fromRows L₀ R * M) = W ∧ matrixRankGuard model Cy L₀ R := by
  constructor
  · rintro ⟨hn, w, hw, h⟩
    obtain ⟨W, hf, ha, hb, rfl⟩ := (hDims w).mp hw
    exact ⟨hn, W, hf, ha, hb, (accepts_iff_has_matrix model Cy L₀ M W ha hb hY).mp h⟩
  · rintro ⟨hn, W, hf, ha, hb, h⟩
    exact ⟨hn, finrank K ↥W, (hDims _).mpr ⟨W, hf, ha, hb, rfl⟩,
      (accepts_iff_has_matrix model Cy L₀ M W ha hb hY).mpr h⟩


/-- **行槽矩阵接口**：补 `r` 行能实现 `W` 当且仅当 `dim W` 不超过
`dim row(L₀M)` 加 `r`。 -/
theorem slot_matrix_iff {K : Type*} [Field K] {r0 r n m : ℕ}
    (L0 : Matrix (Fin r0) (Fin n) K) (M : Matrix (Fin n) (Fin m) K)
    (W : Submodule K (Fin m → K))
    (hA : rowSpace (L0 * M) ≤ W) (hW : W ≤ rowSpace M) :
    (∃ R : Matrix (Fin r) (Fin n) K,
        rowSpace (Matrix.fromRows L0 R * M) = W) ↔
      finrank K ↥W ≤ finrank K ↥(rowSpace (L0 * M)) + r := by
  constructor
  · rintro ⟨R, hR⟩
    have h := (Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.Sandwich.sandwich_criterion
      (K := K) (r := r) L0 M).1 R
    exact hR ▸ h.2.2.1
  · intro hdim
    exact (Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.Sandwich.sandwich_criterion
      (K := K) (r := r) L0 M).2 W hA hW hdim


/-- 用共享的 `ReachableDimension` 表述 `hDims` 的同一矩阵桥。 -/
theorem accepts_reachable_iff_has_bounded_matrix_reachable {K : Type*} [Field K]
    {p r₀ r n m : ℕ}
    (model : OrderConvention) (Cy : Matrix (Fin p) (Fin n) K)
    (L₀ : Matrix (Fin r₀) (Fin n) K) (M : Matrix (Fin n) (Fin m) K)
    (feasible : Submodule K (Fin m → K) → Prop) (dimensions : Finset ℕ)
    (hY : rowSpace Cy ≤ (Matrix.vecMulLinear M).ker)
    (hDims : ∀ w, w ∈ dimensions ↔
      Q1.Section06_Kronecker.Subsection03_RowSlotComplexity.RowSlotOrder060301.ReachableDimension
        feasible L₀ M w) :
    (r₀ + r ≤ n ∧ ∃ w ∈ dimensions,
      acceptsDimension model (L₀.rank = r₀) ((Matrix.fromRows Cy L₀).rank = p + r₀)
        r₀ (finrank K ↥(rowSpace (L₀ * M))) w (finrank K ↥(Matrix.vecMulLinear M).ker)
        p (r₀ + r)) ↔
      r₀ + r ≤ n ∧ ∃ W, feasible W ∧ rowSpace (L₀ * M) ≤ W ∧ W ≤ rowSpace M ∧
        ∃ R : Matrix (Fin r) (Fin n) K,
          rowSpace (Matrix.fromRows L₀ R * M) = W ∧ matrixRankGuard model Cy L₀ R :=
  accepts_reachable_iff_has_bounded_matrix model Cy L₀ M feasible dimensions hY hDims

end Q1.Section06_Kronecker.Subsection03_RowSlotComplexity.RowSlotComplexity060302
