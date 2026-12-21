import Q1.Section04_KroneckerDynamicProgramming.Subsection04_DynamicProgrammingAndRowSlot.R04_04_02_CompressedDynamicProgramming.Main
import Q1.Section04_KroneckerDynamicProgramming.Subsection04_DynamicProgrammingAndRowSlot.R04_04_01_BasicDynamicProgramming.Main
import Mathlib
import Q1.Section04_KroneckerDynamicProgramming.Subsection04_DynamicProgrammingAndRowSlot.R04_04_03_RowSlotOrder.PinnedOrder
import Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.R04_03_02_SelectionCriterion.HallTight

/-!
# 06.03.01 The minimal order of the row-slot model

Conclusion 70 of `06.03.01_行槽模型的最小阶.md`: for a fixed reachable row space
`W' = L.map ρ` above `W₀ = L₀.map ρ`, the least number of row slots is

  `q_min(W') = r₀ + dim (W'/W₀) = r₀ + (w - s₀)`:

every `L ≥ L₀` with `L.map ρ = W'` satisfies the lower bound, and the bound is
attained.  These are dimension statements about the row spaces (rows are assumed
independent, so `#rows = finrank`).

- `slotCost ρ L₀ W' = finrank L₀ + (finrank W' - finrank (L₀.map ρ))`
- `slot_lower_bound` / `slotCost_le_finrank`: `r₀ + (w - s₀) ≤ dim L`
  (and `slotCost_le_card`: `r₀ + (w - s₀) ≤ q` for a `q`-row spanning family);
- `exists_slotCost_eq`: some `L ≥ L₀` with `L.map ρ = W'` has
  `dim L = r₀ + (w - s₀)`;
- `slot_min_formula`: Conclusion 70 — attained and minimal;
- `min_slotCost`: the arithmetic of minimizing over the reachable dimensions,
  `min_W (r₀ + (w - s₀)) = r₀ + w_min - s₀`.
-/

namespace Q1.Section04_KroneckerDynamicProgramming.Subsection04_DynamicProgrammingAndRowSlot.RowSlotOrder

open Module
open Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.SelectionCriterion

variable {K V W : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [FiniteDimensional K V] [FiniteDimensional K W]

/-- Row-slot cost of realizing the reachable row space `W'` on top of `L₀`:
`r₀ + (w - s₀)` in the notation of 06.03.01, i.e. the number of `L₀` rows plus
`dim (W'/W₀)`. -/
noncomputable def slotCost (ρ : V →ₗ[K] W) (L₀ : Submodule K V) (W' : Submodule K W) : ℕ :=
  finrank K ↥L₀ + (finrank K ↥W' - finrank K ↥(L₀.map ρ))

/-- `dim (W'/W₀) = dim W' - dim W₀`. -/
theorem finrank_quotient_eq_sub {W' W₀ : Submodule K W} (h : W₀ ≤ W') :
    finrank K (W' ⧸ W₀.comap W'.subtype) = finrank K ↥W' - finrank K ↥W₀ := by
  have h1 : finrank K ↥(W₀.comap W'.subtype) = finrank K ↥W₀ :=
    finrank_comap_subtype_of_le h
  have h2 := Submodule.finrank_quotient_add_finrank (W₀.comap W'.subtype)
  omega

/-- **Row-slot lower bound.** Any `L ≥ L₀` needs at least
`dim L₀ + dim (L.map ρ / L₀.map ρ)` rows (dimensions of the row spaces). -/
theorem slot_lower_bound (ρ : V →ₗ[K] W) {L₀ L : Submodule K V} (h : L₀ ≤ L) :
    finrank K ↥L₀ + finrank K ((L.map ρ) ⧸ (L₀.map ρ).comap (L.map ρ).subtype)
      ≤ finrank K ↥L := by
  classical
  set W₀ : Submodule K W := L₀.map ρ with hW₀def
  set W' : Submodule K W := L.map ρ with hW'def
  have hmem : ∀ x : ↥L, ρ (x : V) ∈ W' := fun x =>
    Submodule.mem_map.mpr ⟨(x : V), x.2, rfl⟩
  -- the map `L → W'/W₀`, `x ↦ ρ x mod W₀`; its kernel is `L ⊓ ρ⁻¹(W₀) ⊇ L₀`
  let ψ : ↥L →ₗ[K] (W' ⧸ W₀.comap W'.subtype) :=
    (Submodule.mkQ (W₀.comap W'.subtype)).comp
      ((ρ.comp L.subtype).codRestrict W' hmem)
  have hψ_apply : ∀ x : ↥L, ψ x = Submodule.Quotient.mk (⟨ρ (x : V), hmem x⟩ : ↥W') := by
    intro x
    show (Submodule.mkQ (W₀.comap W'.subtype))
      (LinearMap.codRestrict W' (ρ.comp L.subtype) hmem x) = _
    rw [Submodule.mkQ_apply]
    rfl
  have hker : LinearMap.ker ψ = (L ⊓ W₀.comap ρ).comap L.subtype := by
    ext x
    constructor
    · intro hx
      rw [LinearMap.mem_ker, hψ_apply] at hx
      have h2 : (⟨ρ (x : V), hmem x⟩ : ↥W') ∈ W₀.comap W'.subtype :=
        (Submodule.Quotient.mk_eq_zero (W₀.comap W'.subtype)).mp hx
      exact ⟨x.2, Submodule.mem_comap.mp h2⟩
    · rintro ⟨hxL, hxcomap⟩
      rw [LinearMap.mem_ker, hψ_apply]
      exact (Submodule.Quotient.mk_eq_zero (W₀.comap W'.subtype)).mpr
        (Submodule.mem_comap.mpr hxcomap)
  have hfin_ker : finrank K ↥(LinearMap.ker ψ) = finrank K ↥(L ⊓ W₀.comap ρ) := by
    rw [hker]
    exact finrank_comap_subtype_of_le inf_le_left
  have hL₀_le : L₀ ≤ L ⊓ W₀.comap ρ := by
    intro x hx
    exact ⟨h hx, Submodule.mem_comap.mpr (Submodule.mem_map.mpr ⟨x, hx, rfl⟩)⟩
  have hsurj : Function.Surjective ψ := by
    intro y
    obtain ⟨w, hw⟩ := Submodule.mkQ_surjective (W₀.comap W'.subtype) y
    obtain ⟨v, hvL, hvw⟩ := Submodule.mem_map.mp w.2
    refine ⟨⟨v, hvL⟩, ?_⟩
    show (Submodule.mkQ (W₀.comap W'.subtype))
      (⟨ρ v, hmem ⟨v, hvL⟩⟩ : ↥W') = y
    have hw' : (⟨ρ v, hmem ⟨v, hvL⟩⟩ : ↥W') = w := Subtype.ext hvw
    rw [hw', hw]
  have hrn := LinearMap.finrank_range_add_finrank_ker ψ
  have hrange : LinearMap.range ψ = ⊤ := LinearMap.range_eq_top.mpr hsurj
  rw [hrange, finrank_top, hfin_ker] at hrn
  have hmono : finrank K ↥L₀ ≤ finrank K ↥(L ⊓ W₀.comap ρ) :=
    Submodule.finrank_mono hL₀_le
  omega

/-- `slotCost` in quotient form. -/
theorem slotCost_eq_quotient (ρ : V →ₗ[K] W) (L₀ : Submodule K V) {W' : Submodule K W}
    (h : L₀.map ρ ≤ W') :
    slotCost ρ L₀ W'
      = finrank K ↥L₀ + finrank K (W' ⧸ (L₀.map ρ).comap W'.subtype) := by
  rw [slotCost, finrank_quotient_eq_sub h]

/-- Lower bound in `slotCost` form: `r₀ + (w - s₀) ≤ dim L` for every `L ≥ L₀`
with `L.map ρ = W'`. -/
theorem slotCost_le_finrank (ρ : V →ₗ[K] W) {L₀ L : Submodule K V} (h : L₀ ≤ L) :
    slotCost ρ L₀ (L.map ρ) ≤ finrank K ↥L := by
  rw [slotCost_eq_quotient ρ L₀ (Submodule.map_mono h)]
  exact slot_lower_bound ρ h

/-- Row-count form of the lower bound: a family of `q` rows whose span is the row
space `L` needs `q ≥ r₀ + (w - s₀)`. -/
theorem slotCost_le_card (ρ : V →ₗ[K] W) {L₀ L : Submodule K V} (h : L₀ ≤ L) {q : ℕ}
    (f : Fin q → V) (hspan : Submodule.span K (Set.range f) = L) :
    slotCost ρ L₀ (L.map ρ) ≤ q := by
  have h1 : slotCost ρ L₀ (L.map ρ) ≤ finrank K ↥L := slotCost_le_finrank ρ h
  have h2 : finrank K ↥L ≤ q := by
    rw [← hspan]
    haveI : Fintype ↥(Set.range f) := (Set.finite_range f).fintype
    have hc := finrank_span_le_card (R := K) (Set.range f)
    rw [Set.toFinset_card] at hc
    have hq : Fintype.card ↥(Set.range f) ≤ q := by
      simpa using Fintype.card_range_le (f := f)
    omega
  omega

/-- The image of a submodule of `E` under the inclusion has the same dimension. -/
theorem finrank_map_subtype {E : Submodule K V} (C : Submodule K ↥E) :
    finrank K ↥(C.map E.subtype) = finrank K ↥C := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (E.subtype.comp C.subtype)
  have hrange : LinearMap.range (E.subtype.comp C.subtype) = C.map E.subtype := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hker : LinearMap.ker (E.subtype.comp C.subtype) = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro a b hab
    exact Subtype.ext (Subtype.ext hab)
  rw [hrange, hker] at hrn
  simpa using hrn

/-- A complement of `ρ⁻¹(W₀)` inside `ρ⁻¹(W')` has dimension `dim W' - dim W₀`:
the extra rows are exactly the `W'/W₀` directions, lifted through `ρ`. -/
theorem exists_compl_comap (ρ : V →ₗ[K] W) {W₀ W' : Submodule K W} (hW₀ : W₀ ≤ W')
    (hW' : W' ≤ LinearMap.range ρ) :
    ∃ D : Submodule K V, D ≤ W'.comap ρ ∧ D ⊓ W₀.comap ρ = ⊥ ∧
      D ⊔ W₀.comap ρ = W'.comap ρ ∧
      finrank K ↥D = finrank K ↥W' - finrank K ↥W₀ := by
  classical
  have hF_le_E : W₀.comap ρ ≤ W'.comap ρ := fun x hx =>
    Submodule.mem_comap.mpr (hW₀ (Submodule.mem_comap.mp hx))
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl ((W₀.comap ρ).comap (W'.comap ρ).subtype)
  have hinner : Submodule.map (W'.comap ρ).subtype
      ((W₀.comap ρ).comap (W'.comap ρ).subtype) = W₀.comap ρ :=
    Submodule.map_comap_eq_of_le (by rw [Submodule.range_subtype]; exact hF_le_E)
  refine ⟨C.map (W'.comap ρ).subtype, Submodule.map_subtype_le _ _, ?_, ?_, ?_⟩
  · apply le_antisymm _ bot_le
    rintro x ⟨hxD, hxF⟩
    obtain ⟨c, hcC, rfl⟩ := Submodule.mem_map.mp hxD
    have hcF : c ∈ (W₀.comap ρ).comap (W'.comap ρ).subtype := hxF
    have hcbot : c ∈ ((W₀.comap ρ).comap (W'.comap ρ).subtype) ⊓ C := ⟨hcF, hcC⟩
    rw [hC.disjoint.eq_bot] at hcbot
    simpa using hcbot
  · have h := congrArg (Submodule.map (W'.comap ρ).subtype) hC.codisjoint.eq_top
    rw [Submodule.map_sup, Submodule.map_top, Submodule.range_subtype, hinner] at h
    simpa [sup_comm] using h
  · have hCfin : finrank K ↥(C.map (W'.comap ρ).subtype) = finrank K ↥C :=
      finrank_map_subtype C
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq C
      ((W₀.comap ρ).comap (W'.comap ρ).subtype)
    rw [sup_comm C ((W₀.comap ρ).comap (W'.comap ρ).subtype), hC.codisjoint.eq_top,
      inf_comm C ((W₀.comap ρ).comap (W'.comap ρ).subtype), hC.disjoint.eq_bot,
      finrank_top, finrank_bot, add_zero] at hsup
    have hFfin : finrank K ↥((W₀.comap ρ).comap (W'.comap ρ).subtype)
        = finrank K ↥(W₀.comap ρ) := finrank_comap_subtype_of_le hF_le_E
    have hEfin : finrank K ↥(W'.comap ρ) = finrank K ↥W' + finrank K ↥(LinearMap.ker ρ) :=
      finrank_comap_eq ρ W' hW'
    have hFfin' : finrank K ↥(W₀.comap ρ) = finrank K ↥W₀ + finrank K ↥(LinearMap.ker ρ) :=
      finrank_comap_eq ρ W₀ (le_trans hW₀ hW')
    omega

/-- **Attainment.** Every reachable `W'` above `W₀ = L₀.map ρ` is realized by
some `L ≥ L₀` with exactly `r₀ + (w - s₀)` rows. -/
theorem exists_slotCost_eq (ρ : V →ₗ[K] W) (L₀ : Submodule K V) {W' : Submodule K W}
    (hW' : W' ≤ LinearMap.range ρ) (hW₀ : L₀.map ρ ≤ W') :
    ∃ L : Submodule K V, L₀ ≤ L ∧ L.map ρ = W' ∧ finrank K ↥L = slotCost ρ L₀ W' := by
  classical
  set W₀ : Submodule K W := L₀.map ρ with hW₀def
  obtain ⟨D, _hDE, hDinf, hDsup, hDfin⟩ := exists_compl_comap ρ hW₀ hW'
  refine ⟨L₀ ⊔ D, le_sup_left, ?_, ?_⟩
  · have hDmap : D.map ρ ⊔ W₀ = W' := by
      have h := congrArg (Submodule.map ρ) hDsup
      have h1 : Submodule.map ρ (W₀.comap ρ) = W₀ :=
        Submodule.map_comap_eq_of_le (le_trans hW₀ hW')
      have h2 : Submodule.map ρ (W'.comap ρ) = W' := Submodule.map_comap_eq_of_le hW'
      rw [Submodule.map_sup, h1, h2] at h
      exact h
    simpa [Submodule.map_sup, hW₀def, sup_comm] using hDmap
  · have hdisj : L₀ ⊓ D = ⊥ := by
      apply le_antisymm _ bot_le
      rintro x ⟨hxL₀, hxD⟩
      have hxF : x ∈ W₀.comap ρ :=
        Submodule.mem_comap.mpr (Submodule.mem_map.mpr ⟨x, hxL₀, rfl⟩)
      have hxbot : x ∈ D ⊓ W₀.comap ρ := ⟨hxD, hxF⟩
      rw [hDinf] at hxbot
      simpa using hxbot
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq L₀ D
    rw [hdisj, finrank_bot, add_zero] at hsum
    rw [hsum, hDfin, slotCost]

/-- **Conclusion 70 (dimension form).** For a reachable row space `W'` above
`W₀ = L₀.map ρ`, the least possible dimension of `L ≥ L₀` with `L.map ρ = W'`
is `slotCost ρ L₀ W' = r₀ + (w - s₀)`; it is attained and minimal. -/
theorem slot_min_formula (ρ : V →ₗ[K] W) (L₀ : Submodule K V) {W' : Submodule K W}
    (hW' : W' ≤ LinearMap.range ρ) (hW₀ : L₀.map ρ ≤ W') :
    ∃ L : Submodule K V, L₀ ≤ L ∧ L.map ρ = W' ∧ finrank K ↥L = slotCost ρ L₀ W' ∧
      ∀ L' : Submodule K V, L₀ ≤ L' → L'.map ρ = W' →
        slotCost ρ L₀ W' ≤ finrank K ↥L' := by
  obtain ⟨L, hL₀, hLmap, hLdim⟩ := exists_slotCost_eq ρ L₀ hW' hW₀
  refine ⟨L, hL₀, hLmap, hLdim, ?_⟩
  intro L' hL'₀ hL'map
  rw [← hL'map]
  exact slotCost_le_finrank ρ hL'₀

/-- Arithmetic core of `q_min = r₀ + w_min - s₀`: minimizing the per-`W` slot
cost over a nonempty finite set of reachable dimensions gives `r₀ + w_min - s₀`. -/
theorem min_slotCost (s : Finset ℕ) (hne : s.Nonempty) (r₀ s₀ : ℕ) (hs : s₀ ≤ s.min' hne) :
    (s.image (fun w => r₀ + (w - s₀))).min' (hne.image (fun w => r₀ + (w - s₀)))
      = r₀ + (s.min' hne - s₀) := by
  apply le_antisymm
  · exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨s.min' hne, Finset.min'_mem s hne, rfl⟩)
  · obtain ⟨w, hw, hwe⟩ :=
      Finset.mem_image.mp (Finset.min'_mem _ (hne.image (fun w => r₀ + (w - s₀))))
    rw [← hwe]
    have hwge : s.min' hne ≤ w := Finset.min'_le s w hw
    omega

/-- The smallest total number of slots among a finite set of reachable
compressed dimensions, including the empty case. -/
def slotMinimum (dimensions : Finset ℕ) (r₀ s₀ : ℕ) : Option ℕ :=
  if h : dimensions.Nonempty then some (r₀ + (dimensions.min' h - s₀)) else none

/-- Computing the least reachable dimension is enough for the slot optimum. -/
theorem slotMinimum_spec (dimensions : Finset ℕ) (r₀ s₀ : ℕ) :
    match slotMinimum dimensions r₀ s₀ with
    | none => ∀ q, ¬ ∃ w ∈ dimensions, r₀ + (w - s₀) ≤ q
    | some q =>
      (∃ w ∈ dimensions, r₀ + (w - s₀) ≤ q) ∧
      ∀ q', (∃ w ∈ dimensions, r₀ + (w - s₀) ≤ q') → q ≤ q' := by
  by_cases h : dimensions.Nonempty
  · rw [slotMinimum, dif_pos h]
    refine ⟨⟨dimensions.min' h, Finset.min'_mem _ _, le_rfl⟩, ?_⟩
    rintro q' ⟨w, hw, hq⟩
    have hmin := Finset.min'_le dimensions w hw
    omega
  · rw [slotMinimum, dif_neg h]
    rintro q ⟨w, hw, _⟩
    exact h ⟨w, hw⟩

open Q1.Section04_KroneckerDynamicProgramming.Subsection04_DynamicProgrammingAndRowSlot.BasicDynamicProgramming.PinnedDP (Config ReadbackOK)
open Q1.Section04_KroneckerDynamicProgramming.Subsection04_DynamicProgrammingAndRowSlot.CompressedDynamicProgramming.PinnedMaxLast (allDimensions mem_allDimensions_iff)

/-- Numeric slot optimization using the compressed table at every layer. -/
def finiteSlotOpt (cfg : Config) (sourceSize r₀ s₀ : ℕ) : Option ℕ :=
  slotMinimum (allDimensions cfg sourceSize) r₀ s₀

/-- A slot count accepts a legal degree list if the remaining dimension fits. -/
def FitsDegreeList (cfg : Config) (sourceSize r₀ s₀ q : ℕ) : Prop :=
  ∃ degrees : List ℕ, degrees.length ≤ cfg.maxCount ∧ ReadbackOK cfg degrees ∧
    r₀ + (sourceSize - (degrees.sum + degrees.length) - s₀) ≤ q

theorem finiteSlotOpt_spec (cfg : Config) (sourceSize r₀ s₀ : ℕ) :
    match finiteSlotOpt cfg sourceSize r₀ s₀ with
    | none => ∀ q, ¬ FitsDegreeList cfg sourceSize r₀ s₀ q
    | some q => FitsDegreeList cfg sourceSize r₀ s₀ q ∧
      ∀ q', FitsDegreeList cfg sourceSize r₀ s₀ q' → q ≤ q' := by
  have hfit (q : ℕ) : FitsDegreeList cfg sourceSize r₀ s₀ q ↔
      ∃ w ∈ allDimensions cfg sourceSize, r₀ + (w - s₀) ≤ q := by
    constructor
    · rintro ⟨degrees, hl, hv, hq⟩
      exact ⟨_, (mem_allDimensions_iff cfg sourceSize _).mpr ⟨degrees, hl, hv, rfl⟩, hq⟩
    · rintro ⟨w, hw, hq⟩
      obtain ⟨degrees, hl, hv, rfl⟩ := (mem_allDimensions_iff cfg sourceSize w).mp hw
      exact ⟨degrees, hl, hv, hq⟩
  simpa only [finiteSlotOpt, hfit] using slotMinimum_spec (allDimensions cfg sourceSize) r₀ s₀

end Q1.Section04_KroneckerDynamicProgramming.Subsection04_DynamicProgrammingAndRowSlot.RowSlotOrder
