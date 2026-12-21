import Mathlib
import Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.R04_03_02_SelectionCriterion.HallTight


/-!
# The order interval `dim W ≤ q ≤ dim W + κ`

`PINNED_MAIN_THEOREM.md` §7: for a row subspace `L` with `q` rows, the
reachable `W = ρ(L)` with `ρ(l) = lM` satisfies

  `dim W ≤ q ≤ dim W + κ`,   `κ = dim ker ρ`.

The lower bound is `finrank (L.map ρ) ≤ finrank L`.  The upper bound is
rank–nullity for `ρ` restricted to `L`, together with
`ker (ρ|_L) = L ⊓ ker ρ ≤ ker ρ`.  The endpoints are realized:
`ρ⁻¹(W')` attains `dim W' + κ`, and a section over `W'` attains `dim W'`.
-/

namespace Q1.Section04_KroneckerDynamicProgramming.Subsection04_DynamicProgrammingAndRowSlot.RowSlotOrder

open Module

variable {K V W : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [FiniteDimensional K V] [FiniteDimensional K W]

/-- The order upper bound: `dim L ≤ dim (L.map ρ) + dim (ker ρ)`. -/
theorem finrank_le_map_add_ker (ρ : V →ₗ[K] W) (L : Submodule K V) :
    finrank K ↥L ≤ finrank K ↥(L.map ρ) + finrank K ↥(LinearMap.ker ρ) := by
  have hrank := LinearMap.finrank_range_add_finrank_ker (ρ.comp L.subtype)
  have hrange : LinearMap.range (ρ.comp L.subtype) = L.map ρ := by
    ext x
    constructor
    · rintro ⟨l, rfl⟩
      exact Submodule.mem_map.mpr ⟨l, l.2, rfl⟩
    · rintro ⟨l, hl, rfl⟩
      exact ⟨⟨l, hl⟩, rfl⟩
  have hker : LinearMap.ker (ρ.comp L.subtype) = (L ⊓ LinearMap.ker ρ).comap L.subtype := by
    ext x
    constructor
    · intro hx
      have : ρ (x : V) = 0 := hx
      exact ⟨x.2, this⟩
    · intro hx
      exact hx.2
  have hfin : finrank K ↥(LinearMap.ker (ρ.comp L.subtype))
      = finrank K ↥(L ⊓ LinearMap.ker ρ) := by
    rw [hker]
    exact Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.SelectionCriterion.finrank_comap_subtype_of_le inf_le_left
  rw [hrange, hfin] at hrank
  have hle : finrank K ↥(L ⊓ LinearMap.ker ρ) ≤ finrank K ↥(LinearMap.ker ρ) :=
    Submodule.finrank_mono inf_le_right
  omega

/-- The order lower bound: `dim (L.map ρ) ≤ dim L`. -/
theorem finrank_map_le (ρ : V →ₗ[K] W) (L : Submodule K V) :
    finrank K ↥(L.map ρ) ≤ finrank K ↥L := by
  have hrank := LinearMap.finrank_range_add_finrank_ker (ρ.comp L.subtype)
  have hrange : LinearMap.range (ρ.comp L.subtype) = L.map ρ := by
    ext x
    constructor
    · rintro ⟨l, rfl⟩
      exact Submodule.mem_map.mpr ⟨l, l.2, rfl⟩
    · rintro ⟨l, hl, rfl⟩
      exact ⟨⟨l, hl⟩, rfl⟩
  rw [hrange] at hrank
  omega

/-- The `[C;L]`-adjusted upper bound: if the row space `L` lies in the preimage
of `W'` and meets the fixed row space `C ≤ ker ρ` trivially, then
`dim L + dim C ≤ dim W' + dim ker ρ`. -/
theorem finrank_add_le_of_disjoint_ker (ρ : V →ₗ[K] W) (W' : Submodule K W)
    (hW' : W' ≤ LinearMap.range ρ) (C L : Submodule K V)
    (hC : C ≤ LinearMap.ker ρ) (hL : L ≤ W'.comap ρ)
    (hLC : L ⊓ C = ⊥) :
    finrank K ↥L + finrank K ↥C ≤ finrank K ↥W' + finrank K ↥(LinearMap.ker ρ) := by
  let P : Submodule K V := W'.comap ρ
  have hker_le_P : LinearMap.ker ρ ≤ P := fun x hx => by
    show ρ x ∈ W'
    rw [LinearMap.mem_ker.mp hx]
    exact W'.zero_mem
  have hCP : C ≤ P := fun x hx => hker_le_P (hC hx)
  have hLP : L ≤ P := hL
  have hP : finrank K ↥P = finrank K ↥W' + finrank K ↥(LinearMap.ker ρ) := by
    have hrank := LinearMap.finrank_range_add_finrank_ker (ρ.comp P.subtype)
    have hrange : LinearMap.range (ρ.comp P.subtype) = W' := by
      ext x
      constructor
      · rintro ⟨p, rfl⟩
        exact p.2
      · intro hx
        rcases hW' hx with ⟨v, rfl⟩
        exact ⟨⟨v, hx⟩, rfl⟩
    have hker : LinearMap.ker (ρ.comp P.subtype) = (LinearMap.ker ρ).comap P.subtype := by
      ext x
      constructor <;> intro hx <;> exact hx
    have hfin : finrank K ↥(LinearMap.ker (ρ.comp P.subtype))
        = finrank K ↥(LinearMap.ker ρ) := by
      rw [hker]
      exact Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.SelectionCriterion.finrank_comap_subtype_of_le hker_le_P
    rw [hrange, hfin] at hrank
    exact hrank.symm
  have hsup_le : L ⊔ C ≤ P := sup_le hLP hCP
  have hfin_sup : finrank K ↥(L ⊔ C) = finrank K ↥L + finrank K ↥C := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq L C
    rw [hLC] at h
    simpa using h
  calc finrank K ↥L + finrank K ↥C
      = finrank K ↥(L ⊔ C) := hfin_sup.symm
    _ ≤ finrank K ↥P := Submodule.finrank_mono hsup_le
    _ = finrank K ↥W' + finrank K ↥(LinearMap.ker ρ) := hP

/-- Dimension of the preimage `ρ⁻¹(W')` when `W'` lies in the range of `ρ`. -/
theorem finrank_comap_eq (ρ : V →ₗ[K] W) (W' : Submodule K W)
    (hW' : W' ≤ LinearMap.range ρ) :
    finrank K ↥(W'.comap ρ) = finrank K ↥W' + finrank K ↥(LinearMap.ker ρ) := by
  let P : Submodule K V := W'.comap ρ
  have hrank := LinearMap.finrank_range_add_finrank_ker (ρ.comp P.subtype)
  have hrange : LinearMap.range (ρ.comp P.subtype) = W' := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact p.2
    · intro hx
      rcases hW' hx with ⟨v, rfl⟩
      exact ⟨⟨v, hx⟩, rfl⟩
  have hker : LinearMap.ker (ρ.comp P.subtype) = (LinearMap.ker ρ).comap P.subtype := by
    ext x
    constructor <;> intro hx <;> exact hx
  have hfin : finrank K ↥(LinearMap.ker (ρ.comp P.subtype))
      = finrank K ↥(LinearMap.ker ρ) := by
    rw [hker]
    exact Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.SelectionCriterion.finrank_comap_subtype_of_le (fun x hx => by
      show ρ x ∈ W'
      rw [LinearMap.mem_ker.mp hx]
      exact W'.zero_mem)
  rw [hrange, hfin] at hrank
  exact hrank.symm

/-- **Upper endpoint realized**: `L = ρ⁻¹(W')` maps onto `W'` and has dimension
`dim W' + dim ker ρ`. -/
theorem exists_map_eq_finrank_add_ker (ρ : V →ₗ[K] W) (W' : Submodule K W)
    (hW' : W' ≤ LinearMap.range ρ) :
    ∃ L : Submodule K V, L.map ρ = W' ∧
      finrank K ↥L = finrank K ↥W' + finrank K ↥(LinearMap.ker ρ) :=
  ⟨W'.comap ρ, Submodule.map_comap_eq_of_le hW', finrank_comap_eq ρ W' hW'⟩

/-- **Lower endpoint realized**: there is `L` with `L.map ρ = W'` and
`dim L = dim W'` (a section of `ρ` over `W'`). -/
theorem exists_map_eq_finrank (ρ : V →ₗ[K] W) (W' : Submodule K W)
    (hW' : W' ≤ LinearMap.range ρ) :
    ∃ L : Submodule K V, L.map ρ = W' ∧ finrank K ↥L = finrank K ↥W' := by
  classical
  let P : Submodule K V := W'.comap ρ
  let ρP : P →ₗ[K] W' := (ρ.comp P.subtype).codRestrict W' (fun p => p.2)
  have htop : ρP.range = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro w
    rcases hW' w.2 with ⟨v, hv⟩
    exact ⟨⟨v, by show ρ v ∈ W'; rw [hv]; exact w.2⟩, Subtype.ext hv⟩
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective ρP htop
  refine ⟨(LinearMap.range s).map P.subtype, ?_, ?_⟩
  · rw [← LinearMap.range_comp]
    rw [← LinearMap.range_comp]
    have hcomp : ρ.comp (P.subtype.comp s) = W'.subtype := by
      ext p
      change ρ ((s p : P) : V) = (p : W)
      have h1 : ρP (s p) = p := by
        have h := congrArg (fun f => f p) hs
        simpa using h
      have h2 : (ρP (s p) : W) = (p : W) :=
        congrArg (fun x : W' => (x : W)) h1
      have h3 : (ρP (s p) : W) = ρ ((s p : P) : V) := rfl
      rw [← h3]
      exact h2
    rw [hcomp, Submodule.range_subtype]
  · have hinj : Function.Injective s := by
      intro a b hab
      calc a = ρP (s a) := by
            have h := congrArg (fun f => f a) hs
            simpa using h.symm
        _ = ρP (s b) := by rw [hab]
        _ = b := by
            have h := congrArg (fun f => f b) hs
            simpa using h
    have hdim1 : finrank K ↥(LinearMap.range s) = finrank K ↥W' := by
      have hrn := LinearMap.finrank_range_add_finrank_ker s
      have hker : LinearMap.ker s = ⊥ := LinearMap.ker_eq_bot.mpr hinj
      rw [hker] at hrn
      simpa using hrn
    have hdim2 : finrank K ↥((LinearMap.range s).map P.subtype)
        = finrank K ↥(LinearMap.range s) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker
        (P.subtype.comp (LinearMap.range s).subtype)
      have hrange : LinearMap.range (P.subtype.comp (LinearMap.range s).subtype)
          = (LinearMap.range s).map P.subtype := by
        rw [LinearMap.range_comp, Submodule.range_subtype]
      have hker : LinearMap.ker (P.subtype.comp (LinearMap.range s).subtype) = ⊥ := by
        rw [LinearMap.ker_eq_bot]
        intro a b hab
        exact Subtype.ext (Subtype.coe_injective hab)
      rw [hrange, hker] at hrn
      simpa using hrn
    omega

/-- Every intermediate dimension is attained by a submodule of `K`. -/
theorem exists_le_finrank_eq (Ks : Submodule K V) (k : ℕ) (hk : k ≤ finrank K ↥Ks) :
    ∃ K' : Submodule K V, K' ≤ Ks ∧ finrank K ↥K' = k := by
  classical
  let b := Module.finBasis K ↥Ks
  let f : Fin k → V := fun i => (b (Fin.castLE hk i) : V)
  have hb : LinearIndependent K (fun i : Fin k => b (Fin.castLE hk i)) :=
    b.linearIndependent.comp (Fin.castLE hk) (Fin.castLE_injective hk)
  have hf : LinearIndependent K f := by
    simpa [f, Function.comp_def] using hb.map' Ks.subtype (Submodule.ker_subtype Ks)
  refine ⟨Submodule.span K (Set.range f), ?_, ?_⟩
  · rw [Submodule.span_le]
    rintro x ⟨i, rfl⟩
    exact (b (Fin.castLE hk i)).2
  · rw [finrank_span_eq_card hf]
    simp

/-- **All intermediate dimensions are realized**: for every `q` in the order
interval there is `L` with `L.map ρ = W'` and `finrank L = q`. -/
theorem exists_map_eq_finrank_of_le (ρ : V →ₗ[K] W) (W' : Submodule K W)
    (hW' : W' ≤ LinearMap.range ρ) {q : ℕ}
    (h1 : finrank K ↥W' ≤ q)
    (h2 : q ≤ finrank K ↥W' + finrank K ↥(LinearMap.ker ρ)) :
    ∃ L : Submodule K V, L.map ρ = W' ∧ finrank K ↥L = q := by
  classical
  obtain ⟨L0, hL0map, hL0dim⟩ := exists_map_eq_finrank ρ W' hW'
  have hdisj0 : L0 ⊓ LinearMap.ker ρ = ⊥ := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (ρ.comp L0.subtype)
    have hrange : LinearMap.range (ρ.comp L0.subtype) = W' := by
      rw [show LinearMap.range (ρ.comp L0.subtype) = L0.map ρ from by
        ext x
        constructor
        · rintro ⟨l, rfl⟩
          exact Submodule.mem_map.mpr ⟨l, l.2, rfl⟩
        · rintro ⟨l, hl, rfl⟩
          exact ⟨⟨l, hl⟩, rfl⟩, hL0map]
    have hker : LinearMap.ker (ρ.comp L0.subtype)
        = (L0 ⊓ LinearMap.ker ρ).comap L0.subtype := by
      ext x
      constructor
      · intro hx
        exact ⟨x.2, hx⟩
      · intro hx
        exact hx.2
    have hfin : finrank K ↥(LinearMap.ker (ρ.comp L0.subtype))
        = finrank K ↥(L0 ⊓ LinearMap.ker ρ) := by
      rw [hker]
      exact Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.SelectionCriterion.finrank_comap_subtype_of_le inf_le_left
    rw [hrange, hfin] at hrn
    have hzero : finrank K ↥(L0 ⊓ LinearMap.ker ρ) = 0 := by omega
    exact Submodule.finrank_eq_zero.mp hzero
  have hk : q - finrank K ↥W' ≤ finrank K ↥(LinearMap.ker ρ) := by omega
  obtain ⟨K', hK'le, hK'dim⟩ :=
    exists_le_finrank_eq (LinearMap.ker ρ) (q - finrank K ↥W') hk
  refine ⟨L0 ⊔ K', ?_, ?_⟩
  · rw [Submodule.map_sup, hL0map]
    have hbot : K'.map ρ = ⊥ := by
      apply le_antisymm
      · rw [Submodule.map_le_iff_le_comap, Submodule.comap_bot]
        exact hK'le
      · exact bot_le
    rw [hbot]
    simp
  · have hdisj : L0 ⊓ K' = ⊥ := by
      apply le_antisymm _ bot_le
      rintro x ⟨hxL0, hxK'⟩
      have hxker : x ∈ LinearMap.ker ρ := hK'le hxK'
      have : x ∈ L0 ⊓ LinearMap.ker ρ := ⟨hxL0, hxker⟩
      rw [hdisj0] at this
      simpa using this
    have h := Submodule.finrank_sup_add_finrank_inf_eq L0 K'
    rw [hdisj] at h
    have hsum : finrank K ↥(L0 ⊔ K') = finrank K ↥L0 + finrank K ↥K' := by
      simpa using h
    rw [hsum, hL0dim, hK'dim]
    omega

end Q1.Section04_KroneckerDynamicProgramming.Subsection04_DynamicProgrammingAndRowSlot.RowSlotOrder

