import Mathlib

/-!
# Structure of integer interval unions

This file gives the set-theoretic part of the non-row-slot order spectra:
every order spectrum is a finite union of equal-length integer intervals.
The interval endpoints come from the reachable compressed dimensions; their
common length is the window length `L_full` or `L_io`.
-/

namespace Q1.Section04_KroneckerDynamicProgramming.Subsection05_NonRowSlotOrder.OrderSpectrum

open scoped BigOperators

/-- The union of all integer intervals `[base + z, base + z + L]`, `z ∈ Z`. -/
def intervalUnion (base L : ℕ) (Z : Finset ℕ) : Finset ℕ :=
  Z.biUnion fun z => Finset.Icc (base + z) (base + z + L)

@[simp] theorem mem_intervalUnion {base L q : ℕ} {Z : Finset ℕ} :
    q ∈ intervalUnion base L Z ↔
      ∃ z ∈ Z, base + z ≤ q ∧ q ≤ base + z + L := by
  simp [intervalUnion, Finset.mem_biUnion, Finset.mem_Icc]

/-- The interval union is an integer interval. -/
def IsIntervalFinset (S : Finset ℕ) : Prop :=
  ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → a ≤ b →
    ∀ ⦃c⦄, a ≤ c → c ≤ b → c ∈ S

/-- Two elements of `Z` are consecutive in the increasing order of `Z`. -/
def ConsecutiveIn (Z : Finset ℕ) (z z' : ℕ) : Prop :=
  z ∈ Z ∧ z' ∈ Z ∧ z < z' ∧ ∀ t ∈ Z, z < t → t < z' → False

/-- Consecutive elements of a finite set of integer indices are at a gap of at
most `L + 1` exactly when the union of the intervals of length `L + 1` is an
integer interval. -/
theorem intervalUnion_isInterval_iff (base L : ℕ) (Z : Finset ℕ) :
    IsIntervalFinset (intervalUnion base L Z) ↔
      ∀ z z', ConsecutiveIn Z z z' → z' - z ≤ L + 1 := by
  constructor
  · intro hI z z' hcon
    obtain ⟨hz, hz', hlt, hnone⟩ := hcon
    by_contra hgap
    have hgap' : L + 2 ≤ z' - z := by omega
    let c := base + z + L + 1
    have haS : base + z ∈ intervalUnion base L Z := by
      rw [mem_intervalUnion]
      exact ⟨z, hz, le_rfl, by omega⟩
    have hbS : base + z' ∈ intervalUnion base L Z := by
      rw [mem_intervalUnion]
      exact ⟨z', hz', le_rfl, by omega⟩
    have hab : base + z ≤ base + z' := by omega
    have hac : base + z ≤ c := by omega
    have hcb : c ≤ base + z' := by omega
    have hcInterval : c ∈ intervalUnion base L Z :=
      hI haS hbS hab hac hcb
    obtain ⟨t, htZ, hlo, hhi⟩ := (mem_intervalUnion.mp hcInterval)
    by_cases htz : t ≤ z
    · have : base + t + L ≤ base + z + L := by omega
      omega
    · have hzt : z < t := by omega
      by_cases htz' : t < z'
      · exact hnone t htZ hzt htz'
      · have hz'le : z' ≤ t := by omega
        have : base + z' ≤ base + t := by omega
        omega
  · intro hgap a ha b hb hab c hac hcb
    obtain ⟨za, hza, hzalo, hzahi⟩ := (mem_intervalUnion.mp ha)
    obtain ⟨zb, hzb, hzblo, hzbhi⟩ := (mem_intervalUnion.mp hb)
    classical
    let Q := Z.filter fun t => base + t ≤ c
    have hQ : Q.Nonempty := by
      refine ⟨za, Finset.mem_filter.mpr ⟨hza, ?_⟩⟩
      omega
    let t := Q.max' hQ
    have htQ : t ∈ Q := Finset.max'_mem Q hQ
    have htZ : t ∈ Z := (Finset.mem_filter.mp htQ).1
    have htle : base + t ≤ c := (Finset.mem_filter.mp htQ).2
    have hmem : ∃ z ∈ Z, base + z ≤ c ∧ c ≤ base + z + L := by
      by_cases htzb : zb ≤ t
      · refine ⟨t, htZ, htle, ?_⟩
        omega
      · have htzb' : t < zb := by omega
        let R := Z.filter fun u => t < u
        have hR : R.Nonempty := by
          refine ⟨zb, Finset.mem_filter.mpr ⟨hzb, htzb'⟩⟩
        let t' := R.min' hR
        have ht'R : t' ∈ R := Finset.min'_mem R hR
        have ht'Z : t' ∈ Z := (Finset.mem_filter.mp ht'R).1
        have htt' : t < t' := (Finset.mem_filter.mp ht'R).2
        have ht'le : t' ≤ zb := by
          exact Finset.min'_le R zb (Finset.mem_filter.mpr ⟨hzb, htzb'⟩)
        have hcon : ConsecutiveIn Z t t' := by
          refine ⟨htZ, ht'Z, htt', ?_⟩
          intro u hu htu hut'
          have huR : u ∈ R := Finset.mem_filter.mpr ⟨hu, htu⟩
          have hle := Finset.min'_le R u huR
          omega
        have hgap' := hgap t t' hcon
        have hnotQ : t' ∉ Q := by
          intro ht'Q
          have hle : t' ≤ t := Finset.le_max' Q t' ht'Q
          omega
        have hqlt : c < base + t' := by
          have hle' : ¬ base + t' ≤ c := by
            intro hle
            exact hnotQ (Finset.mem_filter.mpr ⟨ht'Z, hle⟩)
          omega
        refine ⟨t, htZ, htle, ?_⟩
        omega
    exact mem_intervalUnion.mpr hmem

/-- Every coordinate interval is an integer interval. -/
theorem isIntervalFinset_Icc (a b : ℕ) : IsIntervalFinset (Finset.Icc a b) := by
  intro x hx y hy hxy z hxz hzy
  simp only [Finset.mem_Icc] at hx hy ⊢
  omega

/-- The union of two integer intervals sharing a point is an integer interval. -/
theorem isIntervalFinset_union_of_shared {C I : Finset ℕ} (hC : IsIntervalFinset C)
    (hI : IsIntervalFinset I) {q : ℕ} (hqC : q ∈ C) (hqI : q ∈ I) :
    IsIntervalFinset (C ∪ I) := by
  intro a ha b hb hab c hac hcb
  rw [Finset.mem_union] at ha hb ⊢
  rcases ha with haC | haI <;> rcases hb with hbC | hbI
  · exact Or.inl (hC haC hbC hab hac hcb)
  · by_cases hcq : c ≤ q
    · exact Or.inl (hC haC hqC (le_trans hac hcq) hac hcq)
    · have hqc : q ≤ c := by omega
      exact Or.inr (hI hqI hbI (le_trans hqc hcb) hqc hcb)
  · by_cases hcq : c ≤ q
    · exact Or.inr (hI haI hqI (le_trans hac hcq) hac hcq)
    · have hqc : q ≤ c := by omega
      exact Or.inl (hC hqC hbC (le_trans hqc hcb) hqc hcb)
  · exact Or.inr (hI haI hbI hab hac hcb)

/-- A maximal continuous integer component of a finite set. -/
def IsMaximalIntervalComponent (S C : Finset ℕ) : Prop :=
  C.Nonempty ∧ C ⊆ S ∧ IsIntervalFinset C ∧
    ∀ D, C ⊆ D → D ⊆ S → IsIntervalFinset D → D = C

/-- Every maximal continuous component of an interval union contains one of
its generating intervals, hence has at least `L + 1` integers. -/
theorem intervalUnion_component_card_ge (base L : ℕ) (Z : Finset ℕ) {C : Finset ℕ}
    (hC : IsMaximalIntervalComponent (intervalUnion base L Z) C) :
    L + 1 ≤ C.card := by
  obtain ⟨hne, hsub, hIC, hmax⟩ := hC
  obtain ⟨q, hq⟩ := hne
  obtain ⟨z, hz, hlo, hhi⟩ := mem_intervalUnion.mp (hsub hq)
  let I := Finset.Icc (base + z) (base + z + L)
  have hqI : q ∈ I := by
    simp only [I, Finset.mem_Icc]
    exact ⟨hlo, hhi⟩
  have hI : IsIntervalFinset I := isIntervalFinset_Icc _ _
  have hI_sub : I ⊆ intervalUnion base L Z := by
    intro x hx
    rw [mem_intervalUnion]
    exact ⟨z, hz, (Finset.mem_Icc.mp hx).1, (Finset.mem_Icc.mp hx).2⟩
  have hunion : IsIntervalFinset (C ∪ I) :=
    isIntervalFinset_union_of_shared hIC hI hq hqI
  have hsubUnion : C ∪ I ⊆ intervalUnion base L Z :=
    Finset.union_subset hsub hI_sub
  have heq : C ∪ I = C := hmax (C ∪ I) Finset.subset_union_left hsubUnion hunion
  have hI_le_C : I ⊆ C := by
    intro x hx
    have hxU : x ∈ C ∪ I := Finset.mem_union.mpr (Or.inr hx)
    rw [heq] at hxU
    exact hxU
  have hcardI : I.card = L + 1 := by
    simp only [I, Nat.card_Icc]
    omega
  calc
    L + 1 = I.card := hcardI.symm
    _ ≤ C.card := Finset.card_le_card hI_le_C

/-- Window length for the full-rank convention. -/
def fullWindowLength (r0 s0 κ : ℕ) : ℕ := κ + s0 - r0

/-- Window length for the output-independent convention. -/
def ioWindowLength (r0 s0 κ c : ℕ) : ℕ := κ + s0 - (r0 + c)

/-- Interval form of the full-rank order spectrum. -/
def fullOrderSpectrum (r0 s0 κ : ℕ) (W : Finset ℕ) : Finset ℕ :=
  intervalUnion r0 (fullWindowLength r0 s0 κ) (W.image fun w => w - s0)

/-- Interval form of the output-independent order spectrum. -/
def ioOrderSpectrum (r0 s0 κ c : ℕ) (W : Finset ℕ) : Finset ℕ :=
  intervalUnion r0 (ioWindowLength r0 s0 κ c) (W.image fun w => w - s0)

lemma add_window_length_eq (r0 s0 κ w : ℕ) (hw : s0 ≤ w) (hκ : r0 ≤ κ + s0) :
    r0 + (w - s0) + fullWindowLength r0 s0 κ = w + κ := by
  simp only [fullWindowLength]
  omega

lemma add_io_window_length_eq (r0 s0 κ c w : ℕ) (hw : s0 ≤ w)
    (hκ : r0 + c ≤ κ + s0) (hc : c ≤ w + κ) :
    r0 + (w - s0) + ioWindowLength r0 s0 κ c = w + κ - c := by
  simp only [ioWindowLength]
  omega

/-- Membership in the interval form of the full-rank spectrum. -/
theorem mem_fullOrderSpectrum_iff {r0 s0 κ q : ℕ} {W : Finset ℕ}
    (hW : ∀ w ∈ W, s0 ≤ w) (hκ : r0 ≤ κ + s0) :
    q ∈ fullOrderSpectrum r0 s0 κ W ↔
      ∃ w ∈ W, r0 + (w - s0) ≤ q ∧ q ≤ w + κ := by
  constructor
  · rintro hmem
    obtain ⟨z, hz, hlo, hhi⟩ := mem_intervalUnion.mp hmem
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    refine ⟨w, hw, hlo, ?_⟩
    have hw' := hW w hw
    have heq := add_window_length_eq r0 s0 κ w hw' hκ
    omega
  · rintro ⟨w, hw, hlo, hhi⟩
    rw [fullOrderSpectrum, mem_intervalUnion]
    refine ⟨w - s0, Finset.mem_image.mpr ⟨w, hw, rfl⟩, hlo, ?_⟩
    have hw' := hW w hw
    have heq := add_window_length_eq r0 s0 κ w hw' hκ
    omega

/-- Membership in the interval form of the output-independent spectrum. -/
theorem mem_ioOrderSpectrum_iff {r0 s0 κ c q : ℕ} {W : Finset ℕ}
    (hW : ∀ w ∈ W, s0 ≤ w) (hκ : r0 + c ≤ κ + s0) (hc : ∀ w ∈ W, c ≤ w + κ) :
    q ∈ ioOrderSpectrum r0 s0 κ c W ↔
      ∃ w ∈ W, r0 + (w - s0) ≤ q ∧ q ≤ w + κ - c := by
  constructor
  · rintro hmem
    obtain ⟨z, hz, hlo, hhi⟩ := mem_intervalUnion.mp hmem
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    refine ⟨w, hw, hlo, ?_⟩
    have hw' := hW w hw
    have hcw := hc w hw
    have heq := add_io_window_length_eq r0 s0 κ c w hw' hκ hcw
    omega
  · rintro ⟨w, hw, hlo, hhi⟩
    rw [ioOrderSpectrum, mem_intervalUnion]
    refine ⟨w - s0, Finset.mem_image.mpr ⟨w, hw, rfl⟩, hlo, ?_⟩
    have hw' := hW w hw
    have hcw := hc w hw
    have heq := add_io_window_length_eq r0 s0 κ c w hw' hκ hcw
    omega

theorem fullOrderSpectrum_component_card_ge {r0 s0 κ : ℕ} {W : Finset ℕ} {C : Finset ℕ}
    (hC : IsMaximalIntervalComponent (fullOrderSpectrum r0 s0 κ W) C) :
    fullWindowLength r0 s0 κ + 1 ≤ C.card := by
  simpa [fullOrderSpectrum] using intervalUnion_component_card_ge r0 (fullWindowLength r0 s0 κ)
    (W.image fun w => w - s0) hC

theorem ioOrderSpectrum_component_card_ge {r0 s0 κ c : ℕ} {W : Finset ℕ} {C : Finset ℕ}
    (hC : IsMaximalIntervalComponent (ioOrderSpectrum r0 s0 κ c W) C) :
    ioWindowLength r0 s0 κ c + 1 ≤ C.card := by
  simpa [ioOrderSpectrum] using intervalUnion_component_card_ge r0 (ioWindowLength r0 s0 κ c)
    (W.image fun w => w - s0) hC

/-- The exact intervals missing between consecutive generating intervals. -/
noncomputable def gapIntervals (base L : ℕ) (Z : Finset ℕ) : Finset ℕ := by
  classical
  exact Z.biUnion fun z =>
    (Z.filter fun z' => ConsecutiveIn Z z z' ∧ L + 1 < z' - z).biUnion fun z' =>
      Finset.Icc (base + z + L + 1) (base + z' - 1)

@[simp] theorem mem_gapIntervals {base L q : ℕ} {Z : Finset ℕ} :
    q ∈ gapIntervals base L Z ↔
      ∃ z ∈ Z, ∃ z' ∈ Z, ConsecutiveIn Z z z' ∧ L + 1 < z' - z ∧
        base + z + L + 1 ≤ q ∧ q ≤ base + z' - 1 := by
  simp only [gapIntervals, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨z, hz, z', ⟨hz', hcon, hgap⟩, hlo, hhi⟩
    exact ⟨z, hz, z', hz', hcon, hgap, hlo, hhi⟩
  · rintro ⟨z, hz, z', hz', hcon, hgap, hlo, hhi⟩
    exact ⟨z, hz, z', ⟨hz', hcon, hgap⟩, hlo, hhi⟩

/-- Inside the hull of a nonempty interval union, the missing integers are
exactly the gaps between consecutive generating intervals. -/
theorem intervalUnion_sdiff_hull_eq_gapIntervals (base L : ℕ) (Z : Finset ℕ)
    (hS : (intervalUnion base L Z).Nonempty) :
    Finset.Icc ((intervalUnion base L Z).min' hS) ((intervalUnion base L Z).max' hS)
        \ intervalUnion base L Z
      = gapIntervals base L Z := by
  classical
  let S := intervalUnion base L Z
  have hZ : Z.Nonempty := by
    obtain ⟨q, hq⟩ := hS
    obtain ⟨z, hz, _⟩ := mem_intervalUnion.mp hq
    exact ⟨z, hz⟩
  ext q
  constructor
  · intro hq
    rw [Finset.mem_sdiff] at hq
    obtain ⟨hqHull, hqS⟩ := hq
    have hqIcc := Finset.mem_Icc.mp hqHull
    let Q := Z.filter fun t => base + t ≤ q
    have hQ : Q.Nonempty := by
      have hminS : (intervalUnion base L Z).min' hS ∈ intervalUnion base L Z :=
        Finset.min'_mem _ hS
      obtain ⟨z0, hz0, hz0lo, _⟩ := mem_intervalUnion.mp hminS
      refine ⟨z0, Finset.mem_filter.mpr ⟨hz0, ?_⟩⟩
      have hminle' : (intervalUnion base L Z).min' hS ≤ q := hqIcc.1
      omega
    let z := Q.max' hQ
    have hzQ : z ∈ Q := Finset.max'_mem Q hQ
    have hzZ : z ∈ Z := (Finset.mem_filter.mp hzQ).1
    have hzle : base + z ≤ q := (Finset.mem_filter.mp hzQ).2
    have hqgt : base + z + L < q := by
      by_contra hnot
      have hle : q ≤ base + z + L := by omega
      exact hqS (by rw [mem_intervalUnion]; exact ⟨z, hzZ, hzle, hle⟩)
    have hzlt : z < Z.max' hZ := by
      by_contra hnot
      have hzmaxLe : z ≤ Z.max' hZ := by
        simpa using Finset.le_max' Z z hzZ
      have hzeq : z = Z.max' hZ := by omega
      have hmaxS : S.max' hS ∈ S := Finset.max'_mem S hS
      obtain ⟨t, ht, _, htHi⟩ := mem_intervalUnion.mp hmaxS
      have htle : t ≤ z := by
        rw [hzeq]
        simpa using Finset.le_max' Z t ht
      have hmaxle : S.max' hS ≤ base + z + L := by omega
      have hqlemax : q ≤ S.max' hS := hqIcc.2
      omega
    let zmax := Z.max' hZ
    let R := Z.filter fun u => z < u
    have hR : R.Nonempty := by
      refine ⟨zmax, Finset.mem_filter.mpr ⟨Finset.max'_mem Z hZ, ?_⟩⟩
      exact hzlt
    let z' := R.min' hR
    have hz'R : z' ∈ R := Finset.min'_mem R hR
    have hz'Z : z' ∈ Z := (Finset.mem_filter.mp hz'R).1
    have hzz' : z < z' := (Finset.mem_filter.mp hz'R).2
    have hcon : ConsecutiveIn Z z z' := by
      refine ⟨hzZ, hz'Z, hzz', ?_⟩
      intro u hu hzu huz'
      have huR : u ∈ R := Finset.mem_filter.mpr ⟨hu, hzu⟩
      have hle := Finset.min'_le R u huR
      omega
    have hnotQ : z' ∉ Q := by
      intro hz'Q
      have hle : z' ≤ z := Finset.le_max' Q z' hz'Q
      omega
    have hqlt : q < base + z' := by
      by_contra hnot
      have hle : base + z' ≤ q := by omega
      exact hnotQ (Finset.mem_filter.mpr ⟨hz'Z, hle⟩)
    have hgap : L + 1 < z' - z := by omega
    rw [mem_gapIntervals]
    refine ⟨z, hzZ, z', hz'Z, hcon, hgap, by omega, by omega⟩
  · intro hq
    rw [Finset.mem_sdiff]
    obtain ⟨z, hz, z', hz', hcon, hgap, hlo, hhi⟩ := mem_gapIntervals.mp hq
    obtain ⟨hzZ, hz'Z, hlt, hnone⟩ := hcon
    have hmemz : base + z ∈ S := by
      rw [mem_intervalUnion]
      exact ⟨z, hz, le_rfl, by omega⟩
    have hmemz' : base + z' ∈ S := by
      rw [mem_intervalUnion]
      exact ⟨z', hz', le_rfl, by omega⟩
    have hminle : S.min' hS ≤ q := by
      have := Finset.min'_le S (base + z) hmemz
      omega
    have hqlemax : q ≤ S.max' hS := by
      have := Finset.le_max' S (base + z') hmemz'
      omega
    refine ⟨Finset.mem_Icc.mpr ⟨hminle, hqlemax⟩, ?_⟩
    intro hqS
    obtain ⟨t, htZ, htlo, hthi⟩ := mem_intervalUnion.mp hqS
    by_cases htz : t ≤ z
    · omega
    · have hzt : z < t := by omega
      by_cases htz' : t < z'
      · exact hnone t htZ hzt htz'
      · omega

theorem fullOrderSpectrum_isInterval_iff {r0 s0 κ : ℕ} {W : Finset ℕ} :
    IsIntervalFinset (fullOrderSpectrum r0 s0 κ W) ↔
      ∀ z z', ConsecutiveIn (W.image fun w => w - s0) z z' →
        z' - z ≤ fullWindowLength r0 s0 κ + 1 := by
  simpa [fullOrderSpectrum] using
    intervalUnion_isInterval_iff r0 (fullWindowLength r0 s0 κ) (W.image fun w => w - s0)

theorem ioOrderSpectrum_isInterval_iff {r0 s0 κ c : ℕ} {W : Finset ℕ} :
    IsIntervalFinset (ioOrderSpectrum r0 s0 κ c W) ↔
      ∀ z z', ConsecutiveIn (W.image fun w => w - s0) z z' →
        z' - z ≤ ioWindowLength r0 s0 κ c + 1 := by
  simpa [ioOrderSpectrum] using
    intervalUnion_isInterval_iff r0 (ioWindowLength r0 s0 κ c) (W.image fun w => w - s0)

theorem fullOrderSpectrum_missing_eq_gapIntervals {r0 s0 κ : ℕ} {W : Finset ℕ}
    (hS : (fullOrderSpectrum r0 s0 κ W).Nonempty) :
    Finset.Icc ((fullOrderSpectrum r0 s0 κ W).min' hS)
        ((fullOrderSpectrum r0 s0 κ W).max' hS)
        \ fullOrderSpectrum r0 s0 κ W
      = gapIntervals r0 (fullWindowLength r0 s0 κ) (W.image fun w => w - s0) := by
  simpa [fullOrderSpectrum] using
    intervalUnion_sdiff_hull_eq_gapIntervals r0 (fullWindowLength r0 s0 κ)
      (W.image fun w => w - s0) hS

theorem ioOrderSpectrum_missing_eq_gapIntervals {r0 s0 κ c : ℕ} {W : Finset ℕ}
    (hS : (ioOrderSpectrum r0 s0 κ c W).Nonempty) :
    Finset.Icc ((ioOrderSpectrum r0 s0 κ c W).min' hS)
        ((ioOrderSpectrum r0 s0 κ c W).max' hS)
        \ ioOrderSpectrum r0 s0 κ c W
      = gapIntervals r0 (ioWindowLength r0 s0 κ c) (W.image fun w => w - s0) := by
  simpa [ioOrderSpectrum] using
    intervalUnion_sdiff_hull_eq_gapIntervals r0 (ioWindowLength r0 s0 κ c)
      (W.image fun w => w - s0) hS

end Q1.Section04_KroneckerDynamicProgramming.Subsection05_NonRowSlotOrder.OrderSpectrum
