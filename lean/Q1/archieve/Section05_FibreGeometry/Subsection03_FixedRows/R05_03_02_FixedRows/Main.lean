import Mathlib

/-! 05.03.02 的证明起点。剩余步骤见同目录 TODO_LEAN.md。 -/

open Polynomial

namespace Q1.Section05_FibreGeometry.Subsection03_FixedRows.FixedRows050302

def fixedIncidence {m d : ℕ} (P : ℂ → Matrix (Fin m) (Fin d) ℂ) :
    Set (ℂ × (Fin d → ℂ)) := {p | p.2 ≠ 0 ∧ (P p.1).mulVec p.2 = 0}


/-- 非零多项式的首一因子只有有限个（任意域）。这是“下降到常数”步骤的有限性输入。 -/
theorem finite_monic_divisors {K : Type*} [Field K] {f : K[X]} (hf : f ≠ 0) :
    {g : K[X] | g.Monic ∧ g ∣ f}.Finite := by
  classical
  let T : Finset K[X] :=
    (UniqueFactorizationMonoid.normalizedFactors f).powerset.toFinset.image
      (fun s => s.prod)
  have hfin : (T : Set K[X]).Finite := T.finite_toSet
  refine hfin.subset ?_
  rintro g ⟨hmonic, hdiv⟩
  have hg0 : g ≠ 0 := hmonic.ne_zero
  have hle : UniqueFactorizationMonoid.normalizedFactors g ≤
      UniqueFactorizationMonoid.normalizedFactors f :=
    (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hg0 hf).mp hdiv
  refine Finset.mem_image.mpr ⟨UniqueFactorizationMonoid.normalizedFactors g, ?_, ?_⟩
  · simp [Multiset.mem_powerset, hle]
  · simpa [hmonic.leadingCoeff] using
      (Polynomial.leadingCoeff_mul_prod_normalizedFactors g)


/-- 不可约空间不能被有限个真闭集覆盖。 -/
theorem exists_not_mem_finite_closed {X : Type*} [TopologicalSpace X] [IrreducibleSpace X]
    {ι : Type*} [Fintype ι] (F : ι → Set X)
    (hclosed : ∀ i, IsClosed (F i)) (hproper : ∀ i, F i ≠ Set.univ) :
    ∃ x : X, ∀ i, x ∉ F i := by
  classical
  by_contra h
  push_neg at h
  let t : Finset (Set X) := Finset.univ.image F
  have htclosed : ∀ z ∈ t, IsClosed z := by
    intro z hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
    exact hclosed i
  have hcover : (Set.univ : Set X) ⊆ ⋃₀ (t : Set (Set X)) := by
    intro x _
    obtain ⟨i, hi⟩ := h x
    exact Set.mem_sUnion.mpr ⟨F i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, hi⟩
  obtain ⟨z, hz, hsub⟩ :=
    (isIrreducible_iff_sUnion_isClosed.mp (IrreducibleSpace.isIrreducible_univ X)) t htclosed hcover
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
  exact hproper i (Set.eq_univ_of_univ_subset hsub)

end Q1.Section05_FibreGeometry.Subsection03_FixedRows.FixedRows050302
