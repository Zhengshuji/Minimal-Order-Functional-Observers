import Mathlib

/-!
# Exceptional-point interface: independence survives quotienting by `S(B)`

If the union of a family `u` spanning `U` and a family `s` is linearly
independent, then the images of `s` in `V / U` are linearly independent.  In the
fixed-type sufficiency proof this encodes: the B-part and the pointwise
representatives are independent, both B-parts span the same `S(B)`, hence the
remaining representatives stay independent modulo `S(B)`.
-/

namespace Q1.Section06_Kronecker.Subsection02_Combinatorics.ColumnSelection

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Independence modulo `U` from independence of `u ∪ s`, where `u` spans `U`. -/
theorem linearIndependent_map_mkQ {ι κ : Type*} [Fintype ι] [Fintype κ]
    {u : ι → V} {s : κ → V} {U : Submodule K V}
    (hU : U = Submodule.span K (Set.range u))
    (h : LinearIndependent K (Sum.elim u s)) :
    LinearIndependent K (fun j => U.mkQ (s j)) := by
  have hsum := linearIndependent_sum.mp h
  have hs : LinearIndependent K s := by
    simpa [Sum.elim] using hsum.2.1
  have hd : Disjoint (Submodule.span K (Set.range u)) (Submodule.span K (Set.range s)) := by
    simpa [Sum.elim] using hsum.2.2
  have hsd : Disjoint (Submodule.span K (Set.range s)) (LinearMap.ker U.mkQ) := by
    rw [Submodule.ker_mkQ, hU]
    exact hd.symm
  exact hs.map (f := U.mkQ) hsd

/-- Finite polynomial avoidance over a product of infinite subsets. The
polynomials may have coefficients in a larger field than the search values. -/
theorem exists_avoiding_polynomials {σ J : Type*} [Fintype J]
    (S : σ → Set K) (hS : ∀ i, (S i).Infinite) (P : J → MvPolynomial σ K)
    (hP : ∀ j, P j ≠ 0) :
    ∃ x ∈ Set.pi Set.univ S, ∀ j, MvPolynomial.eval x (P j) ≠ 0 := by
  classical
  let p := ∏ j, P j
  have hp : p ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hP j)
  have hex : ∃ x ∈ Set.pi Set.univ S, MvPolynomial.eval x p ≠ 0 := by
    by_contra! h
    apply hp
    exact MvPolynomial.funext_set S hS (fun x hx => by simpa using h x hx)
  obtain ⟨x, hx, hxP⟩ := hex
  refine ⟨x, hx, fun j hj => hxP ?_⟩
  change MvPolynomial.eval x (∏ j, P j) = 0
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) hj

/-- Rational points avoid a finite family of nonzero polynomials even when
the coefficients belong to an extension field of characteristic zero. -/
theorem exists_rational_avoiding_polynomials [CharZero K] {σ J : Type*}
    [Fintype J] (P : J → MvPolynomial σ K) (hP : ∀ j, P j ≠ 0) :
    ∃ x : σ → ℚ, ∀ j, MvPolynomial.eval (fun i => algebraMap ℚ K (x i)) (P j) ≠ 0 := by
  let S : σ → Set K := fun _ => Set.range (algebraMap ℚ K)
  obtain ⟨y, hy, hp⟩ := exists_avoiding_polynomials S
    (fun _ => Set.infinite_range_of_injective (algebraMap ℚ K).injective) P hP
  choose x hx using fun i => hy i (Set.mem_univ i)
  have he : (fun i => algebraMap ℚ K (x i)) = y := funext hx
  exact ⟨x, by simpa only [he] using hp⟩

/-- The last step of simultaneous column selection: once the bad parameters
are covered by finitely many polynomial zero sets, choose one rational
parameter that works at every frequency. -/
theorem global_independence_of_bad_cover [CharZero K] {σ J X ι : Type*} [Fintype J]
    (columns : (σ → ℚ) → X → ι → V) (P : J → MvPolynomial σ K)
    (hP : ∀ j, P j ≠ 0)
    (hbad : ∀ t x, ¬ LinearIndependent K (columns t x) →
      ∃ j, MvPolynomial.eval (fun i => algebraMap ℚ K (t i)) (P j) = 0) :
    ∃ t, ∀ x, LinearIndependent K (columns t x) := by
  obtain ⟨t, ht⟩ := exists_rational_avoiding_polynomials P hP
  refine ⟨t, fun x => ?_⟩
  by_contra h
  obtain ⟨j, hj⟩ := hbad t x h
  exact ht j hj

end Q1.Section06_Kronecker.Subsection02_Combinatorics.ColumnSelection

