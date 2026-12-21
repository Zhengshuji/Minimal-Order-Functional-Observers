import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Polynomial.BigOperators

namespace Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.SaturationDegree

/-- The contribution of one nonzero Smith invariant to the rank after
reduction modulo a polynomial it divides. -/
theorem finrank_mul_range_mod {K : Type*} [Field K] {s d : Polynomial K}
    (hd : d ≠ 0) (hs : s ∣ d) :
    Module.finrank K (LinearMap.mulLeft K (AdjoinRoot.mk d s)).range =
      d.natDegree - s.natDegree := by
  classical
  let _ : Module.Finite K (AdjoinRoot d) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasisAux hd)
  have hideal : Ideal.span {d} ≤ Ideal.span {s} :=
    Ideal.span_singleton_le_span_singleton.mpr hs
  let f : AdjoinRoot d →ₐ[K] AdjoinRoot s := Ideal.Quotient.factorₐ K hideal
  let m : AdjoinRoot d →ₗ[K] AdjoinRoot d := LinearMap.mulLeft K (AdjoinRoot.mk d s)
  have hmk (p : Polynomial K) : f (AdjoinRoot.mk d p) = AdjoinRoot.mk s p := rfl
  have hsurj : Function.Surjective f := Ideal.Quotient.factor_surjective hideal
  have hker : LinearMap.ker f.toLinearMap = m.range := by
    ext x
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
    change f (AdjoinRoot.mk d p) = 0 ↔ ∃ y, m y = AdjoinRoot.mk d p
    rw [hmk, AdjoinRoot.mk_eq_zero]
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨AdjoinRoot.mk d q, (map_mul (AdjoinRoot.mk d) s q).symm⟩
    · rintro ⟨y, hy⟩
      have hf := congrArg f hy
      change f (AdjoinRoot.mk d s * y) = f (AdjoinRoot.mk d p) at hf
      rw [map_mul, hmk, hmk, AdjoinRoot.mk_eq_zero.mpr (dvd_refl s), zero_mul] at hf
      exact AdjoinRoot.mk_eq_zero.mp hf.symm
  have htop : LinearMap.range f.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have h := LinearMap.finrank_range_add_finrank_ker f.toLinearMap
  rw [htop, hker, finrank_top] at h
  change Module.finrank K (Polynomial K ⧸ Ideal.span {s}) + Module.finrank K m.range =
    Module.finrank K (Polynomial K ⧸ Ideal.span {d}) at h
  rw [finrank_quotient_span_eq_natDegree, finrank_quotient_span_eq_natDegree] at h
  change Module.finrank K m.range = d.natDegree - s.natDegree
  omega

/-- Rank of the diagonal part after reducing a Smith form modulo `d`. -/
theorem finrank_diagonal_range_mod {K ι : Type*} [Field K] [Fintype ι]
    {d : Polynomial K} (hd : d ≠ 0) (s : ι → Polynomial K) (hs : ∀ i, s i ∣ d) :
    Module.finrank K (LinearMap.piMap (fun i => LinearMap.mulLeft K (AdjoinRoot.mk d (s i)))).range =
      Fintype.card ι * d.natDegree - (∏ i, s i).natDegree := by
  classical
  let _ : Module.Finite K (AdjoinRoot d) := Module.Finite.of_basis (AdjoinRoot.powerBasisAux hd)
  let m := fun i => LinearMap.mulLeft K (AdjoinRoot.mk d (s i))
  let f := LinearMap.piMap m
  let e : f.range ≃ₗ[K] (∀ i, (m i).range) :=
    { toFun := fun v i => ⟨v.val i, by
        obtain ⟨u, hu⟩ := v.property
        exact ⟨u i, congrFun hu i⟩⟩
      invFun := fun v => ⟨fun i => (v i).val, by
        choose u hu using fun i => (v i).property
        exact ⟨u, funext hu⟩⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => funext fun _ => Subtype.ext rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hle (i : ι) := Polynomial.natDegree_le_of_dvd (hs i) hd
  have hne (i : ι) : s i ≠ 0 := fun h => hd (by simpa [h] using hs i)
  change Module.finrank K f.range = _
  calc
    _ = ∑ i, Module.finrank K (m i).range := e.finrank_eq.trans (Module.finrank_pi_fintype K)
    _ = ∑ i, (d.natDegree - (s i).natDegree) := Finset.sum_congr rfl
      (fun i _ => finrank_mul_range_mod hd (hs i))
    _ = _ := by
      rw [Finset.sum_tsub_distrib (hfg := fun i _ => hle i),
        Polynomial.natDegree_prod _ _ (fun i _ => hne i)]
      simp

/-- Invertible domain and codomain changes preserve the rank in the base
field, including when coming from operations over the polynomial quotient. -/
theorem finrank_range_equiv_comp {K U V U' V' : Type*} [Field K]
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup U'] [AddCommGroup V']
    [Module K U] [Module K V] [Module K U'] [Module K V']
    (f : U →ₗ[K] V) (input : U' ≃ₗ[K] U) (output : V ≃ₗ[K] V') :
    Module.finrank K (output.toLinearMap.comp (f.comp input.toLinearMap)).range =
      Module.finrank K f.range := by
  rw [LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top f
    (LinearMap.range_eq_top.mpr input.surjective)]
  exact output.finrank_map_eq f.range

/-- Rank of a diagonal local Smith form modulo `X^N`. -/
theorem finrank_diagonal_X_pow_range_mod {K : Type*} [Field K] {g N : ℕ}
    (ν : Fin g → ℕ) (hν : ∀ i, ν i ≤ N) :
    Module.finrank K
      (LinearMap.piMap (fun i : Fin g =>
        LinearMap.mulLeft K
          (AdjoinRoot.mk ((Polynomial.X : Polynomial K) ^ N)
            ((Polynomial.X : Polynomial K) ^ (ν i))))).range =
      g * N - ∑ i : Fin g, ν i := by
  classical
  let d : Polynomial K := Polynomial.X ^ N
  let s : Fin g → Polynomial K := fun i => Polynomial.X ^ (ν i)
  have hd : d ≠ 0 := pow_ne_zero N Polynomial.X_ne_zero
  have hs : ∀ i, s i ∣ d := fun i => pow_dvd_pow Polynomial.X (hν i)
  have h := finrank_diagonal_range_mod (K := K) (d := d) hd s hs
  have hprod : (∏ i : Fin g, s i).natDegree = ∑ i : Fin g, ν i := by
    rw [Polynomial.natDegree_prod]
    · simp [s]
    · intro i _
      exact pow_ne_zero _ Polynomial.X_ne_zero
  simpa [d, s, hprod, Fintype.card_fin] using h

/-- Claim 3.10 in the diagonal local Smith model: for vanishing orders `ν i`
bounded by `D₀`, truncating at `N = g D₀ + 1` gives
`v = g N - rank`. -/
theorem infinityTruncation_diagonal {K : Type*} [Field K] {g D0 : ℕ}
    (ν : Fin g → ℕ) (hD : ∀ i, ν i ≤ D0) :
    Module.finrank K
      (LinearMap.piMap (fun i : Fin g =>
        LinearMap.mulLeft K
          (AdjoinRoot.mk ((Polynomial.X : Polynomial K) ^ (g * D0 + 1))
            ((Polynomial.X : Polynomial K) ^ (ν i))))).range =
      g * (g * D0 + 1) - ∑ i : Fin g, ν i := by
  classical
  have hν : ∀ i, ν i ≤ g * D0 + 1 := by
    intro i
    by_cases hg : g = 0
    · subst g
      exact Fin.elim0 i
    · have hgpos : 0 < g := Nat.pos_of_ne_zero hg
      have hg1 : 1 ≤ g := Nat.succ_le_of_lt hgpos
      have hD0le : D0 ≤ g * D0 := by
        simpa using Nat.mul_le_mul_right D0 hg1
      exact Nat.le_trans (hD i) (Nat.le_trans hD0le (Nat.le_succ (g * D0)))
  simpa using finrank_diagonal_X_pow_range_mod (K := K) (g := g) (N := g * D0 + 1) ν hν

end Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.SaturationDegree
