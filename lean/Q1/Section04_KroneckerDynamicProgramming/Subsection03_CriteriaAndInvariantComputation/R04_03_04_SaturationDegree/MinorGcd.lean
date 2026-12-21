import Mathlib
import Q1.Tools.LinearAlgebra.MinorRank

/-!
# Maximal minors, their gcd, and the infinity vanishing order

For a polynomial matrix `M` and an integer `g`, this file records the gcd of
all `g`-order minors of `M` and the order of vanishing at zero of that gcd.
These are the algebraic interfaces for the `g`-th determinantal divisor of
04.03.04 Definition 3.6 and the infinity vanishing order of Definition 3.7.
The identification with the Smith invariant factors is left for the later
Smith-form development.

The gcd is implemented as a list fold using `EuclideanDomain.gcd` on
`K[X]`.  This keeps the construction independent of normalized gcd monoids
while retaining the divisor and vanishing-order interfaces.
-/

namespace Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.SaturationDegree

open Matrix Polynomial

/-- Fold a list of polynomials by the Euclidean gcd. -/
noncomputable def gcdList {K : Type*} [Field K] [DecidableEq K] :
    List (Polynomial K) → Polynomial K
  | [] => 0
  | a :: l => EuclideanDomain.gcd a (gcdList l)

theorem gcdList_dvd {K : Type*} [Field K] [DecidableEq K]
    (l : List (Polynomial K)) {x : Polynomial K} (hx : x ∈ l) :
    gcdList l ∣ x := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
      change EuclideanDomain.gcd a (gcdList l) ∣ x
      rcases List.mem_cons.mp hx with hxa | hmem
      · rw [hxa]
        exact EuclideanDomain.gcd_dvd_left a (gcdList l)
      · exact (EuclideanDomain.gcd_dvd_right a (gcdList l)).trans (ih hmem)

theorem gcdList_ne_zero_of_mem_ne_zero {K : Type*} [Field K] [DecidableEq K]
    (l : List (Polynomial K)) {x : Polynomial K} (hx : x ∈ l) (hx0 : x ≠ 0) :
    gcdList l ≠ 0 := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
      change EuclideanDomain.gcd a (gcdList l) ≠ 0
      rcases List.mem_cons.mp hx with hxa | hmem
      · rw [hxa] at hx0
        intro hzero
        exact hx0 (EuclideanDomain.gcd_eq_zero_iff.mp hzero).1
      · intro hzero
        exact ih hmem (EuclideanDomain.gcd_eq_zero_iff.mp hzero).2

theorem gcdList_dvd_of_forall_dvd {K : Type*} [Field K] [DecidableEq K]
    (l : List (Polynomial K)) {a : Polynomial K} (h : ∀ x ∈ l, a ∣ x) :
    a ∣ gcdList l := by
  induction l with
  | nil => simp [gcdList]
  | cons x l ih =>
      change a ∣ EuclideanDomain.gcd x (gcdList l)
      exact EuclideanDomain.dvd_gcd (h x (List.mem_cons_self))
        (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem gcdList_eq_zero_of_forall {K : Type*} [Field K] [DecidableEq K]
    (l : List (Polynomial K)) (h : ∀ x ∈ l, x = 0) : gcdList l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      change EuclideanDomain.gcd a (gcdList l) = 0
      have ha : a = 0 := h a (List.mem_cons_self)
      have htail : ∀ x ∈ l, x = 0 := fun x hx => h x (List.mem_cons_of_mem _ hx)
      rw [ha, ih htail]
      exact EuclideanDomain.gcd_eq_zero_iff.mpr ⟨rfl, rfl⟩

/-- The list of all `g`-order minors, indexed by pairs of row and column maps. -/
noncomputable def minorValues {K : Type*} [Field K] [DecidableEq K]
    {rows cols : ℕ} (g : ℕ) (M : Matrix (Fin rows) (Fin cols) (Polynomial K)) :
    List (Polynomial K) :=
  ((Finset.univ : Finset ((Fin g → Fin rows) × (Fin g → Fin cols))).toList).map
    (fun p => (M.submatrix p.1 p.2).det)

/-- The `g`-th determinantal divisor: the gcd of all `g × g` minors. -/
noncomputable def maxMinorGcd {K : Type*} [Field K] [DecidableEq K] {rows cols : ℕ}
    (g : ℕ) (M : Matrix (Fin rows) (Fin cols) (Polynomial K)) : Polynomial K :=
  gcdList (minorValues g M)

/-- Every `g × g` minor is divisible by the gcd. -/
theorem maxMinorGcd_dvd {K : Type*} [Field K] [DecidableEq K] {rows cols g : ℕ}
    (M : Matrix (Fin rows) (Fin cols) (Polynomial K))
    (ρ : Fin g → Fin rows) (κ : Fin g → Fin cols) :
    maxMinorGcd g M ∣ (M.submatrix ρ κ).det := by
  have hmem : (ρ, κ) ∈
      (Finset.univ : Finset ((Fin g → Fin rows) × (Fin g → Fin cols))).toList := by
    rw [Finset.mem_toList]
    exact Finset.mem_univ _
  have hmem2 : (M.submatrix ρ κ).det ∈ minorValues g M := by
    unfold minorValues
    exact List.mem_map.mpr ⟨(ρ, κ), hmem, rfl⟩
  exact gcdList_dvd (minorValues g M) hmem2

/-- Determinantal divisors form a divisibility chain. -/
theorem maxMinorGcd_dvd_succ {K : Type*} [Field K] [DecidableEq K]
    {rows cols : ℕ} (M : Matrix (Fin rows) (Fin cols) (Polynomial K)) (i : ℕ) :
    maxMinorGcd i M ∣ maxMinorGcd (i + 1) M := by
  classical
  have hforall : ∀ x ∈ minorValues (i + 1) M, maxMinorGcd i M ∣ x := by
    intro x hx
    unfold minorValues at hx
    rcases List.mem_map.mp hx with ⟨⟨ρ, κ⟩, _, rfl⟩
    let A : Matrix (Fin (i + 1)) (Fin (i + 1)) (Polynomial K) := M.submatrix ρ κ
    change maxMinorGcd i M ∣ A.det
    rw [Matrix.det_succ_row A 0]
    apply Finset.dvd_sum
    intro j _
    have hminor : maxMinorGcd i M ∣
        (A.submatrix Fin.succ j.succAbove).det := by
      have hsub : A.submatrix Fin.succ j.succAbove =
          M.submatrix (fun t : Fin i => ρ (Fin.succ t))
            (fun t : Fin i => κ (j.succAbove t)) := by
        simp [A, Matrix.submatrix_submatrix]
        rfl
      rw [hsub]
      exact maxMinorGcd_dvd M (fun t : Fin i => ρ (Fin.succ t))
        (fun t : Fin i => κ (j.succAbove t))
    have hprod : maxMinorGcd i M ∣
        A 0 j * (A.submatrix Fin.succ j.succAbove).det :=
      dvd_mul_of_dvd_right hminor (A 0 j)
    simpa [mul_assoc] using
      dvd_mul_of_dvd_right hprod ((-1 : Polynomial K) ^
        ((0 : Fin (i + 1)) + j : ℕ))
  exact gcdList_dvd_of_forall_dvd (minorValues (i + 1) M) hforall

/-- The gcd is nonzero as soon as one `g × g` minor is nonzero. -/
theorem maxMinorGcd_ne_zero_of_det_ne_zero {K : Type*} [Field K] [DecidableEq K]
    {rows cols g : ℕ} (M : Matrix (Fin rows) (Fin cols) (Polynomial K))
    (ρ : Fin g → Fin rows) (κ : Fin g → Fin cols)
    (h : (M.submatrix ρ κ).det ≠ 0) :
    maxMinorGcd g M ≠ 0 := by
  have hmem : (ρ, κ) ∈
      (Finset.univ : Finset ((Fin g → Fin rows) × (Fin g → Fin cols))).toList := by
    rw [Finset.mem_toList]
    exact Finset.mem_univ _
  have hmem2 : (M.submatrix ρ κ).det ∈ minorValues g M := by
    unfold minorValues
    exact List.mem_map.mpr ⟨(ρ, κ), hmem, rfl⟩
  exact gcdList_ne_zero_of_mem_ne_zero (minorValues g M) hmem2 h

/-- The gcd is zero exactly when every `g × g` minor vanishes. -/
theorem maxMinorGcd_eq_zero_iff {K : Type*} [Field K] [DecidableEq K]
    {rows cols g : ℕ} (M : Matrix (Fin rows) (Fin cols) (Polynomial K)) :
    maxMinorGcd g M = 0 ↔
      ∀ (ρ : Fin g → Fin rows) (κ : Fin g → Fin cols),
        (M.submatrix ρ κ).det = 0 := by
  constructor
  · intro hzero ρ κ
    have hdvd := maxMinorGcd_dvd (K := K) (g := g) M ρ κ
    rw [hzero] at hdvd
    exact zero_dvd_iff.mp hdvd
  · intro h
    unfold maxMinorGcd
    apply gcdList_eq_zero_of_forall
    intro x hx
    unfold minorValues at hx
    rcases List.mem_map.mp hx with ⟨p, _, rfl⟩
    exact h p.1 p.2

/-- The empty determinantal divisor is `1`. -/
theorem maxMinorGcd_zero_eq_one {K : Type*} [Field K] [DecidableEq K]
    {rows cols : ℕ} (M : Matrix (Fin rows) (Fin cols) (Polynomial K)) :
    maxMinorGcd 0 M = 1 := by
  classical
  have hlist : minorValues (K := K) 0 M = [1] := by
    unfold minorValues
    have huniv :
        (Finset.univ : Finset ((Fin 0 → Fin rows) × (Fin 0 → Fin cols))) =
          {default} := (Finset.singleton_eq_univ default).symm
    rw [huniv, Finset.toList_singleton]
    simp [Matrix.det_fin_zero]
  rw [maxMinorGcd, hlist]
  change EuclideanDomain.gcd 1 (gcdList []) = 1
  rw [EuclideanDomain.gcd_one_left]

/-- An entrywise degree bound bounds the degree of every `g × g` minor. -/
theorem natDegree_det_submatrix_le {K : Type*} [Field K] [DecidableEq K]
    {rows cols : ℕ} (M : Matrix (Fin rows) (Fin cols) (Polynomial K))
    {D : ℕ} (hD : ∀ i j, (M i j).natDegree ≤ D) :
    ∀ (g : ℕ) (ρ : Fin g → Fin rows) (κ : Fin g → Fin cols),
      (M.submatrix ρ κ).det.natDegree ≤ g * D := by
  intro g
  induction g with
  | zero =>
      intro ρ κ
      simp [Matrix.det_fin_zero]
  | succ g ih =>
      intro ρ κ
      let A : Matrix (Fin (g + 1)) (Fin (g + 1)) (Polynomial K) := M.submatrix ρ κ
      change A.det.natDegree ≤ (g + 1) * D
      rw [Matrix.det_succ_row A 0]
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro j _
      have hminor : (A.submatrix Fin.succ j.succAbove).det.natDegree ≤ g * D := by
        have hsub : A.submatrix Fin.succ j.succAbove =
            M.submatrix (fun t : Fin g => ρ (Fin.succ t))
              (fun t : Fin g => κ (j.succAbove t)) := by
          simp [A, Matrix.submatrix_submatrix]
          rfl
        rw [hsub]
        exact ih _ _
      have hentry : (A 0 j).natDegree ≤ D := by
        simpa [A] using hD (ρ 0) (κ j)
      have hsign :
          ((-1 : Polynomial K) ^ ((0 : Fin (g + 1)) + j : ℕ)).natDegree = 0 := by
        rw [show (-1 : Polynomial K) = Polynomial.C (-1) by simp, ← Polynomial.C_pow]
        simp
      have h1 :
          (((-1 : Polynomial K) ^ ((0 : Fin (g + 1)) + j : ℕ)) * A 0 j).natDegree ≤ D := by
        calc
          _ ≤ ((-1 : Polynomial K) ^ ((0 : Fin (g + 1)) + j : ℕ)).natDegree +
                (A 0 j).natDegree := Polynomial.natDegree_mul_le
          _ ≤ 0 + D := by
            rw [hsign]
            simpa using hentry
          _ = D := by rw [zero_add]
      calc
        (((-1 : Polynomial K) ^ ((0 : Fin (g + 1)) + j : ℕ)) * A 0 j *
            (A.submatrix Fin.succ j.succAbove).det).natDegree
            ≤ (((-1 : Polynomial K) ^ ((0 : Fin (g + 1)) + j : ℕ)) * A 0 j).natDegree +
                (A.submatrix Fin.succ j.succAbove).det.natDegree :=
              Polynomial.natDegree_mul_le
        _ ≤ D + g * D := add_le_add h1 hminor
        _ ≤ (g + 1) * D := by
              rw [Nat.succ_mul]
              omega

/-- If a determinantal divisor is nonzero, its degree is bounded by `g * D`
when every entry has degree at most `D`. -/
theorem maxMinorGcd_natDegree_le {K : Type*} [Field K] [DecidableEq K]
    {rows cols g D : ℕ} (M : Matrix (Fin rows) (Fin cols) (Polynomial K))
    (hD : ∀ i j, (M i j).natDegree ≤ D) (hg : maxMinorGcd g M ≠ 0) :
    (maxMinorGcd g M).natDegree ≤ g * D := by
  classical
  have hex : ∃ (ρ : Fin g → Fin rows) (κ : Fin g → Fin cols),
      (M.submatrix ρ κ).det ≠ 0 := by
    by_contra h
    push Not at h
    exact hg ((maxMinorGcd_eq_zero_iff M).mpr h)
  obtain ⟨ρ, κ, hdet⟩ := hex
  exact (Polynomial.natDegree_le_of_dvd (maxMinorGcd_dvd M ρ κ) hdet).trans
    (natDegree_det_submatrix_le M hD g ρ κ)

/-- Smith invariant factors defined from determinantal divisors:
`sᵢ = Δᵢ / Δᵢ₋₁`, with `s₀ = 0` and the convention that the factor is
zero when the previous determinantal divisor vanishes. -/
noncomputable def smithInvariant {K : Type*} [Field K] [DecidableEq K]
    {rows cols : ℕ} (i : ℕ)
    (M : Matrix (Fin rows) (Fin cols) (Polynomial K)) : Polynomial K :=
  match i with
  | 0 => 0
  | j + 1 =>
      if h : maxMinorGcd j M ≠ 0 then
        Classical.choose (maxMinorGcd_dvd_succ M j)
      else 0

/-- The defining relation `Δᵢ * sᵢ₊₁ = Δᵢ₊₁` when `Δᵢ` is nonzero. -/
theorem maxMinorGcd_mul_smithInvariant {K : Type*} [Field K] [DecidableEq K]
    {rows cols i : ℕ} (M : Matrix (Fin rows) (Fin cols) (Polynomial K))
    (h : maxMinorGcd i M ≠ 0) :
    maxMinorGcd i M * smithInvariant (i + 1) M = maxMinorGcd (i + 1) M := by
  classical
  simp only [smithInvariant]
  rw [dif_pos h]
  exact (Classical.choose_spec (maxMinorGcd_dvd_succ M i)).symm

/-- Claim 3.8 in determinantal-divisor form: the `j`-th Smith invariant has
degree at most `j D` when every entry has degree at most `D`. -/
theorem smithInvariant_natDegree_le {K : Type*} [Field K] [DecidableEq K]
    {rows cols D j : ℕ} (M : Matrix (Fin rows) (Fin cols) (Polynomial K))
    (hD : ∀ i j, (M i j).natDegree ≤ D) :
    (smithInvariant j M).natDegree ≤ j * D := by
  classical
  cases j with
  | zero => simp [smithInvariant]
  | succ i =>
      by_cases hprev : maxMinorGcd i M = 0
      · simp [smithInvariant, hprev]
      · have hrel := maxMinorGcd_mul_smithInvariant (i := i) M hprev
        by_cases hnext : maxMinorGcd (i + 1) M = 0
        · have hs0 : smithInvariant (i + 1) M = 0 := by
            have h0 : maxMinorGcd i M * smithInvariant (i + 1) M = 0 := by
              rw [hrel, hnext]
            rcases mul_eq_zero.mp h0 with hleft | hright
            · exact (hprev hleft).elim
            · exact hright
          rw [hs0]
          simp
        · have hsne : smithInvariant (i + 1) M ≠ 0 := by
            intro hs0
            rw [hs0, mul_zero] at hrel
            exact hnext hrel.symm
          have hdegrel :
              (maxMinorGcd i M).natDegree + (smithInvariant (i + 1) M).natDegree =
                (maxMinorGcd (i + 1) M).natDegree := by
            have := congrArg Polynomial.natDegree hrel
            simpa [Polynomial.natDegree_mul hprev hsne] using this
          have hdegnext := maxMinorGcd_natDegree_le (g := i + 1) M hD hnext
          omega

/-- For a diagonal matrix, every maximal minor is a multiple of the product
of the diagonal entries. -/
private lemma dvd_det_submatrix_diagonal {K : Type*} [Field K] [DecidableEq K]
    {g : ℕ} (s : Fin g → Polynomial K) (ρ κ : Fin g → Fin g) :
    (∏ i, s i) ∣ ((Matrix.diagonal s).submatrix ρ κ).det := by
  classical
  let P : Polynomial K := ∏ i, s i
  let A : Matrix (Fin g) (Fin g) (Polynomial K) := (Matrix.diagonal s).submatrix ρ κ
  by_cases hρ : Function.Injective ρ
  · by_cases hκ : Function.Injective κ
    · have hρb : Function.Bijective ρ := hρ.bijective_of_finite
      have hκb : Function.Bijective κ := hκ.bijective_of_finite
      let eρ : Fin g ≃ Fin g := Equiv.ofBijective ρ hρb
      let eκ : Fin g ≃ Fin g := Equiv.ofBijective κ hκb
      have hsub : A = Matrix.reindex eρ.symm eκ.symm (Matrix.diagonal s) := by
        ext i j
        simp [A, Matrix.reindex_apply, Matrix.diagonal, eρ, eκ]
      change P ∣ A.det
      rw [hsub, Matrix.det_reindex, Matrix.det_diagonal]
      exact ⟨_, by rw [mul_comm]⟩
    · have hex : ∃ i j, i ≠ j ∧ κ i = κ j := by
        by_contra h
        apply hκ
        intro i j hij
        by_contra hij'
        exact h ⟨i, j, hij', hij⟩
      obtain ⟨i, j, hij, hκij⟩ := hex
      have hcol : ∀ k, A k i = A k j := by
        intro k
        dsimp [A, Matrix.submatrix_apply]
        rw [hκij]
      have hzero : A.det = 0 := Matrix.det_zero_of_column_eq hij hcol
      change P ∣ A.det
      rw [hzero]
      exact dvd_zero P
  · have hex : ∃ i j, i ≠ j ∧ ρ i = ρ j := by
      by_contra h
      apply hρ
      intro i j hij
      by_contra hij'
      exact h ⟨i, j, hij', hij⟩
    obtain ⟨i, j, hij, hρij⟩ := hex
    have hrow : A i = A j := by
      funext l
      dsimp [A, Matrix.submatrix_apply]
      rw [hρij]
    have hzero : A.det = 0 := Matrix.det_zero_of_row_eq hij hrow
    change P ∣ A.det
    rw [hzero]
    exact dvd_zero P

/-- The maximal-minor gcd of a diagonal matrix is associated to the product of
its diagonal entries. -/
theorem maxMinorGcd_diagonal_associated {K : Type*} [Field K] [DecidableEq K]
    {g : ℕ} (s : Fin g → Polynomial K) :
    Associated (maxMinorGcd g (Matrix.diagonal s)) (∏ i, s i) := by
  classical
  let B : Matrix (Fin g) (Fin g) (Polynomial K) := Matrix.diagonal s
  let P : Polynomial K := ∏ i, s i
  have hP_dvd : P ∣ maxMinorGcd g B := by
    have hforall : ∀ x ∈ minorValues g B, P ∣ x := by
      intro x hx
      unfold minorValues at hx
      rcases List.mem_map.mp hx with ⟨p, _, rfl⟩
      exact dvd_det_submatrix_diagonal s p.1 p.2
    exact gcdList_dvd_of_forall_dvd (minorValues g B) hforall
  have hgcd_dvd : maxMinorGcd g B ∣ P := by
    have h := maxMinorGcd_dvd (K := K) (g := g) B id id
    have hdet : (B.submatrix id id).det = P := by
      simp [B, P]
    rw [hdet] at h
    exact h
  exact associated_of_dvd_dvd hgcd_dvd hP_dvd

/-- Associated nonzero polynomials have the same degree. -/
theorem natDegree_eq_of_associated {K : Type*} [Field K] [DecidableEq K]
    {p q : Polynomial K} (h : Associated p q) :
    p.natDegree = q.natDegree := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨r, hrunit, hC⟩ := (Polynomial.isUnit_iff).mp u.isUnit
  have hq : q = Polynomial.C r * p := by
    rw [← hu, ← hC, mul_comm]
  rw [hq, Polynomial.natDegree_C_mul_of_isUnit hrunit]

/-- A nonzero specialization rank forces a nonzero maximal minor, hence a
nonzero determinantal divisor. -/
theorem maxMinorGcd_ne_zero_of_eval_rank_eq {K : Type*} [Field K] [DecidableEq K]
    {rows cols g : ℕ} (M : Matrix (Fin rows) (Fin cols) (Polynomial K)) (z : K)
    (h : (M.map (Polynomial.eval z)).rank = g) :
    maxMinorGcd g M ≠ 0 := by
  classical
  have hpos :=
    Q1.Tools.LinearAlgebra.ZeroFreeRows.exists_det_submatrix_ne_zero_of_rank
      (M.map (Polynomial.eval z)) h
  obtain ⟨ρ, κ, _, _, hdet⟩ := hpos
  have hpoly : (M.submatrix ρ κ).det ≠ 0 := by
    intro hzero
    apply hdet
    have hEval : (M.submatrix ρ κ).det.eval z =
        ((M.map (Polynomial.eval z)).submatrix ρ κ).det := by
      simpa [Q1.Tools.LinearAlgebra.ZeroFreeRows.maximalMinor] using
        Q1.Tools.LinearAlgebra.ZeroFreeRows.eval_maximalMinor M ρ κ z
    rw [← hEval, hzero]
    simp
  exact maxMinorGcd_ne_zero_of_det_ne_zero M ρ κ hpoly

/-- Order of vanishing at zero of the maximal-minor gcd of a polynomial
column frame. -/
noncomputable def infinityVanishingOrder {K : Type*} [Field K] [DecidableEq K]
    {rows cols : ℕ} (g : ℕ) (B : Matrix (Fin rows) (Fin cols) (Polynomial K)) : ℕ :=
  (maxMinorGcd g B).natTrailingDegree

/-- When the determinantal divisor is nonzero, its vanishing order is zero
exactly when its value at zero is nonzero. -/
theorem infinityVanishingOrder_eq_zero_iff {K : Type*} [Field K] [DecidableEq K]
    {rows cols g : ℕ} {B : Matrix (Fin rows) (Fin cols) (Polynomial K)}
    (hB : maxMinorGcd g B ≠ 0) :
    infinityVanishingOrder g B = 0 ↔ (maxMinorGcd g B).eval 0 ≠ 0 := by
  unfold infinityVanishingOrder
  rw [Polynomial.natTrailingDegree_eq_zero]
  constructor
  · rintro (hzero | hcoeff)
    · exact (hB hzero).elim
    · simpa [Polynomial.coeff_zero_eq_eval_zero] using hcoeff
  · intro h0
    right
    simpa [Polynomial.coeff_zero_eq_eval_zero] using h0

private lemma natTrailingDegree_prod_finset {K : Type*} [Field K] [DecidableEq K]
    {α : Type*} (t : Finset α) (f : α → Polynomial K)
    (hf : ∀ a ∈ t, f a ≠ 0) :
    (∏ a ∈ t, f a).natTrailingDegree = ∑ a ∈ t, (f a).natTrailingDegree := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a t)
      have hft : ∀ b ∈ t, f b ≠ 0 := fun b hb => hf b (Finset.mem_insert_of_mem hb)
      have hprod : (∏ b ∈ t, f b) ≠ 0 := Finset.prod_ne_zero_iff.mpr hft
      rw [natTrailingDegree_mul hfa hprod, ih hft]

/-- On a diagonal matrix with nonzero diagonal product, the infinity vanishing
order is the sum of the diagonal entries' vanishing orders. -/
theorem infinityVanishingOrder_diagonal {K : Type*} [Field K] [DecidableEq K]
    {g : ℕ} (s : Fin g → Polynomial K) (hP : (∏ i, s i) ≠ 0) :
    infinityVanishingOrder g (Matrix.diagonal s) =
      ∑ i : Fin g, (s i).natTrailingDegree := by
  classical
  let B : Matrix (Fin g) (Fin g) (Polynomial K) := Matrix.diagonal s
  let P : Polynomial K := ∏ i, s i
  have hPne : P ≠ 0 := by simpa [P] using hP
  have hassoc : Associated (maxMinorGcd g B) P := by
    simpa [B, P] using maxMinorGcd_diagonal_associated s
  obtain ⟨u, hu⟩ := hassoc
  have hgcd_ne : maxMinorGcd g B ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hu
    exact hPne hu.symm
  have hune : (u : Polynomial K) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hu
    exact hPne hu.symm
  have htrailP : P.natTrailingDegree = (maxMinorGcd g B).natTrailingDegree := by
    rw [← hu, natTrailingDegree_mul hgcd_ne hune]
    have hu0 : (u : Polynomial K).natTrailingDegree = 0 := by
      obtain ⟨r, _, hc⟩ := (Polynomial.isUnit_iff).mp u.isUnit
      rw [← hc]
      exact Polynomial.natTrailingDegree_C r
    rw [hu0, add_zero]
  have hsum : P.natTrailingDegree =
      ∑ i : Fin g, (s i).natTrailingDegree := by
    have hprod : (∏ i : Fin g, s i) ≠ 0 := by simpa [P] using hPne
    have hf : ∀ i ∈ (Finset.univ : Finset (Fin g)), s i ≠ 0 :=
      Finset.prod_ne_zero_iff.mp hprod
    dsimp [P]
    exact natTrailingDegree_prod_finset Finset.univ s hf
  unfold infinityVanishingOrder
  change (maxMinorGcd g B).natTrailingDegree =
    ∑ i : Fin g, (s i).natTrailingDegree
  rw [← htrailP]
  exact hsum

end Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.SaturationDegree
