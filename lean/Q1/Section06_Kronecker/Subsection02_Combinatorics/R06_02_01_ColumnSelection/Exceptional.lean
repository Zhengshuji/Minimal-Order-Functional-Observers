import Q1.Section02_FeasibilityCertificates.Subsection03_Certificates.R02_03_01_ZeroFreeRows.BasisExtraction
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

open Q1.Section02_FeasibilityCertificates.Subsection03_Certificates.ZeroFreeRows
  (exists_injective_linearIndependent exists_invertible_cols)

/-- At a fixed frequency, a single surviving maximal minor gives a nonzero
polynomial containing the entire bad set of that frequency. -/
theorem exists_bad_poly_of_full_column_rank {K σ : Type*} [Field K] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) (MvPolynomial σ K))
    (hgood : ∃ x : σ → K, (M.map (MvPolynomial.eval x)).rank = n) :
    ∃ P : MvPolynomial σ K, P ≠ 0 ∧
      ∀ x : σ → K, (M.map (MvPolynomial.eval x)).rank < n → MvPolynomial.eval x P = 0 := by
  classical
  obtain ⟨x, hx⟩ := hgood
  obtain ⟨j, _, hj⟩ := exists_invertible_cols (M.map (MvPolynomial.eval x)).transpose
    (by rw [Matrix.rank_transpose, hx])
  let minor := M.transpose.submatrix id j
  have hcast (t : σ → K) : MvPolynomial.eval t minor.det =
      (((M.map (MvPolynomial.eval t)).transpose).submatrix id j).det :=
    RingHom.map_det (MvPolynomial.eval t) minor
  refine ⟨minor.det, ?_, ?_⟩
  · intro h
    apply hj
    rw [← hcast x, h, map_zero]
  · intro t ht
    rw [hcast]
    by_contra hn
    have hfull : (((M.map (MvPolynomial.eval t)).transpose).submatrix id j).rank = n := by
      rw [Matrix.rank_eq_finrank_span_cols,
        finrank_span_eq_card (Matrix.linearIndependent_cols_of_det_ne_zero hn), Fintype.card_fin]
    have hle := Matrix.rank_submatrix_le (M.map (MvPolynomial.eval t)).transpose id j
    rw [hfull, Matrix.rank_transpose] at hle
    exact (Nat.not_lt_of_ge hle) ht

/-- A rationally parametrized image with fewer parameters than coordinates
is contained in the zero set of a nonzero polynomial. -/
theorem exists_poly_vanishing_on_rational_image {F : Type} [Field F] {m n : ℕ}
    (hmn : m < n) (num : Fin n → MvPolynomial (Fin m) F)
    (d : MvPolynomial (Fin m) F) :
    ∃ p : MvPolynomial (Fin n) F, p ≠ 0 ∧
      ∀ x : Fin m → F, MvPolynomial.eval x d ≠ 0 →
        MvPolynomial.eval (fun i => MvPolynomial.eval x (num i) / MvPolynomial.eval x d) p = 0 := by
  classical
  by_cases hd : d = 0
  · refine ⟨1, one_ne_zero, fun x hx => ?_⟩
    simp [hd] at hx
  let P := MvPolynomial (Fin m) F
  let S := Localization.Away d
  let _ : FaithfulSMul P S := (faithfulSMul_iff_algebraMap_injective P S).2
    (IsLocalization.injective S (M := Submonoid.powers d) (by
      rintro _ ⟨j, rfl⟩
      exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero j hd)))
  let _ : Algebra.IsAlgebraic P S := IsLocalization.isAlgebraic S (Submonoid.powers d)
  have hb : IsTranscendenceBasis F (algebraMap P S ∘ MvPolynomial.X) :=
    (IsTranscendenceBasis.mvPolynomial (Fin m) F).algebraMap_comp
  let g : Fin n → S := fun i => algebraMap P S (num i) * IsLocalization.Away.invSelf d
  have hdep : ¬ AlgebraicIndependent F g := by
    intro hi
    have hle := hi.cardinalMk_le_trdeg
    rw [← hb.cardinalMk_eq_trdeg, Cardinal.mk_fin, Cardinal.mk_fin] at hle
    exact (Nat.not_le_of_lt hmn) (by exact_mod_cast hle)
  change ¬ Function.Injective (MvPolynomial.aeval g) at hdep
  obtain ⟨u, v, huv, hne⟩ := Function.not_injective_iff.mp hdep
  refine ⟨u - v, sub_ne_zero.mpr hne, fun x hx => ?_⟩
  have hrel : MvPolynomial.aeval g (u - v) = 0 := by rw [map_sub, huv, sub_self]
  have hx' : IsUnit (MvPolynomial.aeval x d) := isUnit_iff_ne_zero.mpr hx
  let e : S →ₐ[F] F := IsLocalization.Away.liftAlgHom d hx'
  have he (p : P) : e (algebraMap P S p) = MvPolynomial.eval x p :=
    IsLocalization.Away.lift_eq d hx' p
  have hinv : e (IsLocalization.Away.invSelf d) = (MvPolynomial.eval x d)⁻¹ := by
    have h := congrArg e (IsLocalization.Away.mul_invSelf (S := S) d)
    rw [map_mul, map_one, he] at h
    exact eq_inv_of_mul_eq_one_right h
  have hg (i : Fin n) : e (g i) = MvPolynomial.eval x (num i) / MvPolynomial.eval x d := by
    simp [g, he, hinv, div_eq_mul_inv]
  have h := congrArg e hrel
  rw [map_zero, ← AlgHom.comp_apply, MvPolynomial.comp_aeval] at h
  simpa only [Function.comp_apply, hg, MvPolynomial.aeval_eq_eval] using h

/-- Cramer's parametrization on a chart with an invertible square pivot.
The base coordinates and free coordinates are both parameters of the map. -/
theorem incidence_pivot_chart {F : Type} [Field F] {b r k : ℕ}
    (A : Matrix (Fin r) (Fin r) (MvPolynomial (Fin b) F))
    (B : Matrix (Fin r) (Fin k) (MvPolynomial (Fin b) F))
    (c : Fin r → MvPolynomial (Fin b) F) :
    ∃ (d : MvPolynomial (Fin (b + k)) F)
      (num : Fin (r + k) → MvPolynomial (Fin (b + k)) F),
      ∀ (x : Fin b → F) (u : Fin r → F) (v : Fin k → F),
        MvPolynomial.eval x A.det ≠ 0 →
        (A.map (MvPolynomial.eval x)).mulVec u =
          (fun i => MvPolynomial.eval x (c i)) - (B.map (MvPolynomial.eval x)).mulVec v →
        ∃ w : Fin (b + k) → F, MvPolynomial.eval w d ≠ 0 ∧
          Fin.append u v = (fun i => MvPolynomial.eval w (num i) / MvPolynomial.eval w d) := by
  classical
  let d := MvPolynomial.rename (Fin.castAdd k) A.det
  let rhs := fun i => MvPolynomial.rename (Fin.castAdd k) (c i) -
    (B.map (MvPolynomial.rename (Fin.castAdd k))).mulVec (fun j => MvPolynomial.X (Fin.natAdd b j)) i
  let num₁ := (A.adjugate.map (MvPolynomial.rename (Fin.castAdd k))).mulVec rhs
  refine ⟨d, Fin.append num₁ (fun j => d * MvPolynomial.X (Fin.natAdd b j)), ?_⟩
  intro x u v hd hu
  let w := Fin.append x v
  have hbase (p : MvPolynomial (Fin b) F) :
      MvPolynomial.eval w (MvPolynomial.rename (Fin.castAdd k) p) = MvPolynomial.eval x p := by
    simp [MvPolynomial.eval_rename, w, Function.comp_def]
  have hfree (j : Fin k) : MvPolynomial.eval w (MvPolynomial.X (Fin.natAdd b j)) = v j := by
    simp [w]
  have hrhs (i : Fin r) : MvPolynomial.eval w (rhs i) = (A.map (MvPolynomial.eval x)).mulVec u i := by
    rw [congrFun hu i]
    simp only [rhs, Pi.sub_apply, map_sub, Matrix.mulVec, dotProduct, Matrix.map_apply,
      map_sum, map_mul, hbase, hfree]
  have hden : MvPolynomial.eval w d = MvPolynomial.eval x A.det := hbase _
  refine ⟨w, hden ▸ hd, funext fun i => ?_⟩
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left, num₁, RingHom.map_mulVec, hden]
    have hmat : (A.adjugate.map (MvPolynomial.rename (Fin.castAdd k))).map (MvPolynomial.eval w)
        = (A.map (MvPolynomial.eval x)).adjugate := calc
      _ = (MvPolynomial.eval x).mapMatrix A.adjugate := by
        ext a b'
        exact hbase _
      _ = _ := RingHom.map_adjugate (MvPolynomial.eval x) A
    have hdet : (A.map (MvPolynomial.eval x)).det = MvPolynomial.eval x A.det :=
      (RingHom.map_det (MvPolynomial.eval x) A).symm
    rw [hmat, show (MvPolynomial.eval w ∘ rhs) = (A.map (MvPolynomial.eval x)).mulVec u
      from funext hrhs, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      hdet]
    exact (eq_div_iff hd).2 (mul_comm _ _)
  · simp only [Fin.append_right, map_mul, hfree, hden]
    exact (eq_div_iff hd).2 (mul_comm _ _)

/-- If there are more pivot equations than base coordinates, the projection
to the full vector of unknowns is contained in a proper polynomial zero set. -/
theorem exists_poly_vanishing_on_incidence_pivot
    {F : Type} [Field F] {b r k : ℕ} (hbr : b < r)
    (A : Matrix (Fin r) (Fin r) (MvPolynomial (Fin b) F))
    (B : Matrix (Fin r) (Fin k) (MvPolynomial (Fin b) F))
    (c : Fin r → MvPolynomial (Fin b) F) :
    ∃ p : MvPolynomial (Fin (r + k)) F, p ≠ 0 ∧
      ∀ (x : Fin b → F) (u : Fin r → F) (v : Fin k → F),
        MvPolynomial.eval x A.det ≠ 0 →
        (A.map (MvPolynomial.eval x)).mulVec u =
          (fun i => MvPolynomial.eval x (c i)) - (B.map (MvPolynomial.eval x)).mulVec v →
        MvPolynomial.eval (Fin.append u v) p = 0 := by
  obtain ⟨d, num, hchart⟩ := incidence_pivot_chart A B c
  obtain ⟨p, hp, hvan⟩ :=
    exists_poly_vanishing_on_rational_image (Nat.add_lt_add_right hbr k) num d
  refine ⟨p, hp, fun x u v hd h => ?_⟩
  obtain ⟨w, hw, heq⟩ := hchart x u v hd h
  rw [heq]
  exact hvan w hw

/-- A rank bound produces a minor of the requested order with nonzero
determinant. Both index lists are injective. -/
private theorem exists_minor_ne_zero_of_le_rank {F : Type} [Field F] {m n r : ℕ}
    (M : Matrix (Fin m) (Fin n) F) (hr : r ≤ M.rank) :
    ∃ i : Fin r → Fin m, Function.Injective i ∧
      ∃ j : Fin r → Fin n, Function.Injective j ∧ (M.submatrix i j).det ≠ 0 := by
  classical
  obtain ⟨j₀, hj₀, hLI₀⟩ :=
    exists_injective_linearIndependent M.col M.rank_eq_finrank_span_cols.symm
  let j : Fin r → Fin n := j₀ ∘ Fin.castLE hr
  have hj : Function.Injective j := hj₀.comp (Fin.castLE_injective hr)
  have hLI : LinearIndependent F ((M.submatrix id j).col) := by
    exact hLI₀.comp (Fin.castLE hr) (Fin.castLE_injective hr)
  have hM : (M.submatrix id j).rank = r := by
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hLI, Fintype.card_fin]
  obtain ⟨i, hi, hdet⟩ := exists_invertible_cols (M.submatrix id j).transpose
    (by rw [Matrix.rank_transpose, hM])
  refine ⟨i, hi, j, hj, ?_⟩
  rw [← Matrix.det_transpose]
  exact hdet

/-- Outside finitely many roots, a univariate polynomial matrix has rank at
least any rank attained at a single frequency. -/
theorem finite_low_rank_frequencies {F : Type} [Field F] {m n r : ℕ}
    (M : Matrix (Fin m) (Fin n) (Polynomial F))
    (hgood : ∃ x, r ≤ (M.map (Polynomial.eval x)).rank) :
    {x : F | (M.map (Polynomial.eval x)).rank < r}.Finite := by
  classical
  obtain ⟨x, hx⟩ := hgood
  obtain ⟨i, _, j, _, hdet⟩ := exists_minor_ne_zero_of_le_rank (M.map (Polynomial.eval x)) hx
  let p := (M.submatrix i j).det
  have heval (t : F) : p.eval t = ((M.map (Polynomial.eval t)).submatrix i j).det :=
    RingHom.map_det (Polynomial.evalRingHom t) _
  have hp : p ≠ 0 := by
    intro hp
    apply hdet
    rw [← heval, hp, Polynomial.eval_zero]
  apply (Polynomial.finite_setOfPred_isRoot hp).subset
  intro t ht
  change p.eval t = 0
  rw [heval]
  by_contra hn
  have hfull : ((M.map (Polynomial.eval t)).submatrix i j).rank = r := by
    rw [Matrix.rank_eq_finrank_span_cols,
      finrank_span_eq_card (Matrix.linearIndependent_cols_of_det_ne_zero hn), Fintype.card_fin]
  have hle := Matrix.rank_submatrix_le (M.map (Polynomial.eval t)) i j
  rw [hfull] at hle
  exact (Nat.not_lt_of_ge hle) ht

/-- Extend a list of pivot columns to a permutation with the pivots first. -/
private theorem exists_perm_of_pivot {r k : ℕ}
    (j : Fin r → Fin (r + k)) (hj : Function.Injective j) :
    ∃ e : Equiv.Perm (Fin (r + k)), ∀ a, e (Fin.castAdd k a) = j a := by
  classical
  let e₁ := Equiv.ofInjective j hj
  have hc : Fintype.card {i : Fin (r + k) // i ∉ Set.range j} = k := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, ← Fintype.card_congr e₁, Fintype.card_fin]
    omega
  let e₂ := (Fintype.equivFinOfCardEq hc).symm
  let e := finSumFinEquiv.symm.trans
    ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ Set.range j)))
  exact ⟨e, by intro a; simp [e, e₁]⟩

/-- For each parameter point where the affine constraints have rank at least
`r`, pick an invertible `r`-minor. When the base has fewer than `r` coordinates,
the whole rank-restricted incidence projection lies in a proper zero set. -/
theorem exists_poly_vanishing_on_affine_incidence
    {F : Type} [Field F] {b r k rows : ℕ} (hbr : b < r)
    (M : Matrix (Fin rows) (Fin (r + k)) (MvPolynomial (Fin b) F))
    (c : Fin rows → MvPolynomial (Fin b) F) :
    ∃ p : MvPolynomial (Fin (r + k)) F, p ≠ 0 ∧
      ∀ (x : Fin b → F) (t : Fin (r + k) → F),
        r ≤ (M.map (MvPolynomial.eval x)).rank →
        (M.map (MvPolynomial.eval x)).mulVec t = (fun i => MvPolynomial.eval x (c i)) →
        MvPolynomial.eval t p = 0 := by
  classical
  let Chart := (Fin r → Fin rows) × Equiv.Perm (Fin (r + k))
  let A (z : Chart) := M.submatrix z.1 (z.2 ∘ Fin.castAdd k)
  let B (z : Chart) := M.submatrix z.1 (z.2 ∘ Fin.natAdd r)
  choose P hP hvan using fun z : Chart =>
    exists_poly_vanishing_on_incidence_pivot hbr (A z) (B z) (c ∘ z.1)
  let p := ∏ z : Chart, MvPolynomial.rename z.2 (P z)
  refine ⟨p, Finset.prod_ne_zero_iff.mpr (fun z _ hz => hP z
    (MvPolynomial.rename_injective z.2 z.2.injective (by simpa using hz))), ?_⟩
  intro x t hr heq
  obtain ⟨i, _, j, hj, hdet⟩ := exists_minor_ne_zero_of_le_rank (M.map (MvPolynomial.eval x)) hr
  obtain ⟨e, he⟩ := exists_perm_of_pivot j hj
  let z : Chart := (i, e)
  let u := t ∘ e ∘ Fin.castAdd k
  let v := t ∘ e ∘ Fin.natAdd r
  have hd : MvPolynomial.eval x (A z).det ≠ 0 := by
    have he' : e ∘ Fin.castAdd k = j := funext he
    change MvPolynomial.eval x (M.submatrix i (e ∘ Fin.castAdd k)).det ≠ 0
    rw [he']
    exact fun h => hdet ((RingHom.map_det (MvPolynomial.eval x) (M.submatrix i j)).symm.trans h)
  have hsol : ((A z).map (MvPolynomial.eval x)).mulVec u =
      (fun a => MvPolynomial.eval x ((c ∘ z.1) a)) -
        ((B z).map (MvPolynomial.eval x)).mulVec v := by
    funext a
    have ha := congrFun heq (i a)
    have hreindex := Equiv.sum_comp e (fun j => MvPolynomial.eval x (M (i a) j) * t j)
    rw [Fin.sum_univ_add] at hreindex
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at ha
    apply eq_sub_of_add_eq
    simpa only [A, B, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.submatrix_apply,
      z, u, v, Function.comp_apply, Pi.sub_apply] using hreindex.trans ha
  have happend : Fin.append u v = t ∘ e := by
    funext a
    exact Fin.addCases (fun j => by simp [u]) (fun j => by simp [v]) a
  have hz := hvan z x u v hd hsol
  rw [happend] at hz
  change MvPolynomial.eval t (∏ z : Chart, MvPolynomial.rename z.2 (P z)) = 0
  rw [map_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ z)
  rwa [MvPolynomial.eval_rename]

/-- Join the generic affine incidences and the fixed-frequency exceptions.
Each incidence has its own base dimension and rank threshold, but all refer
to the same tuple of parameters. -/
theorem exists_rational_full_rank_of_affine_incidences
    {F : Type} [Field F] [CharZero F] {N rows cols : ℕ}
    {J E X : Type*} [Fintype J] [Fintype E]
    (rankAt : (Fin N → F) → X → ℕ)
    (b r k rowsJ : J → ℕ) (hbr : ∀ j, b j < r j) (hs : ∀ j, r j + k j = N)
    (M : ∀ j, Matrix (Fin (rowsJ j)) (Fin (r j + k j)) (MvPolynomial (Fin (b j)) F))
    (c : ∀ j, Fin (rowsJ j) → MvPolynomial (Fin (b j)) F)
    (exception : E → Matrix (Fin rows) (Fin cols) (MvPolynomial (Fin N) F))
    (hexception : ∀ e, ∃ t : Fin N → F, ((exception e).map (MvPolynomial.eval t)).rank = cols)
    (hcover : ∀ t x, rankAt t x < cols →
      (∃ j, ∃ u : Fin (b j) → F, r j ≤ ((M j).map (MvPolynomial.eval u)).rank ∧
        ((M j).map (MvPolynomial.eval u)).mulVec (t ∘ Fin.cast (hs j)) =
          (fun i => MvPolynomial.eval u (c j i))) ∨
      ∃ e, ((exception e).map (MvPolynomial.eval t)).rank < cols) :
    ∃ t : Fin N → ℚ, ∀ x, cols ≤ rankAt (fun i => algebraMap ℚ F (t i)) x := by
  classical
  choose P hP hvan using fun j => exists_poly_vanishing_on_affine_incidence (hbr j) (M j) (c j)
  choose Q hQ hminor using fun e => exists_bad_poly_of_full_column_rank (exception e) (hexception e)
  let R := fun j => MvPolynomial.rename (Fin.cast (hs j)) (P j)
  have hR (j : J) : R j ≠ 0 := fun h => hP j
    (MvPolynomial.rename_injective _ (Fin.cast_injective _) (by simpa [R] using h))
  obtain ⟨t, ht⟩ := exists_rational_avoiding_polynomials (Sum.elim R Q)
    (by rintro (j | e)
        · exact hR j
        · exact hQ e)
  refine ⟨t, fun x => Nat.le_of_not_gt fun hx => ?_⟩
  rcases hcover _ x hx with ⟨j, u, hr, heq⟩ | ⟨e, he⟩
  · apply ht (Sum.inl j)
    change MvPolynomial.eval _ (MvPolynomial.rename (Fin.cast (hs j)) (P j)) = 0
    rw [MvPolynomial.eval_rename]
    exact hvan j u _ hr heq
  · exact ht (Sum.inr e) (hminor e _ he)

/-- Every dependent family lies in a chart with the coefficient of a
distinguished column normalized to one. -/
theorem exists_normalized_dependence {ι : Type*} [Fintype ι] (v : ι → V)
    (h : ¬ LinearIndependent K v) :
    ∃ a : ι → K, ∃ j : ι, a j = 1 ∧ ∑ i, a i • v i = 0 := by
  classical
  obtain ⟨a, hsum, j, hj⟩ := Fintype.not_linearIndependent_iff.mp h
  refine ⟨fun i => (a j)⁻¹ * a i, j, inv_mul_cancel₀ hj, ?_⟩
  simp_rw [mul_smul, ← Finset.smul_sum, hsum, smul_zero]

/-- Nonzero dependence coefficients rescale the allowed columns without
changing their span. Zero coefficients discard exactly their label's columns. -/
theorem span_weighted_columns_eq {ι J : Type*} (label : ι → J) (a : J → K) (v : ι → V) :
    Submodule.span K (Set.range (fun i => a (label i) • v i)) =
      Submodule.span K (v '' {i | a (label i) ≠ 0}) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    by_cases hi : a (label i) = 0
    · simp [hi]
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    have hv : a (label i) • v i ∈ Submodule.span K (Set.range (fun i => a (label i) • v i)) :=
      Submodule.subset_span ⟨i, rfl⟩
    have h := Submodule.smul_mem _ (a (label i))⁻¹ hv
    rwa [smul_smul, inv_mul_cancel₀ hi, one_smul] at h

/-- The polynomial numerator of an affine-chart quotient by the span of
selected columns. A nonzero pivot determinant clears the denominator. -/
def pivotResidual {F : Type*} [CommRing F] {rows cols : ℕ}
    (B : Matrix (Fin rows) (Fin cols) F) (pick : Fin cols → Fin rows)
    (v : Fin rows → F) : Fin rows → F :=
  let A := B.submatrix pick id
  A.det • v - B.mulVec (A.adjugate.mulVec (v ∘ pick))

/-- On the pivot chart, the residual vanishes exactly on the span of the
selected columns. This provides polynomial coordinates for the quotient
used in the incidence argument. -/
theorem pivotResidual_eq_zero_iff {F : Type*} [Field F] {rows cols : ℕ}
    (B : Matrix (Fin rows) (Fin cols) F) (pick : Fin cols → Fin rows)
    (h : (B.submatrix pick id).det ≠ 0) (v : Fin rows → F) :
    pivotResidual B pick v = 0 ↔ ∃ u, B.mulVec u = v := by
  let A := B.submatrix pick id
  constructor
  · intro hz
    have hv : A.det • v = B.mulVec (A.adjugate.mulVec (v ∘ pick)) :=
      sub_eq_zero.mp hz
    refine ⟨A.det⁻¹ • A.adjugate.mulVec (v ∘ pick), ?_⟩
    rw [Matrix.mulVec_smul, ← hv, smul_smul, inv_mul_cancel₀ h, one_smul]
  · rintro ⟨u, rfl⟩
    have hrows : B.mulVec u ∘ pick = A.mulVec u := rfl
    change A.det • B.mulVec u - B.mulVec (A.adjugate.mulVec (B.mulVec u ∘ pick)) = 0
    rw [hrows, Matrix.mulVec_mulVec u A.adjugate A, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_smul, sub_self]

/-- Polynomial quotient coordinates specialize to the quotient coordinates
of the specialized matrix at each frequency and column parameter. -/
theorem map_pivotResidual {R S : Type*} [CommRing R] [CommRing S] {rows cols : ℕ}
    (f : R →+* S) (B : Matrix (Fin rows) (Fin cols) R) (pick : Fin cols → Fin rows)
    (v : Fin rows → R) (i : Fin rows) :
    f (pivotResidual B pick v i) =
      pivotResidual (B.map f) pick (f ∘ v) i := by
  let A := B.submatrix pick id
  have hadj : A.adjugate.map f = (A.map f).adjugate := f.map_adjugate A
  change f (A.det * v i - B.mulVec (A.adjugate.mulVec (v ∘ pick)) i) =
    (A.map f).det * f (v i) -
      (B.map f).mulVec ((A.map f).adjugate.mulVec (f ∘ v ∘ pick)) i
  have hvec : f ∘ A.adjugate.mulVec (v ∘ pick) =
      (A.map f).adjugate.mulVec (f ∘ v ∘ pick) := by
    funext j
    exact (f.map_mulVec A.adjugate (v ∘ pick) j).trans (by rw [hadj])
  rw [map_sub, map_mul, f.map_det, f.map_mulVec, hvec]
  rfl

/-- The pivot residual as a linear map, so that its images can be used
as the columns of a quotient evaluation matrix. -/
def pivotResidualLinear {F : Type*} [Field F] {rows cols : ℕ}
    (B : Matrix (Fin rows) (Fin cols) F) (pick : Fin cols → Fin rows) :
    (Fin rows → F) →ₗ[F] (Fin rows → F) :=
  let A := B.submatrix pick id
  A.det • LinearMap.id - B.mulVecLin.comp
    (A.adjugate.mulVecLin.comp (LinearMap.pi fun i => LinearMap.proj (pick i)))

theorem ker_pivotResidualLinear {F : Type*} [Field F] {rows cols : ℕ}
    (B : Matrix (Fin rows) (Fin cols) F) (pick : Fin cols → Fin rows)
    (h : (B.submatrix pick id).det ≠ 0) :
    (pivotResidualLinear B pick).ker = B.mulVecLin.range := by
  ext v
  change pivotResidual B pick v = 0 ↔ ∃ u, B.mulVec u = v
  exact pivotResidual_eq_zero_iff B pick h v

/-- Rank drop in the polynomial quotient coordinates is exactly the
dimension of the tight column space, on every nonzero pivot chart. -/
theorem finrank_map_pivotResidual_add {F : Type*} [Field F] {rows cols : ℕ}
    (B : Matrix (Fin rows) (Fin cols) F) (pick : Fin cols → Fin rows)
    (h : (B.submatrix pick id).det ≠ 0) (U : Submodule F (Fin rows → F))
    (hle : B.mulVecLin.range ≤ U) :
    finrank F (U.map (pivotResidualLinear B pick)) + finrank F B.mulVecLin.range =
      finrank F U := by
  let f := pivotResidualLinear B pick
  have hrank := LinearMap.finrank_range_add_finrank_ker (f.comp U.subtype)
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp,
    show f.ker = B.mulVecLin.range from ker_pivotResidualLinear B pick h,
    (Submodule.comapSubtypeEquivOfLe hle).finrank_eq] at hrank
  exact hrank

end Q1.Section06_Kronecker.Subsection02_Combinatorics.ColumnSelection
