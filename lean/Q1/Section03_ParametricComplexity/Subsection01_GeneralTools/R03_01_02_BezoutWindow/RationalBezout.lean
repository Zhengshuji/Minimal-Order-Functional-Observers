import Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.R03_01_02_BezoutWindow.RationalDescent
import Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.R03_01_02_BezoutWindow.BezoutReal

/-! Rational Bézout certificates and the rational-linear-system descent. -/

open scoped BigOperators
open Matrix
open Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion
  Q1.Section02_FeasibilityCertificates.Subsection03_Certificates.ZeroFreeRows
  Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.BezoutWindow.BezoutBound Polynomial

namespace Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.BezoutWindow

noncomputable section

/-! ## Coefficient comparison -/

/-- **Coefficient comparison.**  If `g i = ∑_{k<ω} c i k * X^k`, then the `d`-th coefficient of
`∑ i, g i * f i` is the linear expression `∑ i ∑ k, c i k * [k ≤ d] * (f i).coeff (d - k)`.

(The truncation `[k ≤ d]` is exactly the `if` of `Polynomial.coeff_X_pow_mul'`; it is what
makes the nat-subtraction `d - k` correct for all `d`, including `d < k`.) -/
theorem coeff_sum_C_mul_X_pow_mul {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {ω : ℕ}
    (c : ι → Fin ω → R) (f : ι → Polynomial R) (d : ℕ) :
    (∑ i : ι, (∑ k : Fin ω, Polynomial.C (c i k) * Polynomial.X ^ (k : ℕ)) * f i).coeff d
      = ∑ i : ι, ∑ k : Fin ω,
          c i k * (if (k : ℕ) ≤ d then (f i).coeff (d - (k : ℕ)) else 0) := by
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_mul, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have h : (Polynomial.C (c i k) * Polynomial.X ^ (k : ℕ) : Polynomial R) * f i
      = Polynomial.X ^ (k : ℕ) * (Polynomial.C (c i k) * f i) := by
    rw [mul_comm (Polynomial.C (c i k)) (Polynomial.X ^ (k : ℕ)), mul_assoc]
  rw [h, Polynomial.coeff_X_pow_mul']
  by_cases hk : (k : ℕ) ≤ d
  · rw [if_pos hk, if_pos hk, Polynomial.coeff_C_mul]
  · rw [if_neg hk, if_neg hk, mul_zero]

/-! ## The truncated linear system -/

/-- The coefficient matrix of the truncated linear system.  Row `d` is the coefficient of
`X^d` in `∑ i, g i * f i`, expressed linearly in the unknown coefficient vector
`c i k = (g i).coeff k` with `k < ω`. -/
def truncSysMatrix {ι : Type*} (ω D : ℕ) (f : ι → Polynomial ℚ) :
    Matrix (Fin D) (ι × Fin ω) ℚ :=
  fun d ik => if (ik.2 : ℕ) ≤ (d : ℕ) then (f ik.1).coeff ((d : ℕ) - (ik.2 : ℕ)) else 0

/-- Right-hand side of the truncated system: the coefficient vector of `1`. -/
def truncSysRhs (D : ℕ) : Fin D → ℚ :=
  fun d => if (d : ℕ) = 0 then 1 else 0

/-- Reassembly: a coefficient vector for the truncated system gives a family of polynomials
of degree `< ω`. -/
def coeffFamily {ι : Type*} (ω : ℕ) (y : ι × Fin ω → ℚ) : ι → Polynomial ℚ :=
  fun i => ∑ k : Fin ω, Polynomial.C (y (i, k)) * Polynomial.X ^ (k : ℕ)

/-- A reassembled multiplier has degree at most `ω - 1`. -/
theorem natDegree_sum_C_mul_X_pow_le {ω : ℕ} (c : Fin ω → ℚ) :
    (∑ k : Fin ω, Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)).natDegree ≤ ω - 1 := by
  rcases Nat.eq_zero_or_pos ω with h | h
  · subst h
    simp
  · refine Polynomial.natDegree_sum_le_of_forall_le (Finset.univ)
      (n := ω - 1) (fun k : Fin ω => Polynomial.C (c k) * Polynomial.X ^ (k : ℕ))
      (fun k _ => ?_)
    calc (Polynomial.C (c k) * Polynomial.X ^ (k : ℕ) : Polynomial ℚ).natDegree
        ≤ (Polynomial.C (c k)).natDegree + (Polynomial.X ^ (k : ℕ)).natDegree :=
          Polynomial.natDegree_mul_le
      _ = 0 + (k : ℕ) := by
          rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
      _ ≤ ω - 1 := by have := k.isLt; omega

/-- The degree bound for a reassembled multiplier, in the disjunctive form used in the
statement of the main theorem. -/
theorem coeffFamily_deg {ι : Type*} {ω : ℕ} (y : ι × Fin ω → ℚ) (i : ι) :
    coeffFamily ω y i = 0 ∨ (coeffFamily ω y i).natDegree < ω := by
  by_cases hz : coeffFamily ω y i = 0
  · exact Or.inl hz
  · right
    rcases Nat.eq_zero_or_pos ω with h | h
    · exfalso
      subst h
      exact hz (by simp [coeffFamily])
    · have h1 := natDegree_sum_C_mul_X_pow_le (fun k : Fin ω => y (i, k))
      have h2 : (coeffFamily ω y i).natDegree ≤ ω - 1 := by
        simpa [coeffFamily] using h1
      omega

/-! ## The descent -/

/-- **A real bounded Bézout family over a rational family descends to `ℚ`**
(general finite index type).

The real multipliers give a real solution of the truncated rational system; by
`exists_rat_solution_of_exists_real_solution` the system has a rational solution, which
reassembles into rational multipliers.  The truncation height `∑ i, (f i).natDegree + ω + 1`
is chosen so that all coefficients of `∑ g i * f i` are covered (`deg ≤ (ω-1) + deg f i`). -/
theorem exists_rat_bounded_bezout_of_real_bounded_bezout_arb
    {ι : Type*} [Fintype ι] (ω : ℕ) (f : ι → Polynomial ℚ)
    (hreal : ∃ g : ι → Polynomial ℝ,
      (∀ i, g i = 0 ∨ (g i).natDegree < ω) ∧
      (∑ i, g i * (f i).map (algebraMap ℚ ℝ) = 1)) :
    ∃ g : ι → Polynomial ℚ,
      (∀ i, g i = 0 ∨ (g i).natDegree < ω) ∧
      (∑ i, g i * f i = 1) := by
  classical
  -- Bound on the degrees of the `f i`.
  have hSbound : ∀ i : ι, (f i).natDegree ≤ ∑ j : ι, (f j).natDegree := by
    intro i
    exact Finset.single_le_sum (s := Finset.univ) (f := fun j : ι => (f j).natDegree)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  -- Step 1: the real multipliers solve the truncated rational system.
  have hsys : ∃ x : ι × Fin ω → ℝ,
      ∀ d : Fin (∑ j : ι, (f j).natDegree + ω + 1),
        ∑ ik : ι × Fin ω,
            ((truncSysMatrix ω (∑ j : ι, (f j).natDegree + ω + 1) f) d ik : ℝ) * x ik
          = ((truncSysRhs (∑ j : ι, (f j).natDegree + ω + 1)) d : ℝ) := by
    obtain ⟨g, hgdeg, hgsum⟩ := hreal
    refine ⟨fun ik => (g ik.1).coeff (ik.2 : ℕ), fun d => ?_⟩
    -- each `g i` is the sum of its first `ω` terms
    have hg : ∀ i : ι, g i = ∑ k : Fin ω, Polynomial.C ((g i).coeff (k : ℕ)) *
        Polynomial.X ^ (k : ℕ) := by
      intro i
      rcases hgdeg i with h0 | hlt
      · rw [h0]
        simp
      · calc g i = ∑ k ∈ Finset.range ω, Polynomial.C ((g i).coeff k) * Polynomial.X ^ k :=
              Polynomial.as_sum_range_C_mul_X_pow' (g i) hlt
          _ = ∑ k : Fin ω, Polynomial.C ((g i).coeff (k : ℕ)) * Polynomial.X ^ (k : ℕ) :=
              (Fin.sum_univ_eq_sum_range
                (fun k => Polynomial.C ((g i).coeff k) * Polynomial.X ^ k) ω).symm
    -- each truncated multiplier equals the corresponding `g i`
    have hstep : ∀ i : ι, (∑ k : Fin ω, Polynomial.C ((g i).coeff (k : ℕ)) *
        Polynomial.X ^ (k : ℕ)) = g i := fun i => (hg i).symm
    -- substitute into the real identity
    have hsum1 : (∑ i : ι, (∑ k : Fin ω, Polynomial.C ((g i).coeff (k : ℕ)) *
        Polynomial.X ^ (k : ℕ)) * (f i).map (algebraMap ℚ ℝ)) = 1 := by
      calc (∑ i : ι, (∑ k : Fin ω, Polynomial.C ((g i).coeff (k : ℕ)) *
            Polynomial.X ^ (k : ℕ)) * (f i).map (algebraMap ℚ ℝ))
          = ∑ i : ι, g i * (f i).map (algebraMap ℚ ℝ) := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [hstep i]
        _ = 1 := hgsum
    have hcoeff := congrArg (fun p : Polynomial ℝ => p.coeff (d : ℕ)) hsum1
    rw [coeff_sum_C_mul_X_pow_mul (fun i k => (g i).coeff (k : ℕ))
      (fun i => (f i).map (algebraMap ℚ ℝ)) (d : ℕ)] at hcoeff
    rw [Polynomial.coeff_one] at hcoeff
    -- rewrite the matrix entries over `ℝ`
    rw [Fintype.sum_prod_type]
    have hA' : ∀ (i : ι) (k : Fin ω),
        ((truncSysMatrix ω (∑ j : ι, (f j).natDegree + ω + 1) f) d (i, k) : ℝ)
          = (if (k : ℕ) ≤ (d : ℕ)
              then ((f i).map (algebraMap ℚ ℝ)).coeff ((d : ℕ) - (k : ℕ)) else 0) := by
      intro i k
      by_cases hk : (k : ℕ) ≤ (d : ℕ)
      · rw [truncSysMatrix]
        rw [if_pos hk, if_pos hk]
        exact (Polynomial.coeff_map (p := f i) (algebraMap ℚ ℝ) ((d : ℕ) - (k : ℕ))).symm
      · rw [truncSysMatrix]
        rw [if_neg hk, if_neg hk]
        simp
    simp only [hA']
    have hb' : ((truncSysRhs (∑ j : ι, (f j).natDegree + ω + 1)) d : ℝ)
        = (if (d : ℕ) = 0 then (1 : ℝ) else 0) := by
      rw [truncSysRhs]
      by_cases hd0 : (d : ℕ) = 0
      · rw [if_pos hd0, if_pos hd0]
        norm_num
      · rw [if_neg hd0, if_neg hd0]
        norm_num
    rw [hb', ← hcoeff]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => mul_comm _ _))
  -- Step 2: descend to `ℚ`.
  obtain ⟨y, hy⟩ := exists_rat_solution_of_exists_real_solution_arb
    (truncSysMatrix ω (∑ j : ι, (f j).natDegree + ω + 1) f)
    (truncSysRhs (∑ j : ι, (f j).natDegree + ω + 1)) hsys
  -- Step 3: reassemble and check the identity coefficient by coefficient.
  refine ⟨coeffFamily ω y, coeffFamily_deg y, ?_⟩
  refine Polynomial.ext (fun d => ?_)
  by_cases hd : d < ∑ j : ι, (f j).natDegree + ω + 1
  · -- coefficients below the truncation height: the linear system
    set dd : Fin (∑ j : ι, (f j).natDegree + ω + 1) := ⟨d, hd⟩ with hdd
    have hsysd : ∑ i : ι, ∑ k : Fin ω,
        (truncSysMatrix ω (∑ j : ι, (f j).natDegree + ω + 1) f) dd (i, k) * y (i, k)
          = truncSysRhs (∑ j : ι, (f j).natDegree + ω + 1) dd := by
      have h := hy dd
      rw [Fintype.sum_prod_type] at h
      simpa using h
    have hA'' : ∀ (i : ι) (k : Fin ω),
        (truncSysMatrix ω (∑ j : ι, (f j).natDegree + ω + 1) f) dd (i, k)
          = (if (k : ℕ) ≤ d then (f i).coeff (d - (k : ℕ)) else 0) := by
      intro i k
      rfl
    have hgoal : (∑ i : ι, coeffFamily ω y i * f i).coeff d
        = ∑ i : ι, ∑ k : Fin ω,
            y (i, k) * (if (k : ℕ) ≤ d then (f i).coeff (d - (k : ℕ)) else 0) :=
      coeff_sum_C_mul_X_pow_mul (fun i k => y (i, k)) f d
    have key : ∑ i : ι, ∑ k : Fin ω,
        y (i, k) * (if (k : ℕ) ≤ d then (f i).coeff (d - (k : ℕ)) else 0)
          = if d = 0 then (1 : ℚ) else 0 := by
      have h1 : (∑ i : ι, ∑ k : Fin ω,
            y (i, k) * (if (k : ℕ) ≤ d then (f i).coeff (d - (k : ℕ)) else 0))
          = ∑ i : ι, ∑ k : Fin ω,
            (truncSysMatrix ω (∑ j : ι, (f j).natDegree + ω + 1) f) dd (i, k) * y (i, k) := by
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
        rw [hA'' i k, mul_comm]
      rw [h1, hsysd, truncSysRhs]
    rw [Polynomial.coeff_one, hgoal, key]
  · -- coefficients above it: both sides vanish
    have hge : ∑ j : ι, (f j).natDegree + ω + 1 ≤ d := by omega
    rw [Polynomial.coeff_one]
    have hd0 : ¬ d = 0 := by omega
    rw [if_neg hd0]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have hbound : (∑ i : ι, coeffFamily ω y i * f i).natDegree
        ≤ (ω - 1) + ∑ j : ι, (f j).natDegree := by
      refine Polynomial.natDegree_sum_le_of_forall_le (Finset.univ)
        (n := (ω - 1) + ∑ j : ι, (f j).natDegree)
        (fun i : ι => coeffFamily ω y i * f i) (fun i _ => ?_)
      calc (coeffFamily ω y i * f i).natDegree
          ≤ (coeffFamily ω y i).natDegree + (f i).natDegree := Polynomial.natDegree_mul_le
        _ ≤ (ω - 1) + (f i).natDegree := by
            have h1 : (coeffFamily ω y i).natDegree ≤ ω - 1 := by
              simpa [coeffFamily] using
                natDegree_sum_C_mul_X_pow_le (fun k : Fin ω => y (i, k))
            omega
        _ ≤ (ω - 1) + ∑ j : ι, (f j).natDegree := by
            have h2 := hSbound i
            omega
    omega

/-- **The requested statement.**  A degree-bounded Bézout family over `ℝ` for a family
`f : Fin ω → ℚ[λ]` (with `deg g i < ω`) descends to a degree-bounded Bézout family over `ℚ`. -/
theorem exists_rat_bounded_bezout_of_real_bounded_bezout
    (ω : ℕ) (f : Fin ω → Polynomial ℚ)
    (hreal : ∃ g : Fin ω → Polynomial ℝ,
      (∀ i, g i = 0 ∨ (g i).natDegree < ω) ∧
      (∑ i, g i * (f i).map (algebraMap ℚ ℝ) = 1)) :
    ∃ g : Fin ω → Polynomial ℚ,
      (∀ i, g i = 0 ∨ (g i).natDegree < ω) ∧
      (∑ i, g i * f i = 1) :=
  exists_rat_bounded_bezout_of_real_bounded_bezout_arb ω f hreal

/-! ## From "no common complex root" to the rational bounded family -/

/-- The complexification of the realification of a rational polynomial is its
complexification. -/
theorem map_map_ratReal_realComplex (p : Polynomial ℚ) :
    (p.map (algebraMap ℚ ℝ)).map (algebraMap ℝ ℂ) = p.map (algebraMap ℚ ℂ) := by
  rw [Polynomial.map_map]
  congr 1

/-- **Degree-bounded rational Bézout family from "no common complex root"**
(arbitrary finite index type).

The hypothesis is the root form (ii) of Claim 16 (equivalently, by
`gcd_isConst_iff_no_common_complex_root`, the constant-gcd form (iii)); the conclusion is the
degree-bounded identity over `ℚ`. -/
theorem exists_rat_bounded_bezout_of_no_common_root_arb
    {ι : Type*} [Fintype ι] (ω : ℕ) (hω : 1 ≤ ω) (f : ι → Polynomial ℚ)
    (hdeg : ∀ i, (f i).natDegree ≤ ω)
    (hroot : ∀ z : ℂ, ∃ i, Polynomial.eval z ((f i).map (algebraMap ℚ ℂ)) ≠ 0) :
    ∃ g : ι → Polynomial ℚ,
      (∀ i, g i = 0 ∨ (g i).natDegree < ω) ∧
      (∑ i, g i * f i = 1) := by
  refine exists_rat_bounded_bezout_of_real_bounded_bezout_arb ω f ?_
  have hdegR : ∀ i, ((f i).map (algebraMap ℚ ℝ)).natDegree ≤ ω := by
    intro i
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective]
    exact hdeg i
  have hrootR : ∀ z : ℂ, ∃ i, Polynomial.eval z
      (((f i).map (algebraMap ℚ ℝ)).map (algebraMap ℝ ℂ)) ≠ 0 := by
    intro z
    obtain ⟨i, hi⟩ := hroot z
    exact ⟨i, by rw [map_map_ratReal_realComplex]; exact hi⟩
  obtain ⟨g, hsum, hgd⟩ :=
    Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.BezoutWindow.BezoutBound.exists_bezout_family_real (f := fun i => (f i).map (algebraMap ℚ ℝ))
      hω hdegR hrootR
  exact ⟨g, fun i => Or.inr (hgd i), hsum⟩

/-- **Degree-bounded rational Bézout family from "no common complex root"**, `Fin ω` form. -/
theorem exists_rat_bounded_bezout_of_no_common_root
    (ω : ℕ) (hω : 1 ≤ ω) (f : Fin ω → Polynomial ℚ)
    (hdeg : ∀ i, (f i).natDegree ≤ ω)
    (hroot : ∀ z : ℂ, ∃ i, Polynomial.eval z ((f i).map (algebraMap ℚ ℂ)) ≠ 0) :
    ∃ g : Fin ω → Polynomial ℚ,
      (∀ i, g i = 0 ∨ (g i).natDegree < ω) ∧
      (∑ i, g i * f i = 1) :=
  exists_rat_bounded_bezout_of_no_common_root_arb ω hω f hdeg hroot

end

end Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.BezoutWindow
