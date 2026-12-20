import Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.R03_01_02_BezoutWindow.GcdCriterion
import Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.R03_01_02_BezoutWindow.WindowMain
import Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.R03_01_02_BezoutWindow.BezoutMain
import Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.R03_01_02_BezoutWindow.RationalBezout
import Q1.Tools.RowSpace

open Matrix Polynomial
open scoped BigOperators

namespace Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.BezoutWindow

open Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion
open Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.BezoutWindow.WindowMatrix
open Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.BezoutWindow.BezoutBound

/-- A finite family of polynomials of degree at most `ω`. -/
def PolynomialFamily (K : Type*) [Field K] (ι : Type*) [Fintype ι] (ω : ℕ) :=
  { f : ι → K[X] // ∀ i, (f i).natDegree ≤ ω }

/-- Membership in the row space is existence of a column multiplier by the transpose. -/
theorem rowSpace_iff_exists_transpose_mul {K : Type*} [Field K]
    {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n K) (v : n → K) :
    v ∈ rowSpace M ↔ ∃ y : m → K, Mᵀ *ᵥ y = v := by
  classical
  rw [mem_rowSpace_iff_exists_vecMul]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, by simpa using (Matrix.vecMul_transpose (A := Mᵀ) y).symm⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, by simpa using (Matrix.vecMul_transpose (A := Mᵀ) y)⟩

/-- A Bezout family with degree bound `< ω` is equivalent to no common complex root. -/
theorem bezout_iff_no_common_root {ι : Type*} [Fintype ι] (ω : ℕ) (hω : 1 ≤ ω)
    (f : ι → ℂ[X]) (hdeg : ∀ i, (f i).natDegree ≤ ω) :
    (∃ g : ι → ℂ[X], (∀ i, (g i).natDegree < ω) ∧ ∑ i, g i * f i = 1) ↔
      NoCommonRoot f := by
  constructor
  · rintro ⟨g, -, hgsum⟩ z
    by_contra hcon
    push Not at hcon
    have hzero : (∑ i, g i * f i).eval z = 0 := by
      rw [Polynomial.eval_finsetSum]
      exact Finset.sum_eq_zero fun i _ => by
        rw [Polynomial.eval_mul, hcon i, mul_zero]
    have hsum : (∑ i, g i * f i).eval z = 1 := by
      rw [hgsum, Polynomial.eval_one]
    rw [hsum] at hzero
    exact one_ne_zero hzero
  · intro hroot
    obtain ⟨g, hgsum, hgdeg⟩ :=
      exists_bezout_family (K := ℂ) (f := f) (ω := ω) hω hdeg hroot
    exact ⟨g, hgdeg, hgsum⟩

/-- The gcd-one criterion is equivalent to a degree-bounded Bezout family. -/
theorem gcd_one_iff_bezout {ι : Type*} [Fintype ι] (ω : ℕ) (hω : 1 ≤ ω)
    (f : ι → ℂ[X]) (hdeg : ∀ i, (f i).natDegree ≤ ω) :
    (Finset.univ.gcd f = 1) ↔
      ∃ g : ι → ℂ[X], (∀ i, (g i).natDegree < ω) ∧ ∑ i, g i * f i = 1 := by
  rw [gcd_eq_one_iff_no_common_root]
  exact (bezout_iff_no_common_root ω hω f hdeg).symm

/-- In a column set of size `ω`, membership of `toFn 1` in the window row space is
equivalent to a degree-bounded Bézout family. -/
theorem bezout_iff_mem_rowSpace_window {ι : Type*} [Fintype ι] (ω : ℕ) (hω : 1 ≤ ω)
    (f : ι → ℂ[X]) (hdeg : ∀ i, (f i).natDegree ≤ ω) :
    (∃ g : ι → ℂ[X], (∀ i, (g i).natDegree < ω) ∧ ∑ i, g i * f i = 1) ↔
      Polynomial.toFn (2 * ω) (1 : ℂ[X]) ∈ rowSpace (windowMatrix f ω) := by
  rw [mem_rowSpace_iff_exists_window (f := f) hω]
  constructor
  · rintro ⟨g, hgdeg, hgsum⟩
    exact ⟨g, hgdeg, by rw [hgsum]⟩
  · rintro ⟨g, hgdeg, hv⟩
    refine ⟨g, hgdeg, ?_⟩
    have hsumdeg : (∑ i, g i * f i).natDegree < 2 * ω := by
      have hle : (∑ i, g i * f i).natDegree ≤ 2 * ω - 1 := by
        refine Polynomial.natDegree_sum_le_of_forall_le (Finset.univ)
          (n := 2 * ω - 1) (fun i => g i * f i) (fun i _ => ?_)
        have hgi : (g i).natDegree < ω := hgdeg i
        have hfi : (f i).natDegree ≤ ω := hdeg i
        calc (g i * f i).natDegree
            ≤ (g i).natDegree + (f i).natDegree := Polynomial.natDegree_mul_le
          _ ≤ 2 * ω - 1 := by omega
      omega
    have h1deg : (1 : ℂ[X]).natDegree < 2 * ω := by simp; omega
    exact (toFn_injective_of_natDegree_lt (p := (1 : ℂ[X]))
      (q := ∑ i, g i * f i) h1deg hsumdeg hv).symm

/-- Rational version of the degree-bounded Bézout criterion. -/
theorem exists_bezout_family_rat {ι : Type*} [Fintype ι] (ω : ℕ) (hω : 1 ≤ ω)
    (f : ι → ℚ[X]) (hdeg : ∀ i, (f i).natDegree ≤ ω)
    (hroot : ∀ z : ℂ, ∃ i, ((f i).map (algebraMap ℚ ℂ)).eval z ≠ 0) :
    ∃ g : ι → ℚ[X],
      (∀ i, g i = 0 ∨ (g i).natDegree < ω) ∧ ∑ i, g i * f i = 1 :=
  exists_rat_bounded_bezout_of_no_common_root_arb ω hω f hdeg hroot

/-- Unified criterion: gcd-one, degree-bounded Bézout, row-space membership, and the
transpose linear equation are equivalent. -/
theorem bezout_iff_rowSpace_iff_solvable {ι : Type*} [Fintype ι] (ω : ℕ) (hω : 1 ≤ ω)
    (f : ι → ℂ[X]) (hdeg : ∀ i, (f i).natDegree ≤ ω) :
    ((Finset.univ.gcd f = 1) ↔
        (∃ g : ι → ℂ[X], (∀ i, (g i).natDegree < ω) ∧ ∑ i, g i * f i = 1)) ∧
      ((∃ g : ι → ℂ[X], (∀ i, (g i).natDegree < ω) ∧ ∑ i, g i * f i = 1) ↔
        Polynomial.toFn (2 * ω) (1 : ℂ[X]) ∈ rowSpace (windowMatrix f ω)) ∧
      (Polynomial.toFn (2 * ω) (1 : ℂ[X]) ∈ rowSpace (windowMatrix f ω) ↔
        ∃ y : (ι × Fin ω) → ℂ,
          (windowMatrix f ω)ᵀ *ᵥ y = Polynomial.toFn (2 * ω) (1 : ℂ[X])) := by
  refine ⟨gcd_one_iff_bezout ω hω f hdeg, ?_, ?_⟩
  · exact bezout_iff_mem_rowSpace_window ω hω f hdeg
  · exact rowSpace_iff_exists_transpose_mul (windowMatrix f ω)
      (Polynomial.toFn (2 * ω) (1 : ℂ[X]))


end Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.BezoutWindow
