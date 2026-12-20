import Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.R03_01_02_BezoutWindow.RationalDescent
import Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.R03_01_02_BezoutWindow.RationalBezout
import Q1.Section02_FeasibilityCertificates.Subsection03_Certificates.R02_03_01_ZeroFreeRows.Claim16Gcd
import Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.R03_01_03_RankGram.Claim11_MinorsGram



/-!
Q1Paper/PaperI/Certificate/Bezout/BezoutBounded.lean

**Degree-bounded rational Bézout certificate** — the descent step missing from Claim 16 of
the earlier decision-side manuscript.

The paper obtains, for a family `f : ι → ℚ[λ]` of polynomials of degree at most `ω`, the
Bézout identity `∑ g i * f i = 1` with multipliers of degree `< ω` *over `ℝ`*
(`Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.BezoutWindow.BezoutBound.exists_bezout_family_real`).  Claim 16 needs the same over `ℚ`
(`claim16_iii_implies_iv` takes exactly that as its hypothesis).  Here the descent is proved:
the coefficient vector of the real multipliers solves a **rational** linear system in the
unknowns `c i k` (`g i = ∑_{k<ω} c i k * X^k`, `k < ω`), and
`exists_rat_solution_of_exists_real_solution` (`PaperI/RatDescent.lean`) turns a real solution
of that system into a rational one.

Main results:

* `coeff_sum_C_mul_X_pow_mul` : coefficient comparison: the `d`-th coefficient of a truncated
  combination is a linear function of the coefficient vector, with matrix
  `truncSysMatrix`; generic over a commutative ring.
* `natDegree_sum_C_mul_X_pow_le`, `coeffFamily_deg` : a reassembled multiplier
  `∑_{k<ω} c k * X^k` has degree `≤ ω - 1` (hence `< ω` when it is nonzero).
* `exists_rat_bounded_bezout_of_real_bounded_bezout_arb` : the descent, for an arbitrary
  finite index type `ι`.
* `exists_rat_bounded_bezout_of_real_bounded_bezout` : the requested `Fin ω` form.
* `exists_rat_bounded_bezout_of_no_common_root_arb`,
  `exists_rat_bounded_bezout_of_no_common_root` : the same with the "no common complex root"
  hypothesis (equivalently: the gcd of the family is a nonzero constant), composed with
  `Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.BezoutWindow.BezoutBound.exists_bezout_family_real`.
* `claim16_iii_implies_iv_of_gcd_isConst`, `claim16_ii_implies_iv_rat` : Claim 16,
  (iii) ⟹ (iv) and (ii) ⟹ (iv) over `ℚ`, with the degree bound `2ω−2` — i.e. the gap recorded
  at the end of `PaperI/Claim16.lean` and `PaperI/Claim16Gcd.lean` is closed.
* a `True` point showing that the main theorem is not vacuous.

No `sorry`, no `admit`, no new axioms.
-/


open scoped BigOperators
open Matrix
open Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.BezoutWindow
open Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion Q1.Section02_FeasibilityCertificates.Subsection03_Certificates.ZeroFreeRows Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.RankGram.GramCertificate Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.BezoutWindow.BezoutBound Polynomial

namespace Q1.Section02_FeasibilityCertificates.Subsection03_Certificates.ExactDecision

noncomputable section


/-! ## Feeding Claim 16 -/

/-- The two pencil definitions in the project agree: `Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.RankGram.GramCertificate.pencil` (entrywise,
`SpectralMinor.lean`) and `Q1Paper.pencil` (a matrix expression, `LeftInverseCoefficient.lean`). -/
theorem pencil_eq_paperI_pencil {q ω : ℕ} (X G : Matrix (Fin q) (Fin ω) ℚ) :
    Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.RankGram.GramCertificate.pencil X G = Q1.Section02_FeasibilityCertificates.Subsection03_Certificates.ZeroFreeRows.pencil X G := by
  funext i j
  exact (Q1.Section02_FeasibilityCertificates.Subsection03_Certificates.ZeroFreeRows.pencil_apply X G i j).symm

/-- **Claim 16, (iii) ⟹ (iv) with the degree bound `2ω−2`.**

The hypothesis is the constant-gcd form (iii) of Claim 16 for the pencil `λX − G`.  Its
maximal minors have no common complex root, hence (by
`exists_rat_bounded_bezout_of_no_common_root_arb`, which rests on
`exists_bezout_family_real` and on the rational descent proved above) they admit a
`ℚ[λ]`-Bézout family with all multipliers of degree `< ω`.  That is exactly the hypothesis of
`claim16_iii_implies_iv`, which then produces the degree-bounded left inverse.

This closes the gap recorded at the end of `PaperI/Claim16.lean` and
`PaperI/Claim16Gcd.lean` ("the transport back to `ℚ` needs a descent argument for the rational
linear system which is not formalised here"). -/
theorem claim16_iii_implies_iv_of_gcd_isConst {q ω : ℕ} (hω : 1 ≤ ω)
    (X G : Matrix (Fin q) (Fin ω) ℚ) (h : FamilyGcdIsConst (pencilMinors X G)) :
    ∃ S : Matrix (Fin ω) (Fin q) ℚ[X],
      S * Q1.Section02_FeasibilityCertificates.Subsection03_Certificates.ZeroFreeRows.pencil X G = 1 ∧ ∀ i j, (S i j).natDegree ≤ 2 * ω - 2 := by
  have hroot : NoCommonComplexRoot (pencilMinors X G) :=
    (pencilMinors_gcd_isConst_iff_no_common_complex_root X G).mp h
  have hdeg : ∀ e : Fin ω ↪ Fin q, (pencilMinors X G e).natDegree ≤ ω := by
    intro e
    have h := Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.RankGram.GramCertificate.natDegree_maximalMinor_le X G (e : Fin ω → Fin q) id
    rw [pencil_eq_paperI_pencil X G] at h
    exact h
  obtain ⟨g, hgdeg, hgsum⟩ :=
    exists_rat_bounded_bezout_of_no_common_root_arb (ι := Fin ω ↪ Fin q) ω hω
      (pencilMinors X G) hdeg hroot
  refine claim16_iii_implies_iv hω X G ⟨g, hgsum, fun e => ?_⟩
  rcases hgdeg e with h0 | hlt
  · rw [h0, Polynomial.natDegree_zero]
    omega
  · exact hlt

/-- **Claim 16, (ii) ⟹ (iv) over `ℚ`.**  The root form (ii) of Claim 16 gives the degree-bounded
left inverse over `ℚ`.  Previously this direction was available over an algebraically closed
field only (`claim16_ii_implies_iv`). -/
theorem claim16_ii_implies_iv_rat {q ω : ℕ} (hω : 1 ≤ ω)
    (X G : Matrix (Fin q) (Fin ω) ℚ) (hroot : NoCommonComplexRoot (pencilMinors X G)) :
    ∃ S : Matrix (Fin ω) (Fin q) ℚ[X],
      S * Q1.Section02_FeasibilityCertificates.Subsection03_Certificates.ZeroFreeRows.pencil X G = 1 ∧ ∀ i j, (S i j).natDegree ≤ 2 * ω - 2 :=
  claim16_iii_implies_iv_of_gcd_isConst hω X G
    (gcd_isConst_of_no_common_complex_root hroot)

/-! ## Non-vacuity: a `True` point -/

/-- The main theorem is not vacuous: for `ω = 1`, the constant family `1` admits the real
bounded family `1`, and the descent produces a rational one (indeed `g 0` has degree `0`). -/
example : ∃ g : Fin 1 → Polynomial ℚ,
    (∀ i, g i = 0 ∨ (g i).natDegree < 1) ∧
    (∑ i, g i * (fun _ : Fin 1 => (1 : Polynomial ℚ)) i = 1) :=
  exists_rat_bounded_bezout_of_real_bounded_bezout 1 (fun _ : Fin 1 => 1)
    ⟨fun _ => 1, ⟨fun _ => Or.inr (by simp), by simp⟩⟩

end

end Q1.Section02_FeasibilityCertificates.Subsection03_Certificates.ExactDecision

/-! ## Axiom audit and statement check -/


#check @Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.BezoutWindow.exists_rat_bounded_bezout_of_real_bounded_bezout
#check @Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.BezoutWindow.exists_rat_bounded_bezout_of_real_bounded_bezout_arb
#check @Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.BezoutWindow.exists_rat_bounded_bezout_of_no_common_root_arb
#check @Q1.Section02_FeasibilityCertificates.Subsection03_Certificates.ExactDecision.claim16_iii_implies_iv_of_gcd_isConst
#check @Q1.Section02_FeasibilityCertificates.Subsection03_Certificates.ExactDecision.claim16_ii_implies_iv_rat
