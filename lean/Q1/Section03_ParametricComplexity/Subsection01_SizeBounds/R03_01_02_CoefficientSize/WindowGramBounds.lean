import Q1.Section03_ParametricComplexity.Subsection01_SizeBounds.R03_01_02_CoefficientSize.RatPencilRational
import Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.R02_04_03_InputCompressionBounds.Main
import Q1.Section03_ParametricComplexity.Subsection01_SizeBounds.R03_01_02_CoefficientSize.RatPencil

/-!
03.01.02 的 r=0 分支：有理矩阵束的窗口 Gram 共同分母与位长界
（`rational_gram_sum_bitLen_le`、`fullMinorWindow`、`rational_fullMinorWindow_gram_bitLen_le`）。
-/

open Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.InputCompressionBounds
open Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.RationalBasis
open scoped Matrix
open Matrix

namespace Q1.Section03_ParametricComplexity.Subsection01_SizeBounds.CoefficientSize

/-- Gram sums with a common denominator use its square, independently of
the number of products being added. -/
theorem rational_gram_sum_bitLen_le {ι : Type*} (s : Finset ι) (a b : ι → ℤ)
    {D B : ℕ} (hd : 0 < D)
    (ha : ∀ i ∈ s, bitLenInt (a i) ≤ B) (hb : ∀ i ∈ s, bitLenInt (b i) ≤ B) :
    bitLenRat (∑ i ∈ s, ((a i : ℚ) / D) * ((b i : ℚ) / D)) ≤
      max (2*B+s.card.size) (D*D).size := by
  simp_rw [div_mul_div_comm]
  simpa only [Nat.cast_mul, Int.cast_mul, two_mul] using
    bitLenRat_sum_div_natCast_le s (fun i => a i*b i) (Nat.mul_pos hd hd)
      (fun i hi => bitLenInt_mul_le (ha i hi) (hb i hi))

/-- The full window entry. In particular, the coefficient of degree ω of
a maximal minor is included when the shift puts it in the window. -/
noncomputable def fullMinorWindow {K ι : Type*} [CommRing K] {q ω : ℕ}
    (P : Matrix (Fin q) (Fin ω) (Polynomial K)) (rows : ι → Fin ω → Fin q) :
    Matrix (ι × Fin ω) (Fin (2*ω)) K :=
  fun p t => if p.2.val ≤ t.val then ((P.submatrix (rows p.1) id).det).coeff
    (t.val - p.2.val) else 0

/-- A rational window Gram entry uses one denominator for its entire sum,
including when the family enumerates all maximal minors. -/
theorem rational_fullMinorWindow_gram_bitLen_le {ι : Type*} [Fintype ι] {q ω B : ℕ}
    (X G : Matrix (Fin q) (Fin ω) ℚ) (rows : ι → Fin ω → Fin q)
    (hB : ∀ i t, bitLenInt (((clearedPencil X G).submatrix (rows i) id).det.coeff t) ≤ B)
    (u v : Fin (2*ω)) :
    let Z := fullMinorWindow (ratPencil X G) rows
    let d := (X.den * G.den)^ω
    bitLenRat ((Zᵀ * Z) u v) ≤ max (2*B+(Fintype.card ι * ω).size) (d*d).size := by
  classical
  let d := (X.den * G.den)^ω
  let Z := fullMinorWindow (ratPencil X G) rows
  let W := fullMinorWindow (clearedPencil X G) rows
  have hd : 0 < d := pow_pos (Nat.mul_pos (mat_den_pos X) (mat_den_pos G)) _
  have he (p : ι × Fin ω) (t : Fin (2*ω)) : Z p t = (W p t : ℚ) / d := by
    by_cases ht : p.2.val ≤ t.val
    · simp only [Z, W, fullMinorWindow, ite_eq_left ht]
      exact ratPencil_minor_coeff_eq_div X G (rows p.1) id (t.val-p.2.val)
    · simp [Z, W, fullMinorWindow, ht]
  have hw (p : ι × Fin ω) (t : Fin (2*ω)) : bitLenInt (W p t) ≤ B := by
    by_cases ht : p.2.val ≤ t.val
    · simpa only [W, fullMinorWindow, ite_eq_left ht] using hB p.1 (t.val-p.2.val)
    · simp [W, fullMinorWindow, ht, bitLenInt_zero]
  change bitLenRat ((Zᵀ * Z) u v) ≤ _
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, he]
  simpa using rational_gram_sum_bitLen_le Finset.univ (fun p => W p u) (fun p => W p v)
    hd (fun p _ => hw p u) (fun p _ => hw p v)


end Q1.Section03_ParametricComplexity.Subsection01_SizeBounds.CoefficientSize
