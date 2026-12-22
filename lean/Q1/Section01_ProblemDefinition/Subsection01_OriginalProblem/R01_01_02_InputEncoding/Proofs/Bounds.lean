import Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.R01_01_02_InputEncoding.Statements

namespace Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.InputEncoding

open Polynomial

theorem BitsInt_le_bitsInt (z : ℤ) : BitsInt z ≤ bitsInt z := le_rfl

-- 01.01.02.4 · 用原定理检查独立陈述的完整类型。
example : BitsInt_le_bitsInt_statement := @BitsInt_le_bitsInt

theorem BitsRat_le_bitsRat (q : ℚ) : BitsRat q ≤ bitsRat q := by
  unfold BitsRat bitsRat
  exact max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)

-- 01.01.02.4 · 用原定理检查独立陈述的完整类型。
example : BitsRat_le_bitsRat_statement := @BitsRat_le_bitsRat

theorem BitsMatrix_le_bitsMatrix {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ) :
    BitsMatrix M ≤ bitsMatrix M := by
  classical
  unfold BitsMatrix bitsMatrix
  refine Finset.sup_le ?_
  intro i _
  refine Finset.sup_le ?_
  intro j _
  calc
    BitsRat (M i j) ≤ bitsRat (M i j) := BitsRat_le_bitsRat _
    _ ≤ ∑ j : Fin n, bitsRat (M i j) :=
      Finset.single_le_sum (f := fun j : Fin n => bitsRat (M i j))
        (fun j _ => Nat.zero_le _) (Finset.mem_univ j)
    _ ≤ ∑ i : Fin m, ∑ j : Fin n, bitsRat (M i j) :=
      Finset.single_le_sum (f := fun i : Fin m => ∑ j : Fin n, bitsRat (M i j))
        (fun i _ => Nat.zero_le _) (Finset.mem_univ i)

-- 01.01.02.4 · 用原定理检查独立陈述的完整类型。
example : BitsMatrix_le_bitsMatrix_statement := @BitsMatrix_le_bitsMatrix

theorem BitsMatrixInt_le_bitsMatrixInt {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) :
    BitsMatrixInt M ≤ bitsMatrixInt M := by
  classical
  unfold BitsMatrixInt bitsMatrixInt BitsInt bitsInt
  refine Finset.sup_le ?_
  intro i _
  refine Finset.sup_le ?_
  intro j _
  calc
    bitsInt (M i j) ≤ ∑ j : Fin n, bitsInt (M i j) :=
      Finset.single_le_sum (f := fun j : Fin n => bitsInt (M i j))
        (fun j _ => Nat.zero_le _) (Finset.mem_univ j)
    _ ≤ ∑ i : Fin m, ∑ j : Fin n, bitsInt (M i j) :=
      Finset.single_le_sum (f := fun i : Fin m => ∑ j : Fin n, bitsInt (M i j))
        (fun i _ => Nat.zero_le _) (Finset.mem_univ i)

-- 01.01.02.4 · 用原定理检查独立陈述的完整类型。
example : BitsMatrixInt_le_bitsMatrixInt_statement := @BitsMatrixInt_le_bitsMatrixInt

theorem BitsFamily_le_bitsFamily {ι : Type*} [Fintype ι] {m n : ℕ}
    (X : ι → Matrix (Fin m) (Fin n) ℚ) : BitsFamily X ≤ bitsFamily X := by
  classical
  unfold BitsFamily bitsFamily
  refine Finset.sup_le ?_
  intro i _
  calc
    BitsMatrix (X i) ≤ bitsMatrix (X i) := BitsMatrix_le_bitsMatrix _
    _ ≤ ∑ j, bitsMatrix (X j) :=
      Finset.single_le_sum (f := fun j => bitsMatrix (X j))
        (fun j _ => Nat.zero_le _) (Finset.mem_univ i)

-- 01.01.02.4 · 用原定理检查独立陈述的完整类型。
example : BitsFamily_le_bitsFamily_statement := @BitsFamily_le_bitsFamily

theorem BitsCommonDen_le_bitsCommonDen {m n : ℕ}
    (X : Matrix (Fin m) (Fin n) ℤ) (d : ℤ) :
    BitsCommonDen X d ≤ bitsCommonDen X d := by
  unfold BitsCommonDen bitsCommonDen
  have h1 : BitsInt d ≤ bitsInt d := BitsInt_le_bitsInt d
  have h2 : BitsMatrixInt X ≤ bitsMatrixInt X := BitsMatrixInt_le_bitsMatrixInt X
  exact max_le (h1.trans (Nat.le_add_right _ _)) (h2.trans (Nat.le_add_left _ _))

-- 01.01.02.4 · 用原定理检查独立陈述的完整类型。
example : BitsCommonDen_le_bitsCommonDen_statement := @BitsCommonDen_le_bitsCommonDen

theorem BitsPoly_le_bitsPoly (f : ℚ[X]) : BitsPoly f ≤ bitsPoly f := by
  classical
  unfold BitsPoly bitsPoly
  refine Finset.sup_le ?_
  intro α hα
  exact (BitsRat_le_bitsRat (f.coeff α)).trans
    (Finset.single_le_sum (f := fun β => bitsRat (f.coeff β))
      (fun β _ => Nat.zero_le _) hα)

-- 01.01.02.4 · 用原定理检查独立陈述的完整类型。
example : BitsPoly_le_bitsPoly_statement := @BitsPoly_le_bitsPoly

theorem BitsPolyInt_le_bitsPolyInt (f : ℤ[X]) : BitsPolyInt f ≤ bitsPolyInt f := by
  classical
  unfold BitsPolyInt bitsPolyInt
  refine Finset.sup_le ?_
  intro α hα
  exact (BitsInt_le_bitsInt (f.coeff α)).trans
    (Finset.single_le_sum (f := fun β => bitsInt (f.coeff β))
      (fun β _ => Nat.zero_le _) hα)

-- 01.01.02.4 · 用原定理检查独立陈述的完整类型。
example : BitsPolyInt_le_bitsPolyInt_statement := @BitsPolyInt_le_bitsPolyInt

/-- `Bits` 不超过 `bits` 的总陈述。 -/
theorem maxBits_le_sumBits {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ)
    (Z : Matrix (Fin m) (Fin n) ℤ) (d : ℤ) (f : ℚ[X]) :
    BitsMatrix M ≤ bitsMatrix M ∧
      BitsMatrixInt Z ≤ bitsMatrixInt Z ∧
      BitsCommonDen Z d ≤ bitsCommonDen Z d ∧
      BitsPoly f ≤ bitsPoly f :=
  ⟨BitsMatrix_le_bitsMatrix M, BitsMatrixInt_le_bitsMatrixInt Z,
    BitsCommonDen_le_bitsCommonDen Z d, BitsPoly_le_bitsPoly f⟩

-- 01.01.02.4 · 用原定理检查独立陈述的完整类型。
example : maxBits_le_sumBits_statement := @maxBits_le_sumBits

end Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.InputEncoding
