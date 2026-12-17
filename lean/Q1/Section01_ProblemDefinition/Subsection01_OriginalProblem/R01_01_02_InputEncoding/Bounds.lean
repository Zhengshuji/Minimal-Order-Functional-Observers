import Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.R01_01_02_InputEncoding.Definitions

/-!
`Q1/Section01_ProblemDefinition/Subsection01_OriginalProblem/R01_01_02_InputEncoding/Bounds.lean`

Claim 01.01.02.4：`Bits` 不超过 `bits`；Claim 01.01.02.5：有理输入两个尺度的基本比较。
-/

namespace Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.InputEncoding

open Polynomial

theorem BitsInt_le_bitsInt (z : ℤ) : BitsInt z ≤ bitsInt z := le_rfl

theorem BitsRat_le_bitsRat (q : ℚ) : BitsRat q ≤ bitsRat q := by
  unfold BitsRat bitsRat
  exact max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)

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

theorem BitsCommonDen_le_bitsCommonDen {m n : ℕ}
    (X : Matrix (Fin m) (Fin n) ℤ) (d : ℤ) :
    BitsCommonDen X d ≤ bitsCommonDen X d := by
  unfold BitsCommonDen bitsCommonDen
  have h1 : BitsInt d ≤ bitsInt d := BitsInt_le_bitsInt d
  have h2 : BitsMatrixInt X ≤ bitsMatrixInt X := BitsMatrixInt_le_bitsMatrixInt X
  exact max_le (h1.trans (Nat.le_add_right _ _)) (h2.trans (Nat.le_add_left _ _))

theorem BitsPoly_le_bitsPoly (f : ℚ[X]) : BitsPoly f ≤ bitsPoly f := by
  classical
  unfold BitsPoly bitsPoly
  refine Finset.sup_le ?_
  intro α hα
  exact (BitsRat_le_bitsRat (f.coeff α)).trans
    (Finset.single_le_sum (f := fun β => bitsRat (f.coeff β))
      (fun β _ => Nat.zero_le _) hα)

theorem BitsPolyInt_le_bitsPolyInt (f : ℤ[X]) : BitsPolyInt f ≤ bitsPolyInt f := by
  classical
  unfold BitsPolyInt bitsPolyInt
  refine Finset.sup_le ?_
  intro α hα
  exact (BitsInt_le_bitsInt (f.coeff α)).trans
    (Finset.single_le_sum (f := fun β => bitsInt (f.coeff β))
      (fun β _ => Nat.zero_le _) hα)

/-- `Bits` 不超过 `bits` 的总陈述。 -/
theorem maxBits_le_sumBits {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ)
    (Z : Matrix (Fin m) (Fin n) ℤ) (d : ℤ) (f : ℚ[X]) :
    BitsMatrix M ≤ bitsMatrix M ∧
      BitsMatrixInt Z ≤ bitsMatrixInt Z ∧
      BitsCommonDen Z d ≤ bitsCommonDen Z d ∧
      BitsPoly f ≤ bitsPoly f :=
  ⟨BitsMatrix_le_bitsMatrix M, BitsMatrixInt_le_bitsMatrixInt Z,
    BitsCommonDen_le_bitsCommonDen Z d, BitsPoly_le_bitsPoly f⟩

/-- 有理条目的位长至少为 `1`。 -/
theorem one_le_bitsRat (q : ℚ) : 1 ≤ bitsRat q := by
  unfold bitsRat
  have hden : 1 ≤ q.den.size := Nat.size_pos.mpr q.den_pos
  omega

/-- 矩阵的最大分量位长不超过输入尺度。 -/
theorem bitsMatrix_entry_le_inputMaxBits {n p r0 : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (C : Matrix (Fin p) (Fin n) ℚ) (L0 : Matrix (Fin r0) (Fin n) ℚ) :
    BitsMatrix A ≤ inputMaxBits A C L0 ∧
      BitsMatrix C ≤ inputMaxBits A C L0 ∧
      BitsMatrix L0 ≤ inputMaxBits A C L0 := by
  unfold inputMaxBits
  exact ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

/-- Claim 01.01.02.5：有理输入尺度的基本比较。 -/
theorem inputScaleBounds {n p r0 : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℚ) (C : Matrix (Fin p) (Fin n) ℚ)
    (L0 : Matrix (Fin r0) (Fin n) ℚ) :
    n ≤ n * n ∧ n * n ≤ inputBits A C L0 ∧
      inputMaxBits A C L0 ≤ inputBits A C L0 ∧
      inputBits A C L0 ≤
        2 * (n * n + p * n + r0 * n) * inputMaxBits A C L0 := by
  classical
  let N : ℕ := n * n + p * n + r0 * n
  have hA : n * n ≤ bitsMatrix A := by
    calc
      n * n = ∑ i : Fin n, ∑ j : Fin n, (1 : ℕ) := by
        simp [Finset.sum_const, Finset.card_univ, Nat.mul_comm, Nat.mul_assoc]
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, bitsRat (A i j) := by
        refine Finset.sum_le_sum ?_
        intro i _
        refine Finset.sum_le_sum ?_
        intro j _
        exact one_le_bitsRat (A i j)
  have hC : p * n ≤ bitsMatrix C := by
    calc
      p * n = ∑ i : Fin p, ∑ j : Fin n, (1 : ℕ) := by
        simp [Finset.sum_const, Finset.card_univ, Nat.mul_comm, Nat.mul_assoc]
      _ ≤ ∑ i : Fin p, ∑ j : Fin n, bitsRat (C i j) := by
        refine Finset.sum_le_sum ?_
        intro i _
        refine Finset.sum_le_sum ?_
        intro j _
        exact one_le_bitsRat (C i j)
  have hL : r0 * n ≤ bitsMatrix L0 := by
    calc
      r0 * n = ∑ i : Fin r0, ∑ j : Fin n, (1 : ℕ) := by
        simp [Finset.sum_const, Finset.card_univ, Nat.mul_comm, Nat.mul_assoc]
      _ ≤ ∑ i : Fin r0, ∑ j : Fin n, bitsRat (L0 i j) := by
        refine Finset.sum_le_sum ?_
        intro i _
        refine Finset.sum_le_sum ?_
        intro j _
        exact one_le_bitsRat (L0 i j)
  have hInputLower : n * n ≤ inputBits A C L0 := by
    unfold inputBits
    omega
  have hmaxA := bitsMatrix_entry_le_inputMaxBits A C L0
  have hmaxC := hmaxA.2.1
  have hmaxL := hmaxA.2.2
  have hBitsRatBound (q : ℚ) : bitsRat q ≤ 2 * BitsRat q := by
    unfold bitsRat BitsRat
    omega
  have hBitsMatrixBound {m : ℕ} (M : Matrix (Fin m) (Fin n) ℚ)
      (hMax : BitsMatrix M ≤ inputMaxBits A C L0) :
      bitsMatrix M ≤ 2 * (m * n) * inputMaxBits A C L0 := by
    have hEntry : ∀ i j, bitsRat (M i j) ≤ 2 * inputMaxBits A C L0 := by
      intro i j
      have hinner : BitsRat (M i j) ≤
          Finset.univ.sup (fun j : Fin n => BitsRat (M i j)) :=
        Finset.le_sup (s := Finset.univ)
          (f := fun j : Fin n => BitsRat (M i j)) (Finset.mem_univ j)
      have houter : Finset.univ.sup (fun j : Fin n => BitsRat (M i j)) ≤ BitsMatrix M := by
        simpa [BitsMatrix] using
          (Finset.le_sup (s := Finset.univ)
            (f := fun i : Fin m => Finset.univ.sup (fun j : Fin n => BitsRat (M i j)))
            (Finset.mem_univ i))
      have hbj : BitsRat (M i j) ≤ inputMaxBits A C L0 := (hinner.trans houter).trans hMax
      have := hBitsRatBound (M i j)
      omega
    calc
      bitsMatrix M = ∑ i : Fin m, ∑ j : Fin n, bitsRat (M i j) := rfl
      _ ≤ ∑ i : Fin m, ∑ j : Fin n, (2 * inputMaxBits A C L0) := by
        exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hEntry i j))
      _ = 2 * (m * n) * inputMaxBits A C L0 := by
        simp [Finset.sum_const, Finset.card_univ, Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]
  have hAup := hBitsMatrixBound A hmaxA.1
  have hCup := hBitsMatrixBound C hmaxC
  have hLup := hBitsMatrixBound L0 hmaxL
  have hInputUpper : inputBits A C L0 ≤
      2 * (n * n + p * n + r0 * n) * inputMaxBits A C L0 := by
    unfold inputBits
    calc
      bitsMatrix A + bitsMatrix C + bitsMatrix L0
          ≤ 2 * (n * n) * inputMaxBits A C L0
            + 2 * (p * n) * inputMaxBits A C L0
            + 2 * (r0 * n) * inputMaxBits A C L0 := by
              exact add_le_add (add_le_add hAup hCup) hLup
      _ = 2 * (n * n + p * n + r0 * n) * inputMaxBits A C L0 := by ring
  have hInputMaxUpper : inputMaxBits A C L0 ≤ inputBits A C L0 := by
    have hA' : BitsMatrix A ≤ inputBits A C L0 := by
      calc BitsMatrix A ≤ bitsMatrix A := BitsMatrix_le_bitsMatrix A
        _ ≤ inputBits A C L0 := by unfold inputBits; omega
    have hC' : BitsMatrix C ≤ inputBits A C L0 := by
      calc BitsMatrix C ≤ bitsMatrix C := BitsMatrix_le_bitsMatrix C
        _ ≤ inputBits A C L0 := by unfold inputBits; omega
    have hL' : BitsMatrix L0 ≤ inputBits A C L0 := by
      calc BitsMatrix L0 ≤ bitsMatrix L0 := BitsMatrix_le_bitsMatrix L0
        _ ≤ inputBits A C L0 := by unfold inputBits; omega
    unfold inputMaxBits
    exact max_le hA' (max_le hC' hL')
  have hn2 : n ≤ n * n := by
    calc n = n * 1 := (Nat.mul_one n).symm
      _ ≤ n * n := Nat.mul_le_mul_left n hn
  refine ⟨hn2, hInputLower, hInputMaxUpper, hInputUpper⟩

end Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.InputEncoding
