import Architect
import Q1.Complexity.InputEncoding.Internal.Bounds
import Q1.Complexity.InputEncoding.Proofs.Bounds

namespace Q1.Complexity.InputEncoding

open Polynomial

/-- Claim 01.01.02.5：有理输入尺度的基本比较。 -/
@[blueprint "bits.scale"
  (title := /-- 01.01.02 §3.5 输入尺度 -/)
  (statement := /-- 对有理输入，若 $n\ge1$，则 $n\le n^2\le\mathcal L$ 且 $B\le\mathcal L\le2(n^2+pn+r_0n)B$。 -/)
  (proof := /-- 每个正分母至少一位，系统矩阵贡献平方项。每个元素的分子与分母各至多贡献最大位长，按元素数求和。 -/)
  (hasProof := true) (latexEnv := "proposition")]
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

-- 01.01.02.5 · 用原定理检查独立陈述的完整类型。
example : inputScaleBounds_statement := @inputScaleBounds

end Q1.Complexity.InputEncoding
