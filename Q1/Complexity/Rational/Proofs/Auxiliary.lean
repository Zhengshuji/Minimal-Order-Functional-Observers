import Architect
import Q1.Complexity.Rational.Proofs.BitLength
import Q1.Complexity.Rational.Definitions

/-!
# 02.05.01 有理矩阵位长：辅助引理

提供有理数乘法/加法的逐项估计、转置，以及逐行清分母的位长
估计。证明保持为内部辅助引理，对外结论在 `Proofs/Bounds.lean`。
-/

namespace Q1.Complexity.Rational

open Matrix
open Q1.Complexity.InputEncoding
open scoped BigOperators

lemma BitsRat_mul_le (q₁ q₂ : ℚ) :
    BitsRat (q₁ * q₂) ≤ BitsRat q₁ + BitsRat q₂ :=
  BitsRat_mul q₁ q₂

lemma BitsRat_add_le (q₁ q₂ : ℚ) :
    BitsRat (q₁ + q₂) ≤ 1 + BitsRat q₁ + BitsRat q₂ :=
  BitsRat_add q₁ q₂

lemma BitsRat_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℚ) (B : ℕ)
    (hB : ∀ i ∈ s, BitsRat (f i) ≤ B) :
    BitsRat (∑ i ∈ s, f i) ≤ (s.card + 1) * (B + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [BitsRat_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
      have hfa := hB a (Finset.mem_insert_self a s)
      have hrest : ∀ i ∈ s, BitsRat (f i) ≤ B := fun i hi =>
        hB i (Finset.mem_insert_of_mem hi)
      have hrs := ih hrest
      calc
        BitsRat (f a + ∑ i ∈ s, f i)
            ≤ 1 + BitsRat (f a) + BitsRat (∑ i ∈ s, f i) := BitsRat_add_le _ _
        _ ≤ 1 + B + (s.card + 1) * (B + 1) := by omega
        _ = (s.card + 1 + 1) * (B + 1) := by ring

lemma bitsMatrix_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ) :
    bitsMatrix Mᵀ = bitsMatrix M := by
  unfold bitsMatrix
  conv_lhs => rw [Finset.sum_comm]
  simp [Matrix.transpose_apply]

lemma rowDen_dvd {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ) (i : Fin m) (j : Fin n) :
    (M i j).den ∣ rowDen M i :=
  Finset.dvd_lcm (Finset.mem_univ j)

lemma rowDen_size_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ) (i : Fin m) (hn : 0 < n) :
    (rowDen M i).size ≤ n * BitsMatrix M := by
  classical
  let d : Fin n → ℕ := fun j => (M i j).den
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hprodpos : 0 < ∏ j : Fin n, d j :=
    Finset.prod_pos (fun j _ => (M i j).den_pos)
  have hlcm : rowDen M i ∣ ∏ j : Fin n, d j := by
    refine Finset.lcm_dvd ?_
    intro j _
    exact Finset.dvd_prod_of_mem (fun j : Fin n => (M i j).den) (Finset.mem_univ j)
  have hsize1 : (rowDen M i).size ≤ (∏ j : Fin n, d j).size :=
    nat_size_le_size_of_dvd hprodpos hlcm
  have hsize2 : (∏ j : Fin n, d j).size ≤ ∑ j : Fin n, (d j).size :=
    nat_size_prod_le (Finset.univ : Finset (Fin n)) d Finset.univ_nonempty
  have hsum : (∑ j : Fin n, (d j).size) ≤ n * BitsMatrix M := by
    calc
      (∑ j : Fin n, (d j).size) ≤ ∑ j : Fin n, BitsMatrix M := by
        refine Finset.sum_le_sum ?_
        intro j _
        exact (le_max_right _ _).trans (BitsRat_entry_le_BitsMatrix M i j)
      _ = n * BitsMatrix M := by simp
  exact hsize1.trans (hsize2.trans hsum)

lemma rowDen_pos {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ) (i : Fin m) (hn : 0 < n) :
    0 < rowDen M i := by
  classical
  let d : Fin n → ℕ := fun j => (M i j).den
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hprodpos : 0 < ∏ j : Fin n, d j :=
    Finset.prod_pos (fun j _ => (M i j).den_pos)
  have hlcm : rowDen M i ∣ ∏ j : Fin n, d j := by
    refine Finset.lcm_dvd ?_
    intro j _
    exact Finset.dvd_prod_of_mem (fun j : Fin n => (M i j).den) (Finset.mem_univ j)
  exact Nat.pos_of_dvd_of_pos hlcm hprodpos

lemma rowClear_eq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ) (i : Fin m) (j : Fin n) :
    ((rowClear M i j : ℤ) : ℚ) = M i j * (rowDen M i : ℚ) := by
  classical
  have hdvd : (M i j).den ∣ rowDen M i := rowDen_dvd M i j
  have hrowNat : rowDen M i =
      (rowDen M i / (M i j).den) * (M i j).den := by
    simpa [mul_comm] using (Nat.div_mul_cancel hdvd).symm
  have hrow : (rowDen M i : ℚ) =
      ((rowDen M i / (M i j).den : ℕ) : ℚ) * ((M i j).den : ℚ) := by
    exact_mod_cast hrowNat
  have hnum : M i j * ((M i j).den : ℚ) = ((M i j).num : ℚ) :=
    Rat.mul_den_eq_num (M i j)
  unfold rowClear
  rw [Int.cast_mul, Int.cast_natCast, hrow]
  rw [← hnum]
  ring

end Q1.Complexity.Rational
