import Architect
import Mathlib
import Q1.Complexity.InputEncoding.Main
import Q1.Complexity.Rational.Proofs.BareissBase
import Q1.Complexity.Rational.Proofs.BitLength

/-!
# Bareiss 基础子式的位长界

本文件证明：小至任意阶的子式由 Leibniz 行列式界控制；在迁移的 Bareiss 定义下
给出子式元素的最大位长估计 `bitsInt_bMinor_le` 及其闭形式
`bitsInt_bMinor_le_size`。这是 02.05.01 §3.4 高度界的子式部分。
-/

namespace Q1.Complexity.Rational.Bareiss

open Matrix
open Q1.Complexity.InputEncoding
open scoped BigOperators

/-- 整数单位乘以整数不改变绝对值。 -/
theorem abs_intUnits_mul (u : ℤˣ) (x : ℤ) : |(u : ℤ) * x| = |x| := by
  have h : (u : ℤ) = 1 ∨ (u : ℤ) = -1 := by
    rcases Int.units_eq_one_or u with h | h
    · exact Or.inl (by rw [h]; rfl)
    · exact Or.inr (by rw [h]; rfl)
  rcases h with h | h <;> rw [h] <;> simp

/-- Leibniz 行列式界：若每个元素的绝对值不超过 `B`，则
`|det M| ≤ ω! * B^ω`。 -/
theorem abs_det_le_factorial_mul_pow {ω : ℕ} (M : Matrix (Fin ω) (Fin ω) ℤ) {B : ℤ}
    (hM : ∀ i j, |M i j| ≤ B) : |M.det| ≤ (ω.factorial : ℤ) * B ^ ω := by
  classical
  have hterm : ∀ σ : Equiv.Perm (Fin ω),
      |((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ∏ i, M (σ i) i| ≤ B ^ ω := by
    intro σ
    rw [abs_intUnits_mul]
    calc |∏ i, M (σ i) i| = ∏ i, |M (σ i) i| := Finset.abs_prod _ _
      _ ≤ ∏ _i : Fin ω, B :=
          Finset.prod_le_prod₀ (f := fun i => |M (σ i) i|) (g := fun _ => B)
            (fun i _ => abs_nonneg _) (fun i _ => hM (σ i) i)
      _ = B ^ ω := by simp
  have hsum : |∑ σ : Equiv.Perm (Fin ω),
      ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ∏ i, M (σ i) i|
      ≤ (ω.factorial : ℤ) * B ^ ω := by
    calc |∑ σ : Equiv.Perm (Fin ω),
            ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ∏ i, M (σ i) i|
        ≤ ∑ σ : Equiv.Perm (Fin ω),
            |((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ∏ i, M (σ i) i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin ω), B ^ ω := Finset.sum_le_sum (fun σ _ => hterm σ)
      _ = (ω.factorial : ℤ) * B ^ ω := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
          exact nsmul_eq_mul _ _
  rw [Matrix.det_apply']
  simpa only [Int.cast_id] using hsum

/-- 整数行列式的位长界：若每项绝对值小于 `2^b`，则
`bitsInt (det M) ≤ ω*b + bitsInt (ω!)`。 -/
theorem bitsInt_det_le {ω : ℕ} (M : Matrix (Fin ω) (Fin ω) ℤ) {b : ℕ}
    (hM : ∀ i j, |M i j| < (2 : ℤ) ^ b) :
    bitsInt M.det ≤ ω * b + bitsInt (ω.factorial) := by
  have hdet : |M.det| ≤ (ω.factorial : ℤ) * (2 : ℤ) ^ (b * ω) := by
    have h := abs_det_le_factorial_mul_pow M (B := (2 : ℤ) ^ b)
      (fun i j => le_of_lt (hM i j))
    rwa [← pow_mul] at h
  have hfac : (ω.factorial : ℤ) < (2 : ℤ) ^ bitsInt (ω.factorial) := by
    have h : ((ω.factorial : ℕ) : ℤ) <
        ((2 ^ (ω.factorial).size : ℕ) : ℤ) := by
      exact_mod_cast (Nat.lt_size_self ω.factorial)
    simpa [bitsInt] using h
  have hexp : bitsInt (ω.factorial) + b * ω = ω * b + bitsInt (ω.factorial) := by
    rw [Nat.mul_comm b ω, Nat.add_comm]
  have hlt : |M.det| < (2 : ℤ) ^ (ω * b + bitsInt (ω.factorial)) := by
    calc |M.det| ≤ (ω.factorial : ℤ) * (2 : ℤ) ^ (b * ω) := hdet
      _ < (2 : ℤ) ^ bitsInt (ω.factorial) * (2 : ℤ) ^ (b * ω) :=
          mul_lt_mul_of_pos_right hfac (by positivity)
      _ = (2 : ℤ) ^ (bitsInt (ω.factorial) + b * ω) := (pow_add _ _ _).symm
      _ = (2 : ℤ) ^ (ω * b + bitsInt (ω.factorial)) := by rw [hexp]
  rw [bitsInt_le_iff]
  have h1 : ((M.det.natAbs : ℕ) : ℤ) <
      ((2 ^ (ω * b + bitsInt (ω.factorial)) : ℕ) : ℤ) := by
    rw [← Int.abs_eq_natAbs]
    push_cast
    exact hlt
  exact_mod_cast h1

/-- 自然数幂的 `Nat.size` 上界。 -/
theorem nat_size_pow_le (a k : ℕ) : (a ^ k).size ≤ k * a.size + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.pow_succ]
      calc (a ^ k * a).size ≤ (a ^ k).size + a.size := nat_size_mul_le _ _
        _ ≤ k * a.size + 1 + a.size := Nat.add_le_add_right ih _
        _ = (k + 1) * a.size + 1 := by ring

/-- 阶乘的位长界 `bitsInt (n!) ≤ n * bitsInt n + 1`。 -/
theorem bitsInt_factorial_le (n : ℕ) :
    bitsInt (n.factorial : ℤ) ≤ n * bitsInt (n : ℤ) + 1 := by
  rw [Q1.Complexity.Rational.bitsInt_natCast]
  have hn : bitsInt (n : ℤ) = n.size := Q1.Complexity.Rational.bitsInt_natCast n
  rw [hn]
  calc (n.factorial).size ≤ (n ^ n).size :=
        Nat.size_le_size (Nat.factorial_le_pow n)
    _ ≤ n * n.size + 1 := nat_size_pow_le n n

/-- 阶乘位长对阶数的单调性。 -/
theorem bitsInt_factorial_mono {m n : ℕ} (h : m ≤ n) :
    bitsInt (m.factorial : ℤ) ≤ bitsInt (n.factorial : ℤ) := by
  rw [Q1.Complexity.Rational.bitsInt_natCast,
    Q1.Complexity.Rational.bitsInt_natCast]
  exact Nat.size_le_size (Nat.factorial_le h)

/-- 子式的位长界：`bitsInt (bMinor M r c) ≤ ω*b + bitsInt (ω!)`。 -/
theorem bitsInt_bMinor_le {N : ℕ} (M : Matrix (Fin N) (Fin N) ℤ) {ω : ℕ}
    (r c : Fin ω → Fin N) {b : ℕ} (hM : ∀ i j, |M i j| < (2 : ℤ) ^ b) :
    bitsInt (bMinor M r c) ≤ ω * b + bitsInt (ω.factorial) := by
  simpa [bMinor] using
    bitsInt_det_le (M.submatrix r c) (fun i j => hM (r i) (c j))

/-- 由 `ω ≤ N` 升级到统一矩阵阶数的子式高度界。 -/
theorem bitsInt_bMinor_le_factorial {N : ℕ} (M : Matrix (Fin N) (Fin N) ℤ) {ω : ℕ}
    (r c : Fin ω → Fin N) {b : ℕ} (hM : ∀ i j, |M i j| < (2 : ℤ) ^ b) (hω : ω ≤ N) :
    bitsInt (bMinor M r c) ≤ N * b + bitsInt (N.factorial) := by
  refine le_trans (bitsInt_bMinor_le M r c hM) ?_
  have h1 : ω * b ≤ N * b := Nat.mul_le_mul_right b hω
  have h2 := bitsInt_factorial_mono hω
  omega

/-- 子式高度界的闭形式 `N*b + N * bitsInt N + 1`。 -/
@[blueprint "bareiss.minorBits"
  (title := /-- 02.05.01 §3.4 Bareiss 子式高度界 -/)
  (statement := /-- 若整数 $N\times N$ 矩阵 $M$ 的每个元素绝对值小于 $2^b$，且 $\omega\le N$，则任意 $\omega\times\omega$ 子式满足 $\operatorname{bits}(\det M_{r,c})\le Nb+N\operatorname{bits}(N)+1$。 -/)
  (proof := /-- 使用 Leibniz 行列式界与阶乘位长估计，对 $\omega\le N$ 取统一上界。 -/)
  (hasProof := true) (latexEnv := "claim")]
theorem bitsInt_bMinor_le_size {N : ℕ} (M : Matrix (Fin N) (Fin N) ℤ) {ω : ℕ}
    (r c : Fin ω → Fin N) {b : ℕ} (hM : ∀ i j, |M i j| < (2 : ℤ) ^ b) (hω : ω ≤ N) :
    bitsInt (bMinor M r c) ≤ N * b + N * N.size + 1 := by
  refine le_trans (bitsInt_bMinor_le_factorial M r c hM hω) ?_
  have h := bitsInt_factorial_le N
  have hn : bitsInt (N : ℤ) = N.size := Q1.Complexity.Rational.bitsInt_natCast N
  rw [hn] at h
  omega

end Q1.Complexity.Rational.Bareiss
