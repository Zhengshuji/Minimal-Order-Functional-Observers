import Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.R02_04_02_InputCompressionBounds.Main
import Q1.Section03_ParametricComplexity.Subsection01_SizeBounds.R03_01_02_CoefficientSize.WindowModel
import Q1.Section03_ParametricComplexity.Subsection01_SizeBounds.R03_01_02_CoefficientSize.MinorLambdaCoeff

/-!
`Q1/Section03_ParametricComplexity/Subsection01_SizeBounds/R03_01_02_CoefficientSize/RatPencil.lean`

**结论 20(3) 的 r=0 分支：有理矩阵束、清分母与 `22 n³L` 系数界。**

`r = 0` 时 `X,G` 不再是变量而是**有理矩阵**，矩阵束是

  `P(λ) = λ H − H_A`，`(P i j) = C (H i j) * X − C (H_A i j) ∈ ℚ[λ]`。

本文件补上 `MinorLambdaCoeff`（变量矩阵束的 λ-系数）在 r=0 时的对应物：

* `ratPencil H HA`：有理矩阵束 `λ H − H_A`，`Polynomial ℚ` 系数；
* `intPencil H HA`：整数矩阵束，`Polynomial ℤ` 系数（`H, H_A` 为整数矩阵）；
* `prod_fin_affine_coeff_abs_lt`：`∏ᵢ (C aᵢ·X − C bᵢ)` 的每个 λ-系数
  绝对值 `< 2^(k·B + k + 1)`（`|aᵢ|, |bᵢ| < 2^B`）；
* `bitLenInt_sum_le_of_abs_lt`：`m` 个 `< 2^b` 的整数之和位长 `≤ b + size m`；
* `intPencil_minor_coeff_bitLen_le`：**整数数据**的 ω×ω 子式的每个 λ-系数
  `bitLenInt ≤ 22 n³L`（`h(H) ≤ 18n²L`、`h(H_A) ≤ 20n²L`、`ω ≤ n`、`1 ≤ n`、
  `4 ≤ L`）；
* `det_eq_div_pow_of_intCast_smul`：**通用清分母引理**——若整数矩阵 `Mnum`
  与有理矩阵 `M` 逐项满足 `(Mnum i j : ℚ) = d * M i j`，则
  `M.det = (Mnum.det : ℚ) / d ^ card`；
* `intPencil_window_gramEntry_bitLen_le_47`：把 λ-系数作为窗口矩阵的 `c`
  接进 `windowZ_gramEntry_bitLen_le_47`，得 `ZᵀZ` 条目 `≤ 47 n³L`。

**诚实边界。** `22 n³L` 是对**已清分母的整数系数**成立的界。对任意有理输入，
若只假设 `bitLenRat (H i j) ≤ 18n²L`（分子的位长而非“已按公分母放大”的位长），
`22 n³L` 并不成立（不同项的分母相乘会把系数位长放大到 `ω·h` 以上，
见 `docs/.../TODO_LEAN.md` 中本条缺口说明）；因此本文件把有理输入的情形归结为
`det_eq_div_pow_of_intCast_smul` 的精确等式，把常数界留给“已清分母/整数数据”的
`intPencil_minor_coeff_bitLen_le`。二者合起来是 r=0 分支的完整桥，但常数不能无条件搬用。

无 `sorry`、无 `admit`、无新公理。
-/

set_option maxHeartbeats 1200000

open Matrix Polynomial

open Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.RationalBasis

open Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.InputCompressionBounds

namespace Q1.Section03_ParametricComplexity.Subsection01_SizeBounds.CoefficientSize


/-! ## 1.  有理矩阵束与整数矩阵束 -/

/-- **r=0 的有理矩阵束** `P(λ) = λ H − H_A`，系数在 `Polynomial ℚ` 中。 -/
noncomputable def ratPencil {q k : ℕ} (H HA : Matrix (Fin q) (Fin k) ℚ) :
    Matrix (Fin q) (Fin k) (Polynomial ℚ) :=
  fun i j => Polynomial.C (H i j) * Polynomial.X - Polynomial.C (HA i j)

/-- 整数矩阵束 `P(λ) = λ H − H_A`，系数在 `Polynomial ℤ` 中；它是 r=0 数据
清分母后的对象。 -/
noncomputable def intPencil {q k : ℕ} (H HA : Matrix (Fin q) (Fin k) ℤ) :
    Matrix (Fin q) (Fin k) (Polynomial ℤ) :=
  fun i j => Polynomial.C (H i j) * Polynomial.X - Polynomial.C (HA i j)

/-! ## 2.  线性因子的 λ-系数 -/

/-- `p * (C a * X - C b)` 的常数项系数：`-b * (p.coeff 0)`。 -/
theorem coeff_mul_affine_zero (p : Polynomial ℤ) (a b : ℤ) :
    (p * (C a * X - C b)).coeff 0 = -b * p.coeff 0 := by
  have h : p * (C a * X - C b) = C a * (p * X) - C b * p := by ring
  rw [h, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    Polynomial.coeff_mul_X_zero]
  ring

/-- `p * (C a * X - C b)` 的 `t+1` 次系数：`a * (p.coeff t) - b * (p.coeff (t+1))`。 -/
theorem coeff_mul_affine_succ (p : Polynomial ℤ) (a b : ℤ) (t : ℕ) :
    (p * (C a * X - C b)).coeff (t + 1) = a * p.coeff t - b * p.coeff (t + 1) := by
  have h : p * (C a * X - C b) = C a * (p * X) - C b * p := by ring
  rw [h, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    Polynomial.coeff_mul_X]

/-! ## 3.  乘积的系数界 -/

/-- **`k` 个仿射因子的乘积的 λ-系数。** 若 `|a i|, |b i| < 2^B`，则
`∏ᵢ (C (a i) * X - C (b i))` 的每个 λ-系数的绝对值 `< 2^(k·B + k + 1)`。 -/
theorem prod_fin_affine_coeff_abs_lt {k : ℕ} (a b : Fin k → ℤ) {B : ℕ}
    (ha : ∀ i, |a i| < (2 : ℤ) ^ B) (hb : ∀ i, |b i| < (2 : ℤ) ^ B) :
    ∀ t : ℕ, |(∏ i : Fin k, (C (a i) * X - C (b i))).coeff t|
      < (2 : ℤ) ^ (k * B + k + 1) := by
  revert a b
  induction k with
  | zero =>
      intro a b ha hb t
      rw [Fin.prod_univ_zero, Polynomial.coeff_one]
      split_ifs with ht
      · norm_num
      · norm_num
  | succ k ih =>
      intro a b ha hb t
      rw [Fin.prod_univ_succ]
      set rest : Polynomial ℤ := ∏ i : Fin k, (C (a i.succ) * X - C (b i.succ)) with hrest_def
      have hrest : ∀ u : ℕ, |rest.coeff u| < (2 : ℤ) ^ (k * B + k + 1) := by
        intro u
        rw [hrest_def]
        exact ih (fun i => a i.succ) (fun i => b i.succ)
          (fun i => ha i.succ) (fun i => hb i.succ) u
      rw [mul_comm]
      cases t with
      | zero =>
          rw [coeff_mul_affine_zero]
          calc |(-b 0) * rest.coeff 0| = |b 0| * |rest.coeff 0| := by rw [abs_mul, abs_neg]
            _ < (2 : ℤ) ^ B * (2 : ℤ) ^ (k * B + k + 1) :=
                mul_lt_mul'' (hb 0) (hrest 0) (abs_nonneg _) (abs_nonneg _)
            _ = (2 : ℤ) ^ (B + (k * B + k + 1)) := by rw [← pow_add]
            _ ≤ (2 : ℤ) ^ ((k + 1) * B + (k + 1) + 1) := by
                apply pow_le_pow_right₀ (by norm_num)
                nlinarith
      | succ u =>
          rw [coeff_mul_affine_succ]
          calc |a 0 * rest.coeff u - b 0 * rest.coeff (u + 1)|
              ≤ |a 0 * rest.coeff u| + |b 0 * rest.coeff (u + 1)| := abs_sub _ _
            _ = |a 0| * |rest.coeff u| + |b 0| * |rest.coeff (u + 1)| := by
                rw [abs_mul, abs_mul]
            _ < (2 : ℤ) ^ B * (2 : ℤ) ^ (k * B + k + 1)
                + (2 : ℤ) ^ B * (2 : ℤ) ^ (k * B + k + 1) :=
                add_lt_add
                  (mul_lt_mul'' (ha 0) (hrest u) (abs_nonneg _) (abs_nonneg _))
                  (mul_lt_mul'' (hb 0) (hrest (u + 1)) (abs_nonneg _) (abs_nonneg _))
            _ = 2 * ((2 : ℤ) ^ B * (2 : ℤ) ^ (k * B + k + 1)) := by ring
            _ = (2 : ℤ) * (2 : ℤ) ^ (B + (k * B + k + 1)) := by rw [← pow_add]
            _ = (2 : ℤ) ^ ((B + (k * B + k + 1)) + 1) := by rw [pow_succ]; ring
            _ = (2 : ℤ) ^ ((k + 1) * B + (k + 1) + 1) := by
                congr 1
                ring

/-! ## 4.  整数和的对数位长界 -/

/-- **`m` 个 `< 2^b` 的整数之和位长 `≤ b + size m`。**（与
`GramBitLength.bitLenInt_sum_mul_le_rows` 同一“对数而非线性”的计数方式。） -/
theorem bitLenInt_sum_le_of_abs_lt {ι : Type*} (s : Finset ι) (f : ι → ℤ) {b : ℕ}
    (h : ∀ i ∈ s, |f i| < (2 : ℤ) ^ b) :
    bitLenInt (s.sum f) ≤ b + Nat.size s.card := by
  rw [bitLenInt_le_iff]
  have hterm : ∀ i ∈ s, (f i).natAbs < 2 ^ b := by
    intro i hi
    have hlt : ((f i).natAbs : ℤ) < (2 : ℤ) ^ b := by
      rw [← Int.abs_eq_natAbs]
      exact h i hi
    exact_mod_cast hlt
  have hsum : (s.sum f).natAbs ≤ s.card * 2 ^ b := by
    calc (s.sum f).natAbs ≤ ∑ i ∈ s, (f i).natAbs := Int.natAbs_sum_le s f
      _ ≤ ∑ _i ∈ s, 2 ^ b := Finset.sum_le_sum (fun i hi => le_of_lt (hterm i hi))
      _ = s.card * 2 ^ b := by simp
  calc (s.sum f).natAbs ≤ s.card * 2 ^ b := hsum
    _ < 2 ^ (Nat.size s.card) * 2 ^ b :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self _) (by positivity)
    _ = 2 ^ (Nat.size s.card + b) := (Nat.pow_add _ _ _).symm
    _ = 2 ^ (b + Nat.size s.card) := by rw [Nat.add_comm]

/-! ## 5.  整数矩阵束的 ω×ω 子式的 λ-系数位长 `≤ 22 n³L` -/

/-- **结论 20(3) / 附录 A 结论 30（整数数据）：`λH − H_A` 的极大子式系数的位长。**
设 `H, H_A` 是整数矩阵，`h(H) ≤ 18n²L`、`h(H_A) ≤ 20n²L`（按 `bitLenInt`），
`ω ≤ n`、`1 ≤ n`、`4 ≤ L`。则每个 λ-系数经 Leibniz 展开为至多 `ω!` 个乘积系数之和，
每个乘积系数 `< 2^(ω·20n²L + ω + 1)`，故总位长
`≤ 20n³L + n + n² + 2 ≤ 22 n³ L`。 -/
theorem intPencil_minor_coeff_bitLen_le {q k ω n L : ℕ}
    (H HA : Matrix (Fin q) (Fin k) ℤ) (r : Fin ω → Fin q) (c : Fin ω → Fin k) (t : ℕ)
    (hH : ∀ i j, bitLenInt (H i j) ≤ 18 * n ^ 2 * L)
    (hHA : ∀ i j, bitLenInt (HA i j) ≤ 20 * n ^ 2 * L)
    (hω : ω ≤ n) (hn : 1 ≤ n) (hL4 : 4 ≤ L) :
    bitLenInt (((intPencil H HA).submatrix r c).det.coeff t) ≤ 22 * n ^ 3 * L := by
  classical
  set A : Matrix (Fin ω) (Fin ω) (Polynomial ℤ) := (intPencil H HA).submatrix r c with hA
  -- 每个条目的两个系数都 `< 2^(20 n² L)`
  have hB18 : ∀ i j, |H i j| < (2 : ℤ) ^ (18 * n ^ 2 * L) :=
    fun i j => abs_lt_two_pow_of_bitLenInt_le (hH i j)
  have hB20 : ∀ i j, |HA i j| < (2 : ℤ) ^ (20 * n ^ 2 * L) :=
    fun i j => abs_lt_two_pow_of_bitLenInt_le (hHA i j)
  have hexp : 18 * n ^ 2 * L ≤ 20 * n ^ 2 * L := by nlinarith
  have hle18 : ∀ i j, |H i j| < (2 : ℤ) ^ (20 * n ^ 2 * L) := by
    intro i j
    refine lt_of_lt_of_le (hB18 i j) ?_
    have : (2 : ℕ) ^ (18 * n ^ 2 * L) ≤ (2 : ℕ) ^ (20 * n ^ 2 * L) :=
      Nat.pow_le_pow_right (by norm_num) hexp
    exact_mod_cast this
  -- 系数 = 按 Leibniz 展开后逐排列的乘积系数之和
  have hcoeff : A.det.coeff t
      = ∑ σ : Equiv.Perm (Fin ω), ((σ.sign : ℤˣ) : ℤ) *
          ((∏ i : Fin ω, A (σ i) i).coeff t) := by
    rw [hA, Matrix.det_apply', ← Polynomial.lcoeff_apply]
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro σ _
    rw [Polynomial.lcoeff_apply]
    have hc : ((((σ.sign : ℤˣ) : ℤ) : Polynomial ℤ))
        = Polynomial.C (((σ.sign : ℤˣ) : ℤ)) :=
      (map_intCast (Polynomial.C : ℤ →+* Polynomial ℤ) _).symm
    rw [hc, Polynomial.coeff_C_mul]
  -- 每个排列的乘积系数绝对值 `< 2^(ω·20n²L + ω + 1)`
  have hterm : ∀ σ : Equiv.Perm (Fin ω),
      |((σ.sign : ℤˣ) : ℤ) * ((∏ i : Fin ω, A (σ i) i).coeff t)|
        < (2 : ℤ) ^ (ω * (20 * n ^ 2 * L) + ω + 1) := by
    intro σ
    have hprod : (∏ i : Fin ω, A (σ i) i)
        = ∏ i : Fin ω,
            (Polynomial.C (H (r (σ i)) (c i)) * Polynomial.X
              - Polynomial.C (HA (r (σ i)) (c i))) := rfl
    have hbound := prod_fin_affine_coeff_abs_lt
      (fun i : Fin ω => H (r (σ i)) (c i))
      (fun i : Fin ω => HA (r (σ i)) (c i))
      (fun i => hle18 (r (σ i)) (c i))
      (fun i => hB20 (r (σ i)) (c i)) t
    rw [hprod]
    have hsign : |((σ.sign : ℤˣ) : ℤ)| = 1 := by
      rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]
    rw [abs_mul, hsign, one_mul]
    exact hbound
  rw [hcoeff]
  have hb := bitLenInt_sum_le_of_abs_lt
    (Finset.univ : Finset (Equiv.Perm (Fin ω)))
    (fun σ : Equiv.Perm (Fin ω) =>
      ((σ.sign : ℤˣ) : ℤ) * ((∏ i : Fin ω, A (σ i) i).coeff t))
    (b := ω * (20 * n ^ 2 * L) + ω + 1) (fun σ _ => hterm σ)
  simp only [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hb
  -- 算术：`ω·20n²L + ω + 1 + size(ω!) ≤ 22 n³ L`
  have hfac : Nat.size (ω.factorial) ≤ n * n + 1 := by
    have h1 : bitLenInt (ω.factorial : ℤ) ≤ ω * ω.size + 1 := bitLenInt_factorial_le ω
    rw [bitLenInt_natCast] at h1
    have hsize : ω.size ≤ n := le_trans (Nat.size_le_size hω) (nat_size_le_self n)
    have h2 : ω * ω.size ≤ n * n := Nat.mul_le_mul hω hsize
    omega
  have hmain : ω * (20 * n ^ 2 * L) + ω + 1 + (n * n + 1) ≤ 22 * n ^ 3 * L := by
    have hωB : ω * (20 * n ^ 2 * L) ≤ 20 * n ^ 3 * L := by
      calc ω * (20 * n ^ 2 * L) ≤ n * (20 * n ^ 2 * L) := Nat.mul_le_mul_right _ hω
        _ = 20 * n ^ 3 * L := by ring
    have hsmall : n + n ^ 2 + 2 ≤ 2 * n ^ 3 * L := by
      have h4 : 4 ≤ n ^ 3 * L := by
        have h1 : 1 ≤ n ^ 3 := by nlinarith
        calc 4 ≤ 1 * L := by simpa using hL4
          _ ≤ n ^ 3 * L := Nat.mul_le_mul h1 (le_refl L)
      have hquad : n + n ^ 2 + 2 ≤ 4 * n ^ 3 := by
        rcases Nat.eq_or_lt_of_le hn with h | h
        · subst h; norm_num
        · have h2 : 2 ≤ n := h
          nlinarith [sq_nonneg (n : ℤ), sq_nonneg ((n : ℤ) - 1)]
      nlinarith
    nlinarith [hωB, hsmall]
  calc bitLenInt (∑ σ : Equiv.Perm (Fin ω),
        ((σ.sign : ℤˣ) : ℤ) * ((∏ i : Fin ω, A (σ i) i).coeff t))
      ≤ ω * (20 * n ^ 2 * L) + ω + 1 + Nat.size (ω.factorial) := hb
    _ ≤ ω * (20 * n ^ 2 * L) + ω + 1 + (n * n + 1) := Nat.add_le_add_left hfac _
    _ ≤ 22 * n ^ 3 * L := hmain

/-! ## 6.  通用清分母引理 -/

/-- **有理矩阵 det 的清分母引理。** 若整数矩阵 `Mnum` 与有理矩阵 `M` 逐项满足
`(Mnum i j : ℚ) = d * M i j`（`d ≠ 0`），则
`M.det = (Mnum.det : ℚ) / d ^ Fintype.card N`。

这是“清分母后等于整数子式 / 公分母”的可复用形式：
`Mnum` 是 `d` 倍 `M` 的整数分子矩阵。 -/
theorem det_eq_div_pow_of_intCast_smul {N : Type*} [Fintype N] [DecidableEq N]
    (M : Matrix N N ℚ) (Mnum : Matrix N N ℤ) (d : ℚ) (hd : d ≠ 0)
    (h : ∀ i j, (Mnum i j : ℚ) = d * M i j) :
    M.det = (Mnum.det : ℚ) / d ^ Fintype.card N := by
  have hmap : Mnum.map (Int.castRingHom ℚ) = d • M := by
    ext i j
    rw [Matrix.map_apply, Matrix.smul_apply]
    change ((Mnum i j : ℤ) : ℚ) = d • M i j
    rw [h i j, smul_eq_mul]
  have hdet : (Mnum.det : ℚ) = (d • M).det := by
    rw [← hmap]
    exact RingHom.map_det (Int.castRingHom ℚ) Mnum
  rw [hdet, Matrix.det_smul]
  field_simp

/-! ## 6b.  有理矩阵束的清分母恒等式 -/

/-- **清分母后的整数矩阵束。** `H = Hnum/dH`、`H_A = HAnum/dHA`，故把整个子式乘
`(dH·dHA)^ω` 后，第 `(i,j)` 个条目变成 `C (dHA·Hnum) * X - C (dH·HAnum)`
—— 系数为整数。 -/
noncomputable def clearedPencil {q k : ℕ} (H HA : Matrix (Fin q) (Fin k) ℚ) :
    Matrix (Fin q) (Fin k) (Polynomial ℤ) :=
  fun i j =>
    Polynomial.C (((HA.den : ℤ) * H.num i j)) * Polynomial.X
      - Polynomial.C (((H.den : ℤ) * HA.num i j))

/-- **结论 20(3) / 附录 A 结论 30 的清分母恒等式。**
`clearedPencil` 是乘以 `d = H.den * HA.den` 后的有理矩阵束，因此 ω×ω 子式上
`map cast clearedDet = C (d^ω) * ratDet`，逐 λ-系数即

  `(整数系数 t : ℚ) = (dH·dHA)^ω * (有理系数 t)`。

r=0 时这就是“极大子式的 λ-系数经清分母后等于整数子式的系数 / 公分母^ω”。 -/
theorem ratPencil_minor_coeff_eq_cleared {q k ω : ℕ}
    (H HA : Matrix (Fin q) (Fin k) ℚ) (r : Fin ω → Fin q) (c : Fin ω → Fin k) (t : ℕ) :
    ((((clearedPencil H HA).submatrix r c).det.coeff t : ℤ) : ℚ)
      = ((H.den : ℚ) * (HA.den : ℚ)) ^ ω *
          (((ratPencil H HA).submatrix r c).det.coeff t) := by
  have hH : ∀ i j, ((H.num i j : ℚ)) = (H.den : ℚ) * H i j := fun i j => mat_num_eq_den_mul H i j
  have hHA : ∀ i j, ((HA.num i j : ℚ)) = (HA.den : ℚ) * HA i j :=
    fun i j => mat_num_eq_den_mul HA i j
  have hmap : ((clearedPencil H HA).submatrix r c).map (Polynomial.map (Int.castRingHom ℚ))
      = Polynomial.C ((H.den : ℚ) * (HA.den : ℚ)) • ((ratPencil H HA).submatrix r c) := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.map_apply, Matrix.submatrix_apply, Matrix.smul_apply]
    rw [smul_eq_mul]
    simp only [clearedPencil, ratPencil, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X]
    have e1 : (Int.castRingHom ℚ) ((HA.den : ℤ) * H.num (r i) (c j))
        = (HA.den : ℚ) * (H.num (r i) (c j) : ℚ) := by
      rw [map_mul]; norm_num
    have e2 : (Int.castRingHom ℚ) ((H.den : ℤ) * HA.num (r i) (c j))
        = (H.den : ℚ) * (HA.num (r i) (c j) : ℚ) := by
      rw [map_mul]; norm_num
    rw [e1, e2, hH (r i) (c j), hHA (r i) (c j)]
    rw [mul_sub]
    rw [show Polynomial.C (↑H.den * ↑HA.den)
          * (Polynomial.C (H (r i) (c j)) * Polynomial.X)
          = (Polynomial.C (↑H.den * ↑HA.den) * Polynomial.C (H (r i) (c j)))
              * Polynomial.X from by ring]
    simp only [← Polynomial.C_mul]
    rw [show (↑HA.den : ℚ) * ((↑H.den : ℚ) * H (r i) (c j))
          = ((↑H.den : ℚ) * (↑HA.den : ℚ)) * H (r i) (c j) from by ring,
        show (↑H.den : ℚ) * ((↑HA.den : ℚ) * HA (r i) (c j))
          = ((↑H.den : ℚ) * (↑HA.den : ℚ)) * HA (r i) (c j) from by ring]

  have hmapdet : Polynomial.map (Int.castRingHom ℚ) (((clearedPencil H HA).submatrix r c).det)
      = (((clearedPencil H HA).submatrix r c).map
          (Polynomial.map (Int.castRingHom ℚ))).det :=
    RingHom.map_det (Polynomial.mapRingHom (Int.castRingHom ℚ)) _
  have hdet : Polynomial.map (Int.castRingHom ℚ) (((clearedPencil H HA).submatrix r c).det)
      = Polynomial.C (((H.den : ℚ) * (HA.den : ℚ)) ^ ω) *
          ((ratPencil H HA).submatrix r c).det := by
    rw [hmapdet, hmap, Matrix.det_smul, Fintype.card_fin]
    congr 1
    exact (map_pow Polynomial.C _ _).symm
  have key := congrArg (fun p : Polynomial ℚ => p.coeff t) hdet
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_map] at key
  exact key

/-! ## 7.  接到窗口矩阵 `Z` -/

/-- **结论 20(3)（r=0，整数数据）：`ZᵀZ` 条目位长 `≤ 47 n³L`。**
把每个极大子式的 λ-系数取作窗口矩阵的系数数组 `c`（即 r=0 时 `Z` 的来源），
由 `intPencil_minor_coeff_bitLen_le` 得 `c` 的条目 `≤ 22n³L`，再用
`windowZ_gramEntry_bitLen_le_47`。这里 `r, c` 是任意 `s = C(q,ω)·C(k,ω)` 个
ω×ω 子式的选取（未要求穷尽所有子式）。 -/
theorem intPencil_window_gramEntry_bitLen_le_47 {q k ω n L : ℕ}
    (H HA : Matrix (Fin q) (Fin k) ℤ)
    (ri : Fin (q.choose ω * k.choose ω) → Fin ω → Fin q)
    (ci : Fin (q.choose ω * k.choose ω) → Fin ω → Fin k)
    (hq : q ≤ n) (hk : k ≤ n) (hω : ω ≤ n) (hn : 1 ≤ n) (hL4 : 4 ≤ L)
    (hH : ∀ i j, bitLenInt (H i j) ≤ 18 * n ^ 2 * L)
    (hHA : ∀ i j, bitLenInt (HA i j) ≤ 20 * n ^ 2 * L) (t t' : Fin (2 * ω)) :
    bitLenInt (((windowZ (q.choose ω * k.choose ω) ω
        (fun i s => ((intPencil H HA).submatrix (ri i) (ci i)).det.coeff s))ᵀ *
      windowZ (q.choose ω * k.choose ω) ω
        (fun i s => ((intPencil H HA).submatrix (ri i) (ci i)).det.coeff s)) t t')
      ≤ 47 * n ^ 3 * L :=
  windowZ_gramEntry_bitLen_le_47
    (fun i s => ((intPencil H HA).submatrix (ri i) (ci i)).det.coeff s)
    hq hk hω hn hL4
    (fun i s => intPencil_minor_coeff_bitLen_le H HA (ri i) (ci i) s hH hHA hω hn hL4) t t'


end Q1.Section03_ParametricComplexity.Subsection01_SizeBounds.CoefficientSize
