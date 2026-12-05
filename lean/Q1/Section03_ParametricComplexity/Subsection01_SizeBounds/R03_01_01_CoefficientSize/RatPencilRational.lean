import Q1.Section03_ParametricComplexity.Subsection01_SizeBounds.R03_01_01_CoefficientSize.RatPencil

/-!
`Q1/Section03_ParametricComplexity/Subsection01_SizeBounds/R03_01_01_CoefficientSize/RatPencilRational.lean`

**结论 20(3) 的 r=0 分支：任意有理输入的分母因子与位长界。**

`RatPencil.lean` 的 `22 n³ L` 是对**已清分母的整数数据**成立的：它作用于整数矩阵
`intPencil H HA`。对任意有理输入 `H, H_A`，`RatPencil.ratPencil_minor_coeff_eq_cleared`
给出精确等式

  `(z : ℚ) = d^ω * c_t`，其中 `z` 是清分母整数子式的 `λ`-系数，`d = H.den · H_A.den`。

本文件把这条等式升级为可用的规模接口，并且**不假设**输入已清分母：

* `intPencil_minor_coeff_bitLen_le_of_bounds`：`intPencil_minor_coeff_bitLen_le` 的
  显式上界版本——输入位长界取任意 `B₁, B₂`，结论
  `bitLenInt ≤ ω·max B₁ B₂ + ω + 1 + size(ω!)`；
* `bitLenRat_div_natCast_le`：**清分母桥**——对 `D > 0`，
  `h(z / D) ≤ max (bitLenInt z) (size D)`（分子的位长不因除法增长，分母只由 `D` 决定）；
* `nat_size_pow_le`：`(D^ω).size ≤ ω·D.size + 1`（用 `BareissBase` 中的现成版本）；
* `ratPencil_minor_coeff_eq_div`：把清分母恒等式写成 `c_t = z / d^ω`；
* `ratPencil_minor_coeff_den_dvd`：**分母因子（精确形式）**——极大子式的每个
  `λ`-系数的分母整除 `(H.den · H_A.den)^ω`；这是“不同项分母相乘导致位长放大”的
  精确来源；
* `ratPencil_minor_coeff_bitLenRat_le`：**任意有理输入**下的位长界
  `h(c_t) ≤ ω·max B₁ B₂ + ω + 1 + size(ω!)`，其中 `B₁, B₂` 是**已清分母条目**
  `H_A.den·H.num`、`H.den·H_A.num` 的位长界（要求 `size d ≤ max B₁ B₂`）；
* `ratPencil_minor_coeff_bitLenRat_le_of_entry`：把 `B₁, B₂` 实例化到纸面假设
  `h(H_{ij}) ≤ 18n²L`、`h(H_{A,ij}) ≤ 20n²L`，得到
  `h(c_t) ≤ 22n³L + 2ω·size(H.den·H_A.den)`。

**诚实边界。** 对任意有理输入，`22n³L` **不能**无条件成立：清分母把位长放大
`ω·size(d)` 的量级（`ratPencil_minor_coeff_den_dvd` 给出精确的整除因子），
不同项的分母相乘使 `d` 不可消去。`d = 1`（整数数据）时因子消失，恰好回到
`RatPencil.intPencil_minor_coeff_bitLen_le` 的 `22n³L`；本文件把该因子显式分离，
不并入常数。

无 `sorry`、无 `admit`、无新公理。
-/

set_option maxHeartbeats 1200000

open Matrix Polynomial

open Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.RationalBasis

namespace Q1.Section03_ParametricComplexity.Subsection01_SizeBounds.CoefficientSize

/-! ## 1.  整数矩阵束的子式系数：以显式上界 `B₁, B₂` 表述 -/

/-- **整数矩阵束子式系数位长（显式上界版）。** 与 `intPencil_minor_coeff_bitLen_le`
相同的 Leibniz 展开，但把输入位长界 `18n²L`、`20n²L` 换成任意 `B₁, B₂`：
取 `B = max B₁ B₂`，每个排列乘积的系数 `< 2^(ω·B + ω + 1)`，`ω!` 项求和后
`bitLenInt ≤ ω·B + ω + 1 + size(ω!)`。 -/
theorem intPencil_minor_coeff_bitLen_le_of_bounds {q k ω : ℕ}
    (H HA : Matrix (Fin q) (Fin k) ℤ) (r : Fin ω → Fin q) (c : Fin ω → Fin k) (t : ℕ)
    {B1 B2 : ℕ} (hH : ∀ i j, bitLenInt (H i j) ≤ B1)
    (hHA : ∀ i j, bitLenInt (HA i j) ≤ B2) :
    bitLenInt (((intPencil H HA).submatrix r c).det.coeff t)
      ≤ ω * max B1 B2 + ω + 1 + Nat.size (ω.factorial) := by
  classical
  set B : ℕ := max B1 B2 with hB_def
  -- 逐条目的量级界
  have hB1 : ∀ i j, |H i j| < (2 : ℤ) ^ B := by
    intro i j
    refine lt_of_lt_of_le (abs_lt_two_pow_of_bitLenInt_le (hH i j)) ?_
    exact pow_le_pow_right₀ (by norm_num) (le_max_left _ _)
  have hB2 : ∀ i j, |HA i j| < (2 : ℤ) ^ B := by
    intro i j
    refine lt_of_lt_of_le (abs_lt_two_pow_of_bitLenInt_le (hHA i j)) ?_
    exact pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
  set A : Matrix (Fin ω) (Fin ω) (Polynomial ℤ) := (intPencil H HA).submatrix r c with hA
  -- 行列式按排列展开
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
  -- 每个排列乘积的 λ-系数绝对值
  have hterm : ∀ σ : Equiv.Perm (Fin ω),
      |((σ.sign : ℤˣ) : ℤ) * ((∏ i : Fin ω, A (σ i) i).coeff t)|
        < (2 : ℤ) ^ (ω * B + ω + 1) := by
    intro σ
    have hprod : (∏ i : Fin ω, A (σ i) i)
        = ∏ i : Fin ω,
            (Polynomial.C (H (r (σ i)) (c i)) * Polynomial.X
              - Polynomial.C (HA (r (σ i)) (c i))) := rfl
    have hbound := prod_fin_affine_coeff_abs_lt
      (fun i : Fin ω => H (r (σ i)) (c i))
      (fun i : Fin ω => HA (r (σ i)) (c i))
      (fun i => hB1 (r (σ i)) (c i))
      (fun i => hB2 (r (σ i)) (c i)) t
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
    (b := ω * B + ω + 1) (fun σ _ => hterm σ)
  simp only [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hb
  exact hb

/-! ## 2.  清分母的位长桥 -/

/-- **清分母位长桥。** 对 `D > 0` 与 `z : ℤ`，`z / D` 的位长不超过
`max (bitLenInt z) (D.size)`：约分只会整除分子、缩小分母，故分子不增长，
分母由 `D` 控制。 -/
theorem bitLenRat_div_natCast_le (z : ℤ) {D : ℕ} (hD : 0 < D) :
    bitLenRat ((z : ℚ) / (D : ℚ)) ≤ max (bitLenInt z) D.size := by
  set q : ℚ := (z : ℚ) / (D : ℚ) with hq
  -- 分母整除 `D`
  have hden_dvd : q.den ∣ D := by
    have hzD : q = Rat.divInt z (D : ℤ) := by
      rw [hq]
      exact Rat.intCast_div_eq_divInt z (D : ℤ)
    have h1 : ((q.den : ℤ)) ∣ (D : ℤ) := by
      have h2 := Rat.den_dvd z (D : ℤ)
      rwa [← hzD] at h2
    exact_mod_cast h1
  -- 分子绝对值不超过 `|z|`
  have hnum_le : q.num.natAbs ≤ z.natAbs := by
    have hdenle : (q.den : ℚ) ≤ (D : ℚ) := by
      exact_mod_cast (Nat.le_of_dvd hD hden_dvd)
    have hkey : (q.num : ℚ) = (z : ℚ) / (D : ℚ) * (q.den : ℚ) := by
      rw [hq]
      exact (Rat.mul_den_eq_num q).symm
    have habs : |(q.num : ℚ)| ≤ |(z : ℚ)| := by
      rw [hkey]
      calc |(z : ℚ) / (D : ℚ) * (q.den : ℚ)|
          = |(z : ℚ)| / |(D : ℚ)| * |(q.den : ℚ)| := by rw [abs_mul, abs_div]
        _ = |(z : ℚ)| / (D : ℚ) * (q.den : ℚ) := by
            rw [abs_of_nonneg (by positivity : (0 : ℚ) ≤ (D : ℚ)),
              abs_of_nonneg (by positivity : (0 : ℚ) ≤ (q.den : ℚ))]
        _ ≤ |(z : ℚ)| / (D : ℚ) * (D : ℚ) := by
            apply mul_le_mul_of_nonneg_left hdenle
            positivity
        _ = |(z : ℚ)| := div_mul_cancel₀ _ (by exact_mod_cast hD.ne')
    have hZ : ((q.num.natAbs : ℕ) : ℤ) ≤ ((z.natAbs : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs, Int.natCast_natAbs]
      exact_mod_cast habs
    exact_mod_cast hZ
  refine max_le ?_ ?_
  · calc bitLenInt q.num = q.num.natAbs.size := rfl
      _ ≤ z.natAbs.size := Nat.size_le_size hnum_le
      _ = bitLenInt z := rfl
      _ ≤ max (bitLenInt z) D.size := Nat.le_max_left _ _
  · calc q.den.size ≤ D.size := Nat.size_le_size (Nat.le_of_dvd hD hden_dvd)
      _ ≤ max (bitLenInt z) D.size := Nat.le_max_right _ _

/-! ## 3.  有理矩阵束的精确清分母恒等式 -/

/-- **清分母恒等式的“除以公分母”形状。** 极大子式的有理 `λ`-系数等于
清分母整数子式系数除以 `(H.den · H_A.den)^ω`：

  `c_t = z / (H.den · H_A.den)^ω`。 -/
theorem ratPencil_minor_coeff_eq_div {q k ω : ℕ}
    (H HA : Matrix (Fin q) (Fin k) ℚ) (r : Fin ω → Fin q) (c : Fin ω → Fin k) (t : ℕ) :
    (((ratPencil H HA).submatrix r c).det.coeff t : ℚ)
      = ((((clearedPencil H HA).submatrix r c).det.coeff t : ℤ) : ℚ)
          / (((H.den * HA.den) ^ ω : ℕ) : ℚ) := by
  have h := ratPencil_minor_coeff_eq_cleared H HA r c t
  have hcast : (((H.den * HA.den) ^ ω : ℕ) : ℚ)
      = ((H.den : ℚ) * (HA.den : ℚ)) ^ ω := by
    push_cast
    ring
  have hpos : 0 < H.den * HA.den := Nat.mul_pos (mat_den_pos H) (mat_den_pos HA)
  have hne : (((H.den * HA.den) ^ ω : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (pow_pos hpos ω).ne'
  rw [eq_div_iff hne, hcast, mul_comm]
  exact h.symm

/-! ## 4.  分母因子：精确形式 -/

/-- **结论 20(3) 的分母因子（r=0，任意有理输入）。** 极大子式的每个 `λ`-系数的
分母整除 `(H.den · H_A.den)^ω`：清分母后得到整数系数，除以公分母的 `ω` 次幂即可
还原。这是任意有理输入下位长放大的精确来源。 -/
theorem ratPencil_minor_coeff_den_dvd {q k ω : ℕ}
    (H HA : Matrix (Fin q) (Fin k) ℚ) (r : Fin ω → Fin q) (c : Fin ω → Fin k) (t : ℕ) :
    (((ratPencil H HA).submatrix r c).det.coeff t).den ∣ (H.den * HA.den) ^ ω := by
  have hct_eq := ratPencil_minor_coeff_eq_div H HA r c t
  have hpos : 0 < H.den * HA.den := Nat.mul_pos (mat_den_pos H) (mat_den_pos HA)
  have hzdiv : (((ratPencil H HA).submatrix r c).det.coeff t)
      = Rat.divInt (((clearedPencil H HA).submatrix r c).det.coeff t)
          (((H.den * HA.den) ^ ω : ℕ) : ℤ) := by
    rw [hct_eq]
    exact Rat.intCast_div_eq_divInt _ _
  have h1 : (((((ratPencil H HA).submatrix r c).det.coeff t).den : ℤ))
      ∣ (((H.den * HA.den) ^ ω : ℕ) : ℤ) := by
    have h2 := Rat.den_dvd (((clearedPencil H HA).submatrix r c).det.coeff t)
      (((H.den * HA.den) ^ ω : ℕ) : ℤ)
    rwa [← hzdiv] at h2
  exact_mod_cast h1

/-! ## 5.  任意有理输入的位长界 -/

/-- **结论 20(3)（r=0，任意有理输入）：极大子式 `λ`-系数的位长，以清分母条目的
位长界表述。** 设**已清分母条目** `H_A.den · H.num`、`H.den · H_A.num` 的位长分别
`≤ B₁, B₂`，且公分母的位长 `size(H.den·H_A.den) ≤ max B₁ B₂`，则

  `h(c_t) ≤ ω·max B₁ B₂ + ω + 1 + size(ω!)`。

这里没有 `22n³L` 或 `n, L`：它们是下一步实例化的算术，见
`ratPencil_minor_coeff_bitLenRat_le_of_entry`。 -/
theorem ratPencil_minor_coeff_bitLenRat_le {q k ω : ℕ}
    (H HA : Matrix (Fin q) (Fin k) ℚ) (r : Fin ω → Fin q) (c : Fin ω → Fin k) (t : ℕ)
    {B1 B2 : ℕ}
    (hH : ∀ i j, bitLenInt ((HA.den : ℤ) * H.num i j) ≤ B1)
    (hHA : ∀ i j, bitLenInt ((H.den : ℤ) * HA.num i j) ≤ B2)
    (hden : (H.den * HA.den).size ≤ max B1 B2) :
    bitLenRat (((ratPencil H HA).submatrix r c).det.coeff t)
      ≤ ω * max B1 B2 + ω + 1 + Nat.size (ω.factorial) := by
  classical
  have hdpos : 0 < H.den * HA.den := Nat.mul_pos (mat_den_pos H) (mat_den_pos HA)
  -- 清分母整数系数的位长
  have hEq : clearedPencil H HA
      = intPencil (fun i j => (HA.den : ℤ) * H.num i j)
          (fun i j => (H.den : ℤ) * HA.num i j) := rfl
  have hz : bitLenInt (((clearedPencil H HA).submatrix r c).det.coeff t)
      ≤ ω * max B1 B2 + ω + 1 + Nat.size (ω.factorial) := by
    have h := intPencil_minor_coeff_bitLen_le_of_bounds
      (fun i j => (HA.den : ℤ) * H.num i j)
      (fun i j => (H.den : ℤ) * HA.num i j) r c t hH hHA
    simpa [hEq] using h
  -- 公分母的 `ω` 次幂
  have hdenpow : (((H.den * HA.den) ^ ω : ℕ)).size
      ≤ ω * max B1 B2 + 1 := by
    have h1 := nat_size_pow_le (H.den * HA.den) ω
    have h2 : ω * (H.den * HA.den).size ≤ ω * max B1 B2 := Nat.mul_le_mul_left ω hden
    omega
  rw [ratPencil_minor_coeff_eq_div H HA r c t]
  refine le_trans (bitLenRat_div_natCast_le _ (pow_pos hdpos ω)) (max_le hz ?_)
  omega

/-! ## 6.  实例化到纸面的输入位长假设 -/

/-- **结论 20(3)（r=0，任意有理输入，纸面假设）**：若 `h(H_{ij}) ≤ 18n²L`、
`h(H_{A,ij}) ≤ 20n²L`（`h` 为分子分母取大者的位长），`ω ≤ n`、`1 ≤ n`、`4 ≤ L`，则
极大子式的每个 `λ`-系数满足

  `h(c_t) ≤ 22n³L + 2ω·size(H.den · H_A.den)`。

分母因子 `2ω·size d` 是把任意有理输入清成整数数据的精确代价（见
`ratPencil_minor_coeff_den_dvd`）：清分母条目 `H_A.den · H.num` 还带 `H.num` 的
`size(H.den)` 与 `bitLenRat` 两部分，故系数为 `2`。它与 `22n³L` 分开记录，
不并入常数。 -/
theorem ratPencil_minor_coeff_bitLenRat_le_of_entry {q k ω n L : ℕ}
    (H HA : Matrix (Fin q) (Fin k) ℚ) (r : Fin ω → Fin q) (c : Fin ω → Fin k) (t : ℕ)
    (hH : ∀ i j, bitLenRat (H i j) ≤ 18 * n ^ 2 * L)
    (hHA : ∀ i j, bitLenRat (HA i j) ≤ 20 * n ^ 2 * L)
    (hω : ω ≤ n) (hn : 1 ≤ n) (hL4 : 4 ≤ L) :
    bitLenRat (((ratPencil H HA).submatrix r c).det.coeff t)
      ≤ 22 * n ^ 3 * L + 2 * ω * (H.den * HA.den).size := by
  classical
  have hdpos : 0 < H.den * HA.den := Nat.mul_pos (mat_den_pos H) (mat_den_pos HA)
  have hdvd1 : H.den ∣ H.den * HA.den := Nat.dvd_mul_right _ _
  have hdvd2 : HA.den ∣ H.den * HA.den := Nat.dvd_mul_left _ _
  have hs1 : H.den.size ≤ (H.den * HA.den).size :=
    Nat.size_le_size (Nat.le_of_dvd hdpos hdvd1)
  have hs2 : HA.den.size ≤ (H.den * HA.den).size :=
    Nat.size_le_size (Nat.le_of_dvd hdpos hdvd2)
  have hfac : Nat.size (ω.factorial) ≤ n * n + 1 := by
    have h1 : bitLenInt (ω.factorial : ℤ) ≤ ω * ω.size + 1 := bitLenInt_factorial_le ω
    rw [bitLenInt_natCast] at h1
    have hsize : ω.size ≤ n := le_trans (Nat.size_le_size hω) (nat_size_le_self n)
    have h2 : ω * ω.size ≤ n * n := Nat.mul_le_mul hω hsize
    omega
  have harith : ω * (20 * n ^ 2 * L) + ω + 1 + (n * n + 1) ≤ 22 * n ^ 3 * L := by
    have hωB : ω * (20 * n ^ 2 * L) ≤ 20 * n ^ 3 * L := by
      calc ω * (20 * n ^ 2 * L) ≤ n * (20 * n ^ 2 * L) := Nat.mul_le_mul_right _ hω
        _ = 20 * n ^ 3 * L := by ring
    have hsmall : n + n ^ 2 + 2 ≤ 2 * n ^ 3 * L := by
      have h4 : 4 ≤ n ^ 3 * L := by
        have h1 : 1 ≤ n ^ 3 := by
          calc 1 = 1 ^ 3 := by norm_num
            _ ≤ n ^ 3 := Nat.pow_le_pow_left hn 3
        calc 4 ≤ 1 * L := by simpa using hL4
          _ ≤ n ^ 3 * L := Nat.mul_le_mul h1 (le_refl L)
      have hquad : n + n ^ 2 + 2 ≤ 4 * n ^ 3 := by
        rcases Nat.eq_or_lt_of_le hn with h | h
        · subst h; norm_num
        · have h2 : 2 ≤ n := h
          nlinarith [sq_nonneg (n : ℤ), sq_nonneg ((n : ℤ) - 1)]
      nlinarith
    nlinarith [hωB, hsmall]
  have hmax : max (2 * (H.den * HA.den).size + 18 * n ^ 2 * L)
      (2 * (H.den * HA.den).size + 20 * n ^ 2 * L)
      = 2 * (H.den * HA.den).size + 20 * n ^ 2 * L := by
    refine max_eq_right ?_
    nlinarith
  have hH' : ∀ i j, bitLenInt ((HA.den : ℤ) * H.num i j)
      ≤ 2 * (H.den * HA.den).size + 18 * n ^ 2 * L := by
    intro i j
    have h1 := bitLenInt_mul (HA.den : ℤ) (H.num i j)
    rw [bitLenInt_natCast] at h1
    have h2 := mat_bitLenInt_num_le H i j
    have h3 := hH i j
    omega
  have hHA' : ∀ i j, bitLenInt ((H.den : ℤ) * HA.num i j)
      ≤ 2 * (H.den * HA.den).size + 20 * n ^ 2 * L := by
    intro i j
    have h1 := bitLenInt_mul (H.den : ℤ) (HA.num i j)
    rw [bitLenInt_natCast] at h1
    have h2 := mat_bitLenInt_num_le HA i j
    have h3 := hHA i j
    omega
  have hden' : (H.den * HA.den).size
      ≤ max (2 * (H.den * HA.den).size + 18 * n ^ 2 * L)
          (2 * (H.den * HA.den).size + 20 * n ^ 2 * L) := by
    refine le_trans ?_ (le_max_left _ _)
    omega
  have hmain := ratPencil_minor_coeff_bitLenRat_le H HA r c t hH' hHA' hden'
  calc bitLenRat (((ratPencil H HA).submatrix r c).det.coeff t)
      ≤ ω * max (2 * (H.den * HA.den).size + 18 * n ^ 2 * L)
          (2 * (H.den * HA.den).size + 20 * n ^ 2 * L) + ω + 1
          + Nat.size (ω.factorial) := hmain
    _ = 2 * ω * (H.den * HA.den).size
          + (ω * (20 * n ^ 2 * L) + ω + 1 + Nat.size (ω.factorial)) := by
        rw [hmax]; ring
    _ ≤ 2 * ω * (H.den * HA.den).size + 22 * n ^ 3 * L := by
        linarith [harith, hfac]
    _ = 22 * n ^ 3 * L + 2 * ω * (H.den * HA.den).size := by ring

end Q1.Section03_ParametricComplexity.Subsection01_SizeBounds.CoefficientSize
