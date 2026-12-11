import Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.R02_04_02_InputCompressionBounds.Main
import Q1.Section03_ParametricComplexity.Subsection01_SizeBounds.R03_01_02_CoefficientSize.GramBitLength

/-!
`Q1/Section03_ParametricComplexity/Subsection01_SizeBounds/R03_01_02_CoefficientSize/WindowModel.lean`

**结论 20(3) 的输入建模（数值侧）：由极大子式的 `λ`-系数生成窗口矩阵 `Z`。**

结论 20(3) 的对象是窗口矩阵 `Z`：它的行由一个极大子式指标 `i` 与一个移位指标
`j ∈ {0, …, ω-1}` 组成，列由 `t ∈ {0, …, 2ω-1}` 组成，条目取该极大子式的
`λ`-系数 `c i (t - j)`（越界取 `0`）。Mathlib 侧此前只有 `gramEntry_bitLen_le_of_rows`
（行数任意的 Gram 条目位长界），但**没有把 `Z` 本身从系数数组构造出来**，因此
`(ZᵀZ) i j` 的求和指标究竟有多少项、条目从哪来，一直停留在纸面。

本文件补上这一层：

* `windowEntry` / `windowZ`：从任意系数数组 `c : Fin s → Fin ω → ℤ` 显式构造
  `Z : Matrix (Fin (s*ω)) (Fin (2*ω)) ℤ`，行 `(i,j)` 是 `t ↦ c i (t-j)` 的窗口；
* `windowZ_apply`：`Z` 在行 `(i,j)` 处就是 `windowEntry c (i,j)`（定义展开）；
* `windowZ_gramEntry_eq_sum`：`(ZᵀZ) t t' = ∑ p : Fin s × Fin ω, c p t * c p t'`，
  即纸面的 `∑_j ∑_i c_{i,t-j} c_{i,t'-j}`（把 `Fin (s*ω)` 重新按 `(i,j)` 索引）；
* `windowZ_entry_bitLen_le`：窗口条目就是某个 `c i t`，继承其位长界；
* `windowZ_gramEntry_bitLen_le` / `_log`：行数 `s*ω` 的 Gram 条目位长
  `≤ 2b + size(s*ω)`，以及 `s*ω ≤ 2^r` 时的 `≤ 2b + r + 1`
  （此前 `Claim15Arithmetic.gramEntry_bitLen_le_47` 按方阵 `2ω × 2ω` 计项，
  与真实窗口矩阵的行数不符；这里给出真正按行数计的接口）。
* `choose_mul_choose_mul_le_two_pow`：`C(q,ω)·C(k,ω)·ω ≤ 2^(3n)`；
* `windowZ_gramEntry_bitLen_le_47`：取 `s = C(q,ω)·C(k,ω)`、`b = 22 n³L` 时
  Gram 条目位长 `≤ 47 n³L`（即附录 A 结论 30 的常数，按真实行数而非方阵计）。

**未覆盖部分。** 本文件把系数数组 `c` 当作给定输入：它没有证明 `c i t` 就是
`λX-G` 的极大子式的 `λ`-系数（代数侧见 `MinorLambdaCoeff.lean`），也没有给出
`r = 0` 时把有理系数转成整数 `c` 的清分母步骤。这两步仍是结论 20(3) 的缺口。

无 `sorry`、无 `admit`、无新公理。
-/

open Matrix

open Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.RationalBasis

open Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.InputCompressionBounds

namespace Q1.Section03_ParametricComplexity.Subsection01_SizeBounds.CoefficientSize


/-! ## 1.  窗口条目与窗口矩阵 -/

/-- 窗口矩阵的单个条目：行 `(i,j)`、列 `t` 取系数 `c i (t - j)`，
当 `t - j` 落在 `[0, ω)` 之外时取 `0`。 -/
def windowEntry {s ω : ℕ} (c : Fin s → Fin ω → ℤ) (p : Fin s × Fin ω)
    (t : Fin (2 * ω)) : ℤ :=
  if h : (p.2 : ℕ) ≤ (t : ℕ) ∧ (t : ℕ) - (p.2 : ℕ) < ω then
    c p.1 ⟨(t : ℕ) - (p.2 : ℕ), h.2⟩
  else 0

/-- 按 `(i,j)` 索引的窗口矩阵。 -/
def windowZprod (s ω : ℕ) (c : Fin s → Fin ω → ℤ) :
    Matrix (Fin s × Fin ω) (Fin (2 * ω)) ℤ :=
  fun p t => windowEntry c p t

/-- **窗口矩阵 `Z`**（结论 20(3) 的对象）：行数 `s * ω`（`s` 个极大子式 × `ω` 个移位），
列数 `2ω`。 -/
def windowZ (s ω : ℕ) (c : Fin s → Fin ω → ℤ) :
    Matrix (Fin (s * ω)) (Fin (2 * ω)) ℤ :=
  (windowZprod s ω c).submatrix finProdFinEquiv.symm id

/-- **行展开。** `Z` 第 `(i,j)` 行、第 `t` 列就是窗口条目 `windowEntry c (i,j) t`。 -/
theorem windowZ_apply (s ω : ℕ) (c : Fin s → Fin ω → ℤ) (i : Fin s) (j : Fin ω)
    (t : Fin (2 * ω)) :
    windowZ s ω c (finProdFinEquiv (i, j)) t = windowEntry c (i, j) t := by
  unfold windowZ
  rw [Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rfl

/-- **窗口条目的显式值（在移位范围内）。** 若 `j ≤ t` 且 `t - j < ω`，
则 `Z_{(i,j),t} = c i (t - j)`。 -/
theorem windowZ_apply_of_mem {s ω : ℕ} (c : Fin s → Fin ω → ℤ) (i : Fin s) (j : Fin ω)
    (t : Fin (2 * ω)) (h1 : (j : ℕ) ≤ (t : ℕ)) (h2 : (t : ℕ) - (j : ℕ) < ω) :
    windowZ s ω c (finProdFinEquiv (i, j)) t
      = c i ⟨(t : ℕ) - (j : ℕ), h2⟩ := by
  rw [windowZ_apply]
  unfold windowEntry
  split_ifs with h
  · exact congrArg (fun u => c i u) (Fin.ext rfl)
  · exact absurd ⟨h1, h2⟩ h

/-- **结论 20(3) 的求和形式。** 窗口矩阵的 Gram 条目是全部 `(i,j)` 上
`c_{i,t-j} c_{i,t'-j}` 的和：

  `(ZᵀZ) t t' = ∑ p : Fin s × Fin ω, windowEntry c p t * windowEntry c p t'`.

（把 `Fin (s*ω)` 按 `finProdFinEquiv` 重新索引，即纸面的 `∑_j ∑_i`。） -/
theorem windowZ_gramEntry_eq_sum {s ω : ℕ} (c : Fin s → Fin ω → ℤ)
    (t t' : Fin (2 * ω)) :
    ((windowZ s ω c)ᵀ * windowZ s ω c) t t'
      = ∑ p : Fin s × Fin ω, windowEntry c p t * windowEntry c p t' := by
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  rw [← Equiv.sum_comp finProdFinEquiv
    (fun k : Fin (s * ω) => windowZ s ω c k t * windowZ s ω c k t')]
  refine Finset.sum_congr rfl ?_
  intro p _
  rw [windowZ_apply, windowZ_apply]

/-! ## 2.  位长：条目继承系数数组的位长，Gram 条目按行数计 -/

/-- 窗口条目要么是 `c i u`，要么是 `0`，故继承 `c` 的位长界。 -/
theorem windowEntry_bitLen_le {s ω b : ℕ} (c : Fin s → Fin ω → ℤ)
    (hc : ∀ i t, bitLenInt (c i t) ≤ b) (p : Fin s × Fin ω) (t : Fin (2 * ω)) :
    bitLenInt (windowEntry c p t) ≤ b := by
  unfold windowEntry
  split_ifs with h
  · exact hc _ _
  · rw [bitLenInt_zero]
    exact Nat.zero_le b

/-- `Z` 的每个条目继承系数数组 `c` 的位长界 `b`。 -/
theorem windowZ_entry_bitLen_le {s ω b : ℕ} (c : Fin s → Fin ω → ℤ)
    (hc : ∀ i t, bitLenInt (c i t) ≤ b) (k : Fin (s * ω)) (t : Fin (2 * ω)) :
    bitLenInt (windowZ s ω c k t) ≤ b :=
  windowEntry_bitLen_le c hc (finProdFinEquiv.symm k) t

/-- **结论 20(3)：`ZᵀZ` 条目的位长（按真实行数 `s * ω` 计）。**
若每个系数 `c i t` 的位长 `≤ b`，则每个 Gram 条目的位长 `≤ 2b + size(s*ω)`。 -/
theorem windowZ_gramEntry_bitLen_le {s ω b : ℕ} (c : Fin s → Fin ω → ℤ)
    (hc : ∀ i t, bitLenInt (c i t) ≤ b) (t t' : Fin (2 * ω)) :
    bitLenInt (((windowZ s ω c)ᵀ * windowZ s ω c) t t') ≤ 2 * b + Nat.size (s * ω) :=
  gramEntry_bitLen_le_of_rows_sharp (Z := windowZ s ω c)
    (fun k i => windowZ_entry_bitLen_le c hc k i) t t'

/-- **结论 20(3)：对数形式的 Gram 条目位长界。**
若行数满足 `s * ω ≤ 2^r`，则每个 Gram 条目的位长 `≤ 2b + r + 1`
（`+1` 是 `Nat.size` 在 `2^r` 处的舍入，见 `gramEntry_bitLen_le_of_rows_log`）。 -/
theorem windowZ_gramEntry_bitLen_le_log {s ω b r : ℕ} (c : Fin s → Fin ω → ℤ)
    (hc : ∀ i t, bitLenInt (c i t) ≤ b) (hr : s * ω ≤ 2 ^ r)
    (t t' : Fin (2 * ω)) :
    bitLenInt (((windowZ s ω c)ᵀ * windowZ s ω c) t t') ≤ 2 * b + r + 1 :=
  gramEntry_bitLen_le_of_rows_log (Z := windowZ s ω c)
    (fun k i => windowZ_entry_bitLen_le c hc k i) r hr t t'


/-! ## 3.  具体常数 `47 n³L`（真实行数 `s = C(q,ω)·C(k,ω)`） -/

/-- 极大子式个数乘 `ω` 的对数上界：`C(q,ω)·C(k,ω)·ω ≤ 2^(3n)`（`q,k,ω ≤ n`）。
这是把窗口矩阵的真实行数 `s·ω` 换成 `2^r` 计数所需的组合事实。 -/
theorem choose_mul_choose_mul_le_two_pow {q k ω n : ℕ}
    (hq : q ≤ n) (hk : k ≤ n) (hω : ω ≤ n) :
    q.choose ω * k.choose ω * ω ≤ 2 ^ (3 * n) := by
  have h1 : q.choose ω ≤ 2 ^ q := Nat.choose_le_two_pow q ω
  have h2 : k.choose ω ≤ 2 ^ k := Nat.choose_le_two_pow k ω
  have h3 : ω ≤ 2 ^ n := le_trans hω (le_of_lt (Nat.lt_two_pow_self (n := n)))
  have hqk : 2 ^ q * 2 ^ k ≤ 2 ^ (2 * n) := by
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega)
  calc q.choose ω * k.choose ω * ω
      ≤ (2 ^ q * 2 ^ k) * 2 ^ n := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    _ ≤ 2 ^ (2 * n) * 2 ^ n := Nat.mul_le_mul_right _ hqk
    _ = 2 ^ (3 * n) := by
        rw [← Nat.pow_add, show 2 * n + n = 3 * n by ring]

/-- **结论 20(3) / 附录 A 结论 30：`ZᵀZ` 元素的位长 `≤ 47 n³L`（按真实行数）。**
`Z` 由 `s = C(q,ω)·C(k,ω)` 个极大子式、每个 `ω` 个移位构成（行数 `s·ω`），
条目（极大子式的 `λ`-系数）位长 `≤ 22 n³L`。由 `s·ω ≤ 2^(3n)` 得 Gram 条目
位长 `≤ 2·22 n³L + 3n + 1 ≤ 47 n³L`（只需 `1 ≤ n`、`4 ≤ L`）。 -/
theorem windowZ_gramEntry_bitLen_le_47 {q k ω n L : ℕ}
    (c : Fin (q.choose ω * k.choose ω) → Fin ω → ℤ)
    (hq : q ≤ n) (hk : k ≤ n) (hω : ω ≤ n) (hn : 1 ≤ n) (hL4 : 4 ≤ L)
    (hc : ∀ i t, bitLenInt (c i t) ≤ 22 * n ^ 3 * L) (t t' : Fin (2 * ω)) :
    bitLenInt (((windowZ (q.choose ω * k.choose ω) ω c)ᵀ *
      windowZ (q.choose ω * k.choose ω) ω c) t t') ≤ 47 * n ^ 3 * L := by
  have hcount := choose_mul_choose_mul_le_two_pow hq hk hω
  have hb := windowZ_gramEntry_bitLen_le_log
    (s := q.choose ω * k.choose ω) c hc (r := 3 * n) hcount t t'
  have hfour : 4 ≤ n ^ 2 * L := by
    have h1 : 1 ≤ n ^ 2 := by
      have := Nat.mul_le_mul hn hn
      simpa [pow_two] using this
    calc 4 ≤ L := hL4
      _ = 1 * L := (one_mul L).symm
      _ ≤ n ^ 2 * L := Nat.mul_le_mul_right L h1
  have hmain : 3 * n + 1 ≤ 3 * (n ^ 3 * L) := by
    have h12 : 3 * n + 1 ≤ 12 * n := by nlinarith
    calc 3 * n + 1 ≤ 12 * n := h12
      _ = 3 * n * 4 := by ring
      _ ≤ 3 * n * (n ^ 2 * L) := Nat.mul_le_mul_left _ hfour
      _ = 3 * (n ^ 3 * L) := by ring
  refine le_trans hb ?_
  nlinarith [hmain]


end Q1.Section03_ParametricComplexity.Subsection01_SizeBounds.CoefficientSize
