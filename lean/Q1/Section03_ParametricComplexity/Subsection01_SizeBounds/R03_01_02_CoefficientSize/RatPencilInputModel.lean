import Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.R02_04_03_InputCompressionBounds.Main
import Q1.Section03_ParametricComplexity.Subsection01_SizeBounds.R03_01_02_CoefficientSize.RatPencilRational
import Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.R02_04_02_RationalBasis.ChartData

/-!
`Q1/Section03_ParametricComplexity/Subsection01_SizeBounds/R03_01_02_CoefficientSize/RatPencilInputModel.lean`

**结论 20(3) 的输入建模：`H = L₀N`、`H_A = L₀AN`。**

`RatPencilRational.ratPencil_minor_coeff_bitLenRat_le` 的假设是对**已清分母条目**

  `(H_A.den : ℤ) * H.num i j`、`(H.den : ℤ) * H_A.num i j`

的 `bitLenInt` 界。本文件把这两条假设接到 02.04.03 的输入数据 `L₀, N, A` 上：

  `H = L₀ * N`、`H_A = L₀ * (A * N)`。

本文件只做**输入建模**这一步，不涉及极大子式枚举（`ri, ci` 仍是任意的 `ω × ω`
子式选取），也不接 `20(4)` 或附录 A 的其余对象。

## 内容

* `bitLenInt_den_mul_num_le`：条目桥。由 `H` 的条目界 `b`、`H.den.size ≤ dH`、
  `Y.den.size ≤ dY` 得 `bitLenInt ((Y.den : ℤ) * H.num i j) ≤ dY + dH + b`；
* `bitLenRat_mul_apply_le_of_entry`：逐条目界的乘积条目位长
  `bitLenRat ((X * Y) i j) ≤ 1 + n + n * (bX + bY)`（`n` 是内维）；
* `leftFactor_entry_bitLen_le`：把上述两条用于 `L₀, N, A`，给出
  `ratPencil_minor_coeff_bitLenRat_le` 所需的三条假设，三条假设共用同一个显式
  `B = (q k bH + bH) + (q k bHA + bHA) + max bH bHA`；
* `ratPencil_minor_coeff_bitLenRat_le_of_leftFactor`：**主定理**，由 `L₀, N, A`
  的条目 `bitLenRat` 界直接得到 `H = L₀N`、`H_A = L₀AN` 时极大子式 `λ`-系数的
  位长界 `ω·B + ω + 1 + size(ω!)`。

**诚实边界。** 输入界用任意 `bL, bN, bA` 表示；本文件不把它们化成 `n, L` 的显式
多项式（那一步需要附录 A 结论 29 的 `h(AN) ≤ 18n²L`、`h(D) ≤ 112n⁴L` 等，属于
本条 20(3) 之外的缺口）。清分母因子 `q·k·bH`、`q·k·bHA` 来自
`bitLenMat_le_of_entry_le`（公共分母整除各条目分母之积），其余来自两次矩阵乘法的
有限和。

无 `sorry`、无 `admit`、无新公理。
-/

set_option maxHeartbeats 1200000

open Matrix Polynomial

open Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.RationalBasis

open Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.InputCompressionBounds

namespace Q1.Section03_ParametricComplexity.Subsection01_SizeBounds.CoefficientSize


/-! ## 1.  清分母条目的位长桥 -/

/-- **清分母条目桥。** 若 `Y` 的公共分母位长 `≤ dY`、`H` 的公共分母位长 `≤ dH`，
且 `H` 的每个条目位长 `≤ b`，则整数 `(Y.den : ℤ) * H.num i j` 的位长
`≤ dY + dH + b`：乘以 `Y.den` 至多增加 `Y.den.size` 位，`H.num i j` 至多
`H.den.size + bitLenRat (H i j)` 位。 -/
theorem bitLenInt_den_mul_num_le {q k : ℕ} (Y H : Matrix (Fin q) (Fin k) ℚ)
    {dY dH b : ℕ} (hdY : Y.den.size ≤ dY) (hdH : H.den.size ≤ dH)
    (hent : ∀ i j, bitLenRat (H i j) ≤ b) (i : Fin q) (j : Fin k) :
    bitLenInt ((Y.den : ℤ) * H.num i j) ≤ dY + dH + b := by
  have h1 : bitLenInt (Y.den : ℤ) = Y.den.size := bitLenInt_natCast Y.den
  have h2 : bitLenInt (H.num i j) ≤ H.den.size + bitLenRat (H i j) :=
    mat_bitLenInt_num_le H i j
  have h3 : bitLenInt ((Y.den : ℤ) * H.num i j)
      ≤ bitLenInt (Y.den : ℤ) + bitLenInt (H.num i j) := bitLenInt_mul _ _
  have h4 : bitLenRat (H i j) ≤ b := hent i j
  omega

/-! ## 2.  逐条目界的乘积位长 -/

/-- **乘积条目的位长（逐条目假设）。** 若 `X`、`Y` 的条目位长分别 `≤ bX, bY`，
则 `(X * Y) i j` 的位长 `≤ 1 + n + n * (bX + bY)`，其中 `n` 是内维：
乘积条目是 `n` 项之和，每项 `≤ bX + bY`，求和至多再加 `1 + n` 位。 -/
theorem bitLenRat_mul_apply_le_of_entry {m n k : ℕ}
    (X : Matrix (Fin m) (Fin n) ℚ) (Y : Matrix (Fin n) (Fin k) ℚ)
    {bX bY : ℕ} (hX : ∀ i j, bitLenRat (X i j) ≤ bX)
    (hY : ∀ i j, bitLenRat (Y i j) ≤ bY) (i : Fin m) (j : Fin k) :
    bitLenRat ((X * Y) i j) ≤ 1 + n + n * (bX + bY) := by
  classical
  rw [Matrix.mul_apply]
  have hterm : ∀ t : Fin n, bitLenRat (X i t * Y t j) ≤ bX + bY := by
    intro t
    exact (bitLenRat_mul (X i t) (Y t j)).trans (Nat.add_le_add (hX i t) (hY t j))
  have hsum := bitLenRat_sum_le (Finset.univ : Finset (Fin n))
    (fun t => X i t * Y t j)
  have hsum2 : ∑ t : Fin n, bitLenRat (X i t * Y t j) ≤ n * (bX + bY) := by
    calc ∑ t : Fin n, bitLenRat (X i t * Y t j) ≤ ∑ _t : Fin n, (bX + bY) :=
          Finset.sum_le_sum (fun t _ => hterm t)
      _ = n * (bX + bY) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
  calc bitLenRat (∑ t : Fin n, X i t * Y t j)
      ≤ 1 + (Finset.univ : Finset (Fin n)).card
          + ∑ t : Fin n, bitLenRat (X i t * Y t j) := hsum
    _ = 1 + n + ∑ t : Fin n, bitLenRat (X i t * Y t j) := by
        rw [Finset.card_univ, Fintype.card_fin]
    _ ≤ 1 + n + n * (bX + bY) := Nat.add_le_add_left hsum2 _

/-! ## 3.  输入建模：`H = L₀N`、`H_A = L₀AN` -/

/-- **结论 20(3) 的输入建模（条目界）。** 设 `L₀` 是 `q × n`、`N` 是 `n × k`、
`A` 是 `n × n` 的有理矩阵，条目位长分别 `≤ bL, bN, bA`。令

  `bH  = 1 + n + n(bL + bN)`  （`H = L₀N` 的条目界），
  `bAN = 1 + n + n(bA + bN)`  （`AN` 的条目界），
  `bHA = 1 + n + n(bL + bAN)`（`H_A = L₀AN` 的条目界），
  `B   = (q k bH + bH) + (q k bHA + bHA) + max bH bHA`。

则 `ratPencil_minor_coeff_bitLenRat_le` 所需的三条假设成立：

* `bitLenInt ((H_A.den : ℤ) * H.num i j) ≤ B`；
* `bitLenInt ((H.den : ℤ) * H_A.num i j) ≤ B`；
* `(H.den * H_A.den).size ≤ max B B`。

其中 `H.den.size ≤ q k bH + bH`、`H_A.den.size ≤ q k bHA + bHA` 来自
`bitLenMat_le_of_entry_le`（公共分母整除各条目分母之积）。 -/
theorem leftFactor_entry_bitLen_le {q k n : ℕ}
    (L0 : Matrix (Fin q) (Fin n) ℚ) (N : Matrix (Fin n) (Fin k) ℚ)
    (A : Matrix (Fin n) (Fin n) ℚ) {bL bN bA : ℕ}
    (hL : ∀ i j, bitLenRat (L0 i j) ≤ bL)
    (hN : ∀ i j, bitLenRat (N i j) ≤ bN)
    (hA : ∀ i j, bitLenRat (A i j) ≤ bA) :
    let bH := 1 + n + n * (bL + bN)
    let bAN := 1 + n + n * (bA + bN)
    let bHA := 1 + n + n * (bL + bAN)
    let B := (q * k * bH + bH) + (q * k * bHA + bHA) + max bH bHA
    (∀ i j, bitLenInt (((L0 * (A * N)).den : ℤ) * (L0 * N).num i j) ≤ B) ∧
    (∀ i j, bitLenInt (((L0 * N).den : ℤ) * (L0 * (A * N)).num i j) ≤ B) ∧
    (((L0 * N).den * (L0 * (A * N)).den).size ≤ max B B) := by
  classical
  dsimp only
  set bH : ℕ := 1 + n + n * (bL + bN) with hbH
  set bAN : ℕ := 1 + n + n * (bA + bN) with hbAN
  set bHA : ℕ := 1 + n + n * (bL + bAN) with hbHA
  have hH : ∀ i j, bitLenRat ((L0 * N) i j) ≤ bH :=
    fun i j => bitLenRat_mul_apply_le_of_entry L0 N hL hN i j
  have hAN : ∀ i j, bitLenRat ((A * N) i j) ≤ bAN :=
    fun i j => bitLenRat_mul_apply_le_of_entry A N hA hN i j
  have hHA : ∀ i j, bitLenRat ((L0 * (A * N)) i j) ≤ bHA :=
    fun i j => bitLenRat_mul_apply_le_of_entry L0 (A * N) hL hAN i j
  set dH : ℕ := q * k * bH + bH with hdH
  set dHA : ℕ := q * k * bHA + bHA with hdHA
  have hdH' : (L0 * N).den.size ≤ dH := by
    rw [hdH]
    exact (mat_den_size_le_bitLenMat (L0 * N)).trans
      (bitLenMat_le_of_entry_le (L0 * N) hH (by rw [hbH]; omega))
  have hdHA' : (L0 * (A * N)).den.size ≤ dHA := by
    rw [hdHA]
    exact (mat_den_size_le_bitLenMat (L0 * (A * N))).trans
      (bitLenMat_le_of_entry_le (L0 * (A * N)) hHA (by rw [hbHA]; omega))
  set B : ℕ := dH + dHA + max bH bHA with hB
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    refine (bitLenInt_den_mul_num_le (L0 * (A * N)) (L0 * N) hdHA' hdH' hH i j).trans ?_
    have hle : bH ≤ max bH bHA := Nat.le_max_left _ _
    rw [hB]
    omega
  · intro i j
    refine (bitLenInt_den_mul_num_le (L0 * N) (L0 * (A * N)) hdH' hdHA' hHA i j).trans ?_
    have hle : bHA ≤ max bH bHA := Nat.le_max_right _ _
    rw [hB]
    omega
  · rw [max_self, hB]
    exact (nat_size_mul_le (L0 * N).den (L0 * (A * N)).den).trans (by omega)

/-! ## 4.  主定理：`H = L₀N`、`H_A = L₀AN` 的极大子式系数位长 -/

/-- **结论 20(3) 的输入建模（主定理）：`H = L₀N`、`H_A = L₀AN` 时极大子式
`λ`-系数的位长。** 设 `L₀, N, A` 的条目位长分别 `≤ bL, bN, bA`，`H = L₀N`、
`H_A = L₀AN`。则对任意 `ω × ω` 子式（行指标 `r`、列指标 `c`）与任意系数下标 `t`，

  `h(c_t) ≤ ω·B + ω + 1 + size(ω!)`，

其中 `B = (q k bH + bH) + (q k bHA + bHA) + max bH bHA`，
`bH = 1 + n + n(bL + bN)`、`bAN = 1 + n + n(bA + bN)`、
`bHA = 1 + n + n(bL + bAN)`。

这是 `ratPencil_minor_coeff_bitLenRat_le` 在 `H = L₀N`、`H_A = L₀AN` 下的特化：
条目假设由 `leftFactor_entry_bitLen_le` 给出，三条假设共用同一个 `B`。 -/
theorem ratPencil_minor_coeff_bitLenRat_le_of_leftFactor
    {q k n ω : ℕ}
    (L0 : Matrix (Fin q) (Fin n) ℚ) (N : Matrix (Fin n) (Fin k) ℚ)
    (A : Matrix (Fin n) (Fin n) ℚ)
    (r : Fin ω → Fin q) (c : Fin ω → Fin k) (t : ℕ) {bL bN bA : ℕ}
    (hL : ∀ i j, bitLenRat (L0 i j) ≤ bL)
    (hN : ∀ i j, bitLenRat (N i j) ≤ bN)
    (hA : ∀ i j, bitLenRat (A i j) ≤ bA) :
    let bH := 1 + n + n * (bL + bN)
    let bAN := 1 + n + n * (bA + bN)
    let bHA := 1 + n + n * (bL + bAN)
    bitLenRat (((ratPencil (L0 * N) (L0 * (A * N))).submatrix r c).det.coeff t)
      ≤ ω * ((q * k * bH + bH) + (q * k * bHA + bHA) + max bH bHA) + ω + 1
          + Nat.size (ω.factorial) := by
  classical
  dsimp only
  obtain ⟨hB1, hB2, hden⟩ := leftFactor_entry_bitLen_le L0 N A hL hN hA
  have hmain := ratPencil_minor_coeff_bitLenRat_le (L0 * N) (L0 * (A * N)) r c t
    hB1 hB2 hden
  simpa only [max_self] using hmain


end Q1.Section03_ParametricComplexity.Subsection01_SizeBounds.CoefficientSize
