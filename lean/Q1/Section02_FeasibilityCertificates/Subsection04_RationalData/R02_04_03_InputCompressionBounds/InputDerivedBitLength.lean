import Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.R02_04_03_InputCompressionBounds.Claim15Arithmetic
import Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.R02_04_02_RationalBasis.RationalBasis

/-!
Q1/Section02_FeasibilityCertificates/Subsection04_RationalData/R02_04_03_InputCompressionBounds/InputDerivedBitLength.lean

**结论 20(1)：输入派生有理数据的位长。**  本文件形式化其中一个最小可闭合的
片段——附录 A 结论 28 中“核基、行基与零化子”的显式位长界：

对元素位长 / 矩阵位长受控的输入矩阵 `M`（预期实例为 `M = [C; CA]`，
其元素位长 `≤ 3L`，见 02.04.03 的 Proposition 2），存在

* `N`：`ker M` 的一组基（`M * N = 0`，`N.rank = n - rank M`，且 `ker M` 是其列空间），
* `R`：`row M` 的一组基（`R.rank = rank M`，`rowSpace R = rowSpace M`），
* `D`：满足 `ker D = row M` 的零化子（取 `D = Nᵀ`），

并且 `N, R, D` 的每个元素位长都 `≤ 16 n² L`。

数学出处：`docs/成果/02_可行性判定与证书/02.04_有理数据与位长/02.04.03_输入派生数据与压缩数据的位长界.md`
结论 20(1) 与附录 A 结论 28（“其元素位长 `≤ 16n²L`”），以及
`docs/成果/02_可行性判定与证书/02.04_有理数据与位长/02.04.02_...md` 结论 18。

证明路线：`exists_rational_bases_bounded` 已给出 `bitLenRat ≤ tauM M τ`
（`τ = bitLenMat M`）。这里补上它所缺的**算术桥**：在 `n ≤ L`、`L ≥ 4` 下

  `tauM M (3L) = 2ρ((n+1)·3L + size(ρ+1) + 1) + 1 ≤ 16 n² L`，

其中 `ρ = rank M ≤ n`，`size(ρ+1) ≤ n+1`。核心估计
`6n²L + 6nL + 2n² + 4n + 1 ≤ 16n²L` 分 `n = 1` 与 `n ≥ 2` 两支。

**覆盖范围与未覆盖部分。** 本文件只做结论 20(1) 中“输入矩阵 → 核基/行基/
零化子”的位长部分；规定乘积 `h⁰ = L₀N`、`g⁰ = L₀AN`，以及 `h(AN)`、`h(D)`
等其余中间对象的位长不在此文件中，仍属该条缺口。

无 `sorry`、无 `admit`、无新公理。
-/

open Matrix

open Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.RationalBasis


namespace Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.InputCompressionBounds


/-- **结论 20(1) 的算术桥（一般 `τ ≤ 3L` 形式）。**

若输入矩阵 `M : Matrix (Fin m) (Fin n) ℚ` 的秩 `ρ = M.rank ≤ n`，且取
`τ ≤ 3L`，则在附录 A 的边条件 `1 ≤ n`、`n ≤ L`、`4 ≤ L` 下，Claim 13 的
显式常数

  `tauM M τ = 2ρ((n+1)τ + size(ρ+1) + 1) + 1`

满足 `tauM M τ ≤ 16 n² L`。

这里 `size(ρ+1)` 就是 `log₂(ρ+1) + 1` 的整数版本；`16 n² L` 即结论 28 中
“核基、行基、零化子的元素位长 `≤ 16n²L`”的常数。 -/
theorem tauM_le_sixteen {m n L tau : ℕ} (M : Matrix (Fin m) (Fin n) ℚ)
    (hτ : tau ≤ 3 * L) (hn : 1 ≤ n) (hLn : n ≤ L) (hL4 : 4 ≤ L) :
    tauM M tau ≤ 16 * n ^ 2 * L := by
  have hrank : M.rank ≤ n := Matrix.rank_le_width M
  have hsize : (M.rank + 1).size ≤ n + 1 := by
    calc (M.rank + 1).size ≤ M.rank + 1 := nat_size_le_self _
      _ ≤ n + 1 := by omega
  -- 括号内的三项界：`(n+1)τ + size(ρ+1) + 1 ≤ 3nL + 3L + n + 2`
  have hXle : (n + 1) * tau + (M.rank + 1).size + 1
      ≤ 3 * n * L + 3 * L + n + 2 := by
    have h1 : (n + 1) * tau ≤ (n + 1) * (3 * L) := Nat.mul_le_mul_left (n + 1) hτ
    nlinarith
  -- 用 `ρ ≤ n` 与括号界相乘
  have hmul : M.rank * ((n + 1) * tau + (M.rank + 1).size + 1)
      ≤ n * (3 * n * L + 3 * L + n + 2) := Nat.mul_le_mul hrank hXle
  have hcore : tauM M tau ≤ 2 * n * (3 * n * L + 3 * L + n + 2) + 1 := by
    unfold tauM
    calc 2 * M.rank * ((n + 1) * tau + (M.rank + 1).size + 1) + 1
        = 2 * (M.rank * ((n + 1) * tau + (M.rank + 1).size + 1)) + 1 := by ring
      _ ≤ 2 * (n * (3 * n * L + 3 * L + n + 2)) + 1 := by
            exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 hmul) 1
      _ = 2 * n * (3 * n * L + 3 * L + n + 2) + 1 := by ring
  refine le_trans hcore ?_
  rcases Nat.eq_or_lt_of_le hn with h1 | h2
  · -- `n = 1`：`12L + 7 ≤ 16L` 由 `4 ≤ L` 给出
    have hn1 : n = 1 := h1.symm
    subst hn1
    nlinarith [hL4]
  · -- `n ≥ 2`：`6nL ≤ 3n²L`，`2n² + 4n + 1 ≤ 7n²L`
    have h2' : 2 ≤ n := h2
    have hA : 6 * n * L ≤ 3 * n ^ 2 * L := by
      have h6 : 6 ≤ 3 * n := by omega
      calc 6 * n * L = 6 * (n * L) := by ring
        _ ≤ 3 * n * (n * L) := Nat.mul_le_mul_right (n * L) h6
        _ = 3 * n ^ 2 * L := by ring
    have hB : 2 * n ^ 2 + 4 * n + 1 ≤ 7 * n ^ 2 * L := by
      have h2n : 2 * n ≤ n ^ 2 := by
        calc 2 * n ≤ n * n := Nat.mul_le_mul_right n h2'
          _ = n ^ 2 := by ring
      have h4n : 4 * n ≤ 2 * n ^ 2 := by nlinarith [h2n]
      have hone : 1 ≤ n ^ 2 := by nlinarith
      have hpoly : 2 * n ^ 2 + 4 * n + 1 ≤ 7 * n ^ 2 := by nlinarith
      calc 2 * n ^ 2 + 4 * n + 1 ≤ 7 * n ^ 2 := hpoly
        _ ≤ 7 * n ^ 2 * L := by
            calc 7 * n ^ 2 = 7 * n ^ 2 * 1 := by ring
              _ ≤ 7 * n ^ 2 * L := Nat.mul_le_mul_left _ (by omega : 1 ≤ L)
    nlinarith

/-- **结论 20(1) / 附录 A 结论 28：输入派生有理基的显式位长界。**

设输入矩阵 `M : Matrix (Fin m) (Fin n) ℚ`（预期 `M = [C; CA]`）满足
`bitLenMat M ≤ 3L`——即结论 28 中的 `h([C;CA]) ≤ 3L`，其中 `L` 是输入位长——
并设 `1 ≤ n`、`n ≤ L`、`4 ≤ L`。则存在

* 核基 `N`（`M * N = 0`、`N.rank = n - M.rank`、`ker M` 为 `N` 的列空间），
* 行基 `R`（`R.rank = M.rank`、`rowSpace R = rowSpace M`），
* 零化子 `D`（`ker D = rowSpace M`），

且 `N`、`R`、`D` 的每个元素位长都 `≤ 16 n² L`。 -/
theorem exists_rational_bases_bitLen_le_sixteen {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℚ) {L : ℕ}
    (hM : bitLenMat M ≤ 3 * L) (hn : 1 ≤ n) (hLn : n ≤ L) (hL4 : 4 ≤ L) :
    ∃ (N : Matrix (Fin n) (Fin (n - M.rank)) ℚ)
      (R : Matrix (Fin M.rank) (Fin n) ℚ)
      (D : Matrix (Fin (n - M.rank)) (Fin n) ℚ),
      M * N = 0 ∧ LinearMap.ker M.mulVecLin = LinearMap.range N.mulVecLin ∧
        N.rank = n - M.rank ∧ R.rank = M.rank ∧
        rowSpace R = rowSpace M ∧
        LinearMap.ker D.mulVecLin = rowSpace M ∧
        (∀ i j, bitLenRat (N i j) ≤ 16 * n ^ 2 * L) ∧
        (∀ i j, bitLenRat (R i j) ≤ 16 * n ^ 2 * L) ∧
        (∀ i j, bitLenRat (D i j) ≤ 16 * n ^ 2 * L) := by
  obtain ⟨N, R, D, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    exists_rational_bases_bounded (tau := 3 * L) M hM
  have hbound := tauM_le_sixteen (tau := 3 * L) M le_rfl hn hLn hL4
  exact ⟨N, R, D, h1, h2, h3, h4, h5, h6,
    fun i j => le_trans (h7 i j) hbound,
    fun i j => le_trans (h8 i j) hbound,
    fun i j => le_trans (h9 i j) hbound⟩

/-- **结论 20(1) 的输入长度版本。**

把 `bitLenMat M ≤ 3L` 换成对输入长度本身的假设 `inputLen M ≤ 3L`：由
`bitLenMat_le_inputLen` 得 `bitLenMat M ≤ inputLen M ≤ 3L`，再调用
`exists_rational_bases_bitLen_le_sixteen`。 -/
theorem exists_rational_bases_bitLen_le_sixteen_of_inputLen {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℚ) {L : ℕ}
    (h : inputLen M ≤ 3 * L) (hn : 1 ≤ n) (hLn : n ≤ L) (hL4 : 4 ≤ L) :
    ∃ (N : Matrix (Fin n) (Fin (n - M.rank)) ℚ)
      (R : Matrix (Fin M.rank) (Fin n) ℚ)
      (D : Matrix (Fin (n - M.rank)) (Fin n) ℚ),
      M * N = 0 ∧ LinearMap.ker M.mulVecLin = LinearMap.range N.mulVecLin ∧
        N.rank = n - M.rank ∧ R.rank = M.rank ∧
        rowSpace R = rowSpace M ∧
        LinearMap.ker D.mulVecLin = rowSpace M ∧
        (∀ i j, bitLenRat (N i j) ≤ 16 * n ^ 2 * L) ∧
        (∀ i j, bitLenRat (R i j) ≤ 16 * n ^ 2 * L) ∧
        (∀ i j, bitLenRat (D i j) ≤ 16 * n ^ 2 * L) := by
  have hmn : 0 < m + n := by omega
  exact exists_rational_bases_bitLen_le_sixteen M
    (le_trans (bitLenMat_le_inputLen M hmn) h) hn hLn hL4


end Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.InputCompressionBounds
