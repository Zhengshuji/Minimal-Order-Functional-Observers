import Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.R02_04_01_RationalBasis.ChartData

/-!
# 结论 19：chart 数据的位长界（拼装骨架）

在 `ChartData.lean` 的位长机器之上，本文件把结论 19 的 chart 数据拼装成显式的
位长界：对 `[C; CA]` 用结论 18 得核基 `N`，再把 `A * N`、`[N AN]` 的位长传上去，
用 `exists_row_basis_bounded` 得到 `T = row[N AN]` 与 `S = row(AN)` 的有理基。

交空间 `𝒱 = T ∩ (S × S)` 的基见 `ChartInf.lean`；仍未形式化的是 `S × S` 的基矩阵、
`W₀` 的基与把 `W₀` 的基补成 `𝒱` 的基的 `E_Q`（见成果文档 4.2）。

无 `sorry`、无 `admit`、无新公理。
-/

open Matrix

namespace Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.RationalBasis

/-! ## 5.  chart 数据的位长参数 -/

/-- 乘积 `X * Y`（内维 `n`）的位长参数，取自 `bitLenMat_mul_le`。 -/
def prodBitLen (n τX τY : ℕ) : ℕ := (τX + τY) + (1 + n + n * (τX + τY))

/-- 拼接 `[X; Y]`、`[X Y]` 的位长参数，取自 `bitLenMat_vcat_le` / `bitLenMat_hcat_le`。 -/
def catBitLen (τX τY : ℕ) : ℕ := 2 * (τX + τY)

/-- `N = ker [C; CA]` 的**元素**位长界（结论 18 用在 `[C; CA]` 上）。 -/
noncomputable def chartNTau {n p : ℕ} (C : Matrix (Fin p) (Fin n) ℚ)
    (A : Matrix (Fin n) (Fin n) ℚ) (L : ℕ) : ℕ :=
  tauM (vcat C (C * A)) (catBitLen L (prodBitLen n L L))

/-- `N` 的**矩阵**位长界：由逐元素界 `chartNTau` 与
`bitLenMat_le_of_entry_le` 得到（`n - rank ≤ n`，故取 `(n * n + 1)` 倍）。 -/
noncomputable def chartNMatTau {n p : ℕ} (C : Matrix (Fin p) (Fin n) ℚ)
    (A : Matrix (Fin n) (Fin n) ℚ) (L : ℕ) : ℕ :=
  (n * n + 1) * chartNTau C A L

/-! ## 6.  `N`、`T`、`S` 的有界有理基 -/

/-- **结论 19 的 `N`、`T`、`S` 部分.** 设 `C`、`A` 的元素位长不超过 `L`，记
`k = n - rank [C; CA]`。则

* `N` 是 `[C; CA]` 的核基（`[C; CA] * N = 0`，`N.rank = k`），元素位长
  ≤ `chartNTau C A L`、矩阵位长 ≤ `chartNMatTau C A L`；
* `T = row[N AN]` 与 `S = row(AN)` 各有一组有理基（行数等于秩、行空间等于该行
  空间），元素位长分别 ≤ `tauM [N AN] (catBitLen _ _)` 与
  `tauM (AN) (prodBitLen n L _)`。

`T` 所在的 `Q^{2k}` 用 `Fin (k + k)` 表示，`[N AN]` 由 `hcat` 给出。 -/
theorem exists_chart_NTS_bounded {n p : ℕ} (C : Matrix (Fin p) (Fin n) ℚ)
    (A : Matrix (Fin n) (Fin n) ℚ) {L : ℕ}
    (hC : bitLenMat C ≤ L) (hA : bitLenMat A ≤ L) :
    ∃ (N : Matrix (Fin n) (Fin (n - (vcat C (C * A)).rank)) ℚ)
      (AT : Matrix (Fin (hcat N (A * N)).rank)
        (Fin ((n - (vcat C (C * A)).rank) + (n - (vcat C (C * A)).rank))) ℚ)
      (AS : Matrix (Fin (A * N).rank) (Fin (n - (vcat C (C * A)).rank)) ℚ),
      vcat C (C * A) * N = 0 ∧
        N.rank = n - (vcat C (C * A)).rank ∧
        bitLenMat N ≤ chartNMatTau C A L ∧
        rowSpace AT = rowSpace (hcat N (A * N)) ∧
        AT.rank = (hcat N (A * N)).rank ∧
        rowSpace AS = rowSpace (A * N) ∧
        AS.rank = (A * N).rank ∧
        (∀ i j, bitLenRat (N i j) ≤ chartNTau C A L) ∧
        (∀ i j, bitLenRat (AT i j)
          ≤ tauM (hcat N (A * N))
              (catBitLen (chartNMatTau C A L) (prodBitLen n L (chartNMatTau C A L)))) ∧
        (∀ i j, bitLenRat (AS i j) ≤ tauM (A * N) (prodBitLen n L (chartNMatTau C A L))) := by
  classical
  -- (1) the bit length of `[C; CA]`
  have hCA : bitLenMat (C * A) ≤ prodBitLen n L L := bitLenMat_mul_le C A hC hA
  have hcc : bitLenMat (vcat C (C * A)) ≤ catBitLen L (prodBitLen n L L) :=
    bitLenMat_vcat_le C (C * A) hC hCA
  -- (2) the kernel basis `N` by Claim 1 的核基部分（论文 Claim 18）
  obtain ⟨N, hN0, hNrank, hNbound, _hNden⟩ := exists_kernel_basis_bounded (vcat C (C * A)) hcc
  -- (3) the matrix bit length of `N`
  have hB : 1 ≤ chartNTau C A L := one_le_tauM (vcat C (C * A)) (catBitLen L (prodBitLen n L L))
  have hNmat : bitLenMat N ≤ chartNMatTau C A L := by
    have h1 : bitLenMat N ≤ n * (n - (vcat C (C * A)).rank) * chartNTau C A L
        + chartNTau C A L := bitLenMat_le_of_entry_le N hNbound hB
    have hk : n - (vcat C (C * A)).rank ≤ n := Nat.sub_le _ _
    have h2 : n * (n - (vcat C (C * A)).rank) * chartNTau C A L
        ≤ n * n * chartNTau C A L :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left n hk)
    unfold chartNMatTau
    nlinarith
  -- (4) the bit length of `AN` and of `[N AN]`
  have hAN : bitLenMat (A * N) ≤ prodBitLen n L (chartNMatTau C A L) :=
    bitLenMat_mul_le A N hA hNmat
  have hTN : bitLenMat (hcat N (A * N))
      ≤ catBitLen (chartNMatTau C A L) (prodBitLen n L (chartNMatTau C A L)) :=
    bitLenMat_hcat_le N (A * N) hNmat hAN
  -- (5) the row bases of `[N AN]` and of `AN`
  obtain ⟨AT, hATrank, hATspan, hATbound⟩ := exists_row_basis_bounded (hcat N (A * N)) hTN
  obtain ⟨AS, hASrank, hASspan, hASbound⟩ := exists_row_basis_bounded (A * N) hAN
  exact ⟨N, AT, AS, hN0, hNrank, hNmat, hATspan, hATrank, hASspan, hASrank, hNbound, hATbound,
    hASbound⟩

end Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.RationalBasis
