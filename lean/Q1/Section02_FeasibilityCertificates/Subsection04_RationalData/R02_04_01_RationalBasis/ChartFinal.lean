import Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.R02_04_01_RationalBasis.ChartCompletion
import Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.R02_04_01_RationalBasis.ChartInf

/-!
# 结论 19：chart 数据的整体位长界

把三块拼起来：

* `exists_chart_NTS_bounded`：`N = ker [C; CA]` 的基、`T = row[N AN]` 与 `S = row(AN)`
  的有理基 `A_T`、`A_S`；
* `ChartPair`：`S × S` 的基矩阵 `ssMat A_S` 与 `rowSpace (ssMat A_S) = pairSpace (rowSpace A_S)`；
* `exists_inf_basis_bounded`：`𝒱 = T ∩ (S × S)` 的有理基 `A_V`；
* `exists_completion_bounded`：把 `W₀` 的基 `E₀` 补成 `𝒱` 的基的 `E_Q`。

最终给出六项数据 `N, A_T, A_S, A_V, E₀, E_Q` 与全部位长界（对任意 `W₀` 的矩阵表示
`M₀ ⊆ 𝒱`）。「在 poly(𝓛) 位操作内算出」与结论 18 一致，仍不形式化。

无 `sorry`、无 `admit`、无新公理。
-/

open Matrix

namespace Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.RationalBasis

/-! ## 18.  位长参数 -/

/-- `A_T`（`T = row[N AN]` 的基）的**矩阵**位长界（由逐元素界经
`bitLenMat_le_of_entry_le` 得到）。 -/
noncomputable def chartTTau {n p : ℕ} (C : Matrix (Fin p) (Fin n) ℚ)
    (A : Matrix (Fin n) (Fin n) ℚ) {k : ℕ} (N : Matrix (Fin n) (Fin k) ℚ) (L : ℕ) : ℕ :=
  (hcat N (A * N)).rank * (k + k)
      * tauM (hcat N (A * N)) (catBitLen (chartNMatTau C A L) (prodBitLen n L (chartNMatTau C A L)))
    + tauM (hcat N (A * N)) (catBitLen (chartNMatTau C A L) (prodBitLen n L (chartNMatTau C A L)))

/-- `A_S`（`S = row(AN)` 的基）的**矩阵**位长界。 -/
noncomputable def chartSTau {n p : ℕ} (C : Matrix (Fin p) (Fin n) ℚ)
    (A : Matrix (Fin n) (Fin n) ℚ) {k : ℕ} (N : Matrix (Fin n) (Fin k) ℚ) (L : ℕ) : ℕ :=
  (A * N).rank * k * tauM (A * N) (prodBitLen n L (chartNMatTau C A L))
    + tauM (A * N) (prodBitLen n L (chartNMatTau C A L))

/-- `ssMat A_S`（`S × S` 的基矩阵）的位长界。 -/
noncomputable def chartSSTau {n p : ℕ} (C : Matrix (Fin p) (Fin n) ℚ)
    (A : Matrix (Fin n) (Fin n) ℚ) {k : ℕ} (N : Matrix (Fin n) (Fin k) ℚ) (L : ℕ) : ℕ :=
  catBitLen (chartSTau C A N L) (chartSTau C A N L)

/-- `𝒱` 的构造所用的统一输入位长界（`A_T` 与 `ssMat A_S` 的界取大）。 -/
noncomputable def chartVInTau {n p : ℕ} (C : Matrix (Fin p) (Fin n) ℚ)
    (A : Matrix (Fin n) (Fin n) ℚ) {k : ℕ} (N : Matrix (Fin n) (Fin k) ℚ) (L : ℕ) : ℕ :=
  max (chartTTau C A N L) (chartSSTau C A N L)

/-! ## 19.  chart 数据的整体定理 -/

/-- **结论 19（chart 数据的位长界）.** 设 `C`、`A` 的元素位长不超过 `L`，记
`k = n - rank [C; CA]`。则存在

* `N`：`[C; CA]` 的核基（`[C; CA] N = 0`、`N.rank = k`）；
* `A_T`：`T = row[N AN]` 的有理基；
* `A_S`：`S = row(AN)` 的有理基；
* `A_V`：`𝒱 = T ∩ (S × S)` 的有理基（`S × S` 由 `pairSpace (rowSpace A_S)` 表示）；

使 `T`、`S`、`𝒱` 的行空间与秩都正确，且 `N, A_T, A_S, A_V` 的元素位长不超过
显式界；并且**对任意**`W₀ = row M₀ ⊆ 𝒱`（`M₀` 的元素位长 ≤ `τ₀`），存在 `W₀` 的有理基
`E₀` 与补全矩阵 `E_Q`，使 `[E₀; E_Q]` 是 `𝒱` 的基（行空间等于 `row A_V`、秩等于
`dim 𝒱`），元素位长分别不超过 `tauM M₀ τ₀` 与 `A_V` 的位长界。 -/
theorem exists_chart_data_bounded {n p : ℕ} (C : Matrix (Fin p) (Fin n) ℚ)
    (A : Matrix (Fin n) (Fin n) ℚ) {L : ℕ}
    (hC : bitLenMat C ≤ L) (hA : bitLenMat A ≤ L) :
    ∃ (k : ℕ) (N : Matrix (Fin n) (Fin k) ℚ)
      (dT dS dV : ℕ)
      (AT : Matrix (Fin dT) (Fin (k + k)) ℚ)
      (AS : Matrix (Fin dS) (Fin k) ℚ)
      (AV : Matrix (Fin dV) (Fin (k + k)) ℚ)
      (K : Matrix (Fin (dT + (dS + dS)))
        (Fin ((dT + (dS + dS)) - (stackedTranspose AT (ssMat AS)).rank)) ℚ),
      k = n - (vcat C (C * A)).rank ∧
        vcat C (C * A) * N = 0 ∧
        N.rank = k ∧
        rowSpace AT = rowSpace (hcat N (A * N)) ∧ AT.rank = dT ∧
        rowSpace AS = rowSpace (A * N) ∧ AS.rank = dS ∧
        rowSpace AV = rowSpace AT ⊓ pairSpace (rowSpace AS) ∧ AV.rank = dV ∧
        (∀ i j, bitLenRat (N i j) ≤ chartNTau C A L) ∧
        (∀ i j, bitLenRat (AT i j) ≤ chartTTau C A N L) ∧
        (∀ i j, bitLenRat (AS i j) ≤ chartSTau C A N L) ∧
        (∀ i j, bitLenRat (AV i j)
          ≤ tauM (infGen K AT) (infGenBound AT (ssMat AS) (chartVInTau C A N L))) ∧
        ∀ (m0 : ℕ) (M0 : Matrix (Fin m0) (Fin (k + k)) ℚ) (τ0 : ℕ),
          bitLenMat M0 ≤ τ0 → rowSpace M0 ≤ rowSpace AV →
            ∃ (dW : ℕ) (E0 : Matrix (Fin dW) (Fin (k + k)) ℚ)
              (EQ : Matrix (Fin (dV - dW)) (Fin (k + k)) ℚ),
              rowSpace E0 = rowSpace M0 ∧ E0.rank = dW ∧
                rowSpace (vcat E0 EQ) = rowSpace AV ∧ (vcat E0 EQ).rank = dV ∧
                (∀ i j, bitLenRat (E0 i j) ≤ tauM M0 τ0) ∧
                (∀ i j, bitLenRat (EQ i j)
                  ≤ tauM (infGen K AT) (infGenBound AT (ssMat AS) (chartVInTau C A N L))) := by
  classical
  -- (1) `N`, `A_T`, `A_S`
  obtain ⟨N, AT, AS, hN0, hNrank, hNmat, hATspan, hATrank, hASspan, hASrank, hNbound,
    hATbound, hASbound⟩ := exists_chart_NTS_bounded C A hC hA
  -- (2) their matrix bit lengths
  have hATb : bitLenMat AT ≤ chartTTau C A N L :=
    bitLenMat_le_of_entry_le AT hATbound (one_le_tauM (hcat N (A * N)) _)
  have hASb : bitLenMat AS ≤ chartSTau C A N L :=
    bitLenMat_le_of_entry_le AS hASbound (one_le_tauM (A * N) _)
  have hSSb : bitLenMat (ssMat AS) ≤ chartSSTau C A N L := bitLenMat_ssMat_le AS hASb
  -- (3) the unified input bound for `𝒱`
  have hATmax : bitLenMat AT ≤ chartVInTau C A N L := le_trans hATb (le_max_left _ _)
  have hSSmax : bitLenMat (ssMat AS) ≤ chartVInTau C A N L := le_trans hSSb (le_max_right _ _)
  -- (4) `𝒱 = T ∩ (S × S)` and its basis
  obtain ⟨K, dV, AV, hK0, hAVspan, hAVrank, hAVbound⟩ :=
    exists_inf_basis_bounded AT (ssMat AS) hATmax hSSmax
  have hAVspan' : rowSpace AV = rowSpace AT ⊓ pairSpace (rowSpace AS) := by
    rw [hAVspan, rowSpace_ssMat]
  -- (5) `W₀`, `E₀` and `E_Q`
  have hW : ∀ (m0 : ℕ) (M0 : Matrix (Fin m0) (Fin (n - (vcat C (C * A)).rank + (n - (vcat C (C * A)).rank)))
        ℚ) (τ0 : ℕ), bitLenMat M0 ≤ τ0 →
      rowSpace M0 ≤ rowSpace AV →
        ∃ (dW : ℕ)
          (E0 : Matrix (Fin dW) (Fin (n - (vcat C (C * A)).rank + (n - (vcat C (C * A)).rank))) ℚ)
          (EQ : Matrix (Fin (dV - dW))
            (Fin (n - (vcat C (C * A)).rank + (n - (vcat C (C * A)).rank))) ℚ),
          rowSpace E0 = rowSpace M0 ∧ E0.rank = dW ∧
            rowSpace (vcat E0 EQ) = rowSpace AV ∧ (vcat E0 EQ).rank = dV ∧
            (∀ i j, bitLenRat (E0 i j) ≤ tauM M0 τ0) ∧
            (∀ i j, bitLenRat (EQ i j)
              ≤ tauM (infGen K AT) (infGenBound AT (ssMat AS) (chartVInTau C A N L))) := by
    intro m0 M0 τ0 hM0 hMW
    obtain ⟨E0, hE0rank, hE0span, hE0bound⟩ := exists_row_basis_bounded M0 hM0
    have hsubE : rowSpace E0 ≤ rowSpace AV := by
      rw [hE0span]
      exact hMW
    obtain ⟨EQ, hEQspan, hEQrank, hEQbound⟩ :=
      exists_completion_bounded AV E0 hAVbound hsubE hAVrank hE0rank
    exact ⟨M0.rank, E0, EQ, hE0span, hE0rank, hEQspan, hEQrank, hE0bound, hEQbound⟩
  have hATentry : ∀ i j, bitLenRat (AT i j) ≤ chartTTau C A N L := by
    intro i j
    refine le_trans (hATbound i j) ?_
    unfold chartTTau
    omega
  have hASentry : ∀ i j, bitLenRat (AS i j) ≤ chartSTau C A N L := by
    intro i j
    refine le_trans (hASbound i j) ?_
    unfold chartSTau
    omega
  exact ⟨n - (vcat C (C * A)).rank, N, (hcat N (A * N)).rank, (A * N).rank, dV, AT, AS,
    AV, K, rfl, hN0, hNrank, hATspan, hATrank, hASspan, hASrank, hAVspan', hAVrank, hNbound,
    hATentry, hASentry, hAVbound, hW⟩

end Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.RationalBasis
