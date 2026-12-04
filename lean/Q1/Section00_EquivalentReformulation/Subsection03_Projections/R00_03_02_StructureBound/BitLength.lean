import Mathlib

/-!
`Q1/Section00_EquivalentReformulation/Subsection03_Projections/R00_03_02_StructureBound/BitLength.lean`

00.03.02 附注（坐标变换到 `S`）位长估计的第一段：**Cramer 法则的分子/分母界**。

数学内容：对整数方阵 `B`，其伴随矩阵元素是 `(k-1)×(k-1)` 子式，故 `|adj B i j| ≤ k! M^k`；
`B⁻¹`（作为有理矩阵）的元素分子分母分别整除 `adj B i j` 与 `det B`，从而都受 `k! M^k` 控制。
这是把 `Y_S` 的元素写成子式之比、进而给出 `Y_S` 元素位长的关键一步。

本文件尚未接入 `Main.lean`：`Y_S` 的显式装配（枢轴行列、分块矩阵、列重排）与
`rowSpace = firstCoordSubmodule` 的行空间簿记仍未形式化。
-/

namespace Q1.Section00_EquivalentReformulation.Subsection03_Projections.StructureBound

open Matrix Finset

/-- **行列式的置换展开界**：若整数方阵 `A` 的元素绝对值不超过 `M`，则 `|det A| ≤ k! · M^k`。
证明用 `det = ∑ σ, sign σ · ∏ i, A (σ i) i`、`|sign σ| = 1` 与逐项 `∏ ≤ M^k`。 -/
theorem natAbs_det_le {k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ) (M : ℕ)
    (h : ∀ i j, (A i j).natAbs ≤ M) :
    A.det.natAbs ≤ k.factorial * M ^ k := by
  rw [Matrix.det_apply']
  have hterm : ∀ σ : Equiv.Perm (Fin k),
      (((↑↑(Equiv.Perm.sign σ) : ℤ) * ∏ i, A (σ i) i).natAbs) ≤ M ^ k := by
    intro σ
    rw [Int.natAbs_mul]
    have hsign : (↑↑(Equiv.Perm.sign σ) : ℤ).natAbs = 1 := by
      rw [← Int.isUnit_iff_natAbs_eq]
      exact Units.isUnit (Equiv.Perm.sign σ)
    rw [hsign, one_mul]
    have hprod : (∏ i, A (σ i) i).natAbs = ∏ i, (A (σ i) i).natAbs :=
      map_prod Int.natAbsHom (fun i => A (σ i) i) Finset.univ
    rw [hprod]
    calc (∏ i, (A (σ i) i).natAbs)
        ≤ M ^ (Finset.univ : Finset (Fin k)).card :=
          Finset.prod_le_pow_card _ _ _ (fun i _ => h (σ i) i)
      _ = M ^ k := by simp
  calc (∑ σ : Equiv.Perm (Fin k), (↑↑(Equiv.Perm.sign σ) : ℤ) * ∏ i, A (σ i) i).natAbs
      ≤ ∑ σ : Equiv.Perm (Fin k),
          (((↑↑(Equiv.Perm.sign σ) : ℤ) * ∏ i, A (σ i) i).natAbs) :=
        Int.natAbs_sum_le _ _
    _ ≤ ∑ σ : Equiv.Perm (Fin k), M ^ k := Finset.sum_le_sum (fun σ _ => hterm σ)
    _ = k.factorial * M ^ k := by
        simp [Finset.sum_const, Fintype.card_perm, Fintype.card_fin]

/-- **伴随矩阵元素的界**：整数方阵 `B` 的元素绝对值不超过 `M ≥ 1` 时，
`|adj B i j| ≤ k! · M^k`（`adjugate_apply` 把元素写成一次行替换后的行列式）。 -/
theorem adjugate_entry_natAbs_le {k : ℕ} (B : Matrix (Fin k) (Fin k) ℤ) (M : ℕ) (hM : 1 ≤ M)
    (hB : ∀ i j, (B i j).natAbs ≤ M) (i j : Fin k) :
    (B.adjugate i j).natAbs ≤ k.factorial * M ^ k := by
  rw [Matrix.adjugate_apply]
  apply natAbs_det_le _ M
  intro i' j'
  rw [Matrix.updateRow_apply]
  by_cases h : i' = j
  · simp only [h, ite_true]
    by_cases h2 : j' = i
    · simp [Pi.single_eq_same, h2, hM]
    · have h3 : j' ≠ i := h2
      simp [Pi.single_eq_of_ne h3]
  · simp only [h, ite_false]
    exact hB i' j'

/-- **逆矩阵元素的有理表达式**：`B.det ≠ 0` 时，`B⁻¹` 在 `(i,j)` 处的元素等于
`Rat.divInt (adj B i j) B.det`（即 `adj/det` 的有理数）。 -/
theorem inv_entry_eq_divInt {k : ℕ} (B : Matrix (Fin k) (Fin k) ℤ) (hd : B.det ≠ 0)
    (i j : Fin k) :
    (((B.map (Int.castRingHom ℚ))⁻¹) i j) = Rat.divInt (B.adjugate i j) B.det := by
  have hdet : (B.map (Int.castRingHom ℚ)).det = (B.det : ℚ) := by
    have h := RingHom.map_det (Int.castRingHom ℚ) B
    rw [RingHom.mapMatrix_apply] at h
    exact h.symm
  have hadj : (B.map (Int.castRingHom ℚ)).adjugate = B.adjugate.map (Int.castRingHom ℚ) := by
    have h := RingHom.map_adjugate (Int.castRingHom ℚ) B
    simp only [RingHom.mapMatrix_apply] at h
    exact h.symm
  rw [Matrix.inv_def, Ring.inverse_eq_inv, hdet, Matrix.smul_apply, smul_eq_mul]
  rw [hadj, Matrix.map_apply, Rat.divInt_eq_div, div_eq_inv_mul]
  simp

/-- **逆矩阵元素的分子/分母界**：整数方阵 `B`（元素绝对值 ≤ `M`，`M ≥ 1`，`det B ≠ 0`）的
有理逆矩阵元素，其既约分子绝对值与分母都不超过 `k! · M^k`。 -/
theorem inv_entry_num_den_le {k : ℕ} (B : Matrix (Fin k) (Fin k) ℤ) (M : ℕ) (hM : 1 ≤ M)
    (hB : ∀ i j, (B i j).natAbs ≤ M) (hd : B.det ≠ 0) (i j : Fin k) :
    (((B.map (Int.castRingHom ℚ))⁻¹) i j).num.natAbs ≤ k.factorial * M ^ k ∧
      (((B.map (Int.castRingHom ℚ))⁻¹) i j).den ≤ k.factorial * M ^ k := by
  rw [inv_entry_eq_divInt B hd]
  constructor
  · have hdvd : (Rat.divInt (B.adjugate i j) B.det).num ∣ B.adjugate i j :=
      Rat.num_dvd _ hd
    have hdvd' : (Rat.divInt (B.adjugate i j) B.det).num.natAbs ∣
        (B.adjugate i j).natAbs := (Int.natAbs_dvd_natAbs).mpr hdvd
    by_cases hadj0 : B.adjugate i j = 0
    · have hq0 : Rat.divInt (B.adjugate i j) B.det = 0 := by
        rw [hadj0, Rat.divInt_eq_div]
        simp
      rw [hq0]
      simp only [Rat.zero_num, Int.natAbs_zero]
      exact Nat.zero_le _
    · exact le_trans (Nat.le_of_dvd (Int.natAbs_pos.mpr hadj0) hdvd')
        (adjugate_entry_natAbs_le B M hM hB i j)
  · have hdvd : (↑(Rat.divInt (B.adjugate i j) B.det).den : ℤ) ∣ B.det :=
      Rat.den_dvd _ _
    have hdvd' : (Rat.divInt (B.adjugate i j) B.det).den ∣ B.det.natAbs := by
      have := (Int.natAbs_dvd_natAbs).mpr hdvd
      simpa using this
    exact le_trans (Nat.le_of_dvd (Int.natAbs_pos.mpr hd) hdvd')
      (natAbs_det_le B M hB)

end Q1.Section00_EquivalentReformulation.Subsection03_Projections.StructureBound
