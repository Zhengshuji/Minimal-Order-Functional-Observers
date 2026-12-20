import Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.R02_04_02_RationalBasis.RationalBasis

/-!
# 结论 19：chart 数据的位长界

本文件形式化 02.04.02 的**结论 19**（有理 chart 数据的位长界）中可独立陈述的
位长机器：有理数有限和、矩阵乘积、行列拼接的位长增长，以及把「有界生成组」化为
「有界有理基」。

## 与文档的对应

文档 3.2 表中「结论 19（chart 数据）」一行是未形式化项。它的数学内容分两层：

* **位长机器**（本文件）：`bitLenRat_sum_le`、`bitLenMat_mul_le`、
  `bitLenMat_vcat_le`、`bitLenMat_hcat_le`、`bitLenMat_le_of_entry_le`。这些把
  输入块 `C`、`A`、`L₀` 的位长传递到 `A * N`、`[N AN]`、`[A_Tᵀ  -A_Uᵀ]`、
  `Kᵀ A_T`、`[E₀; F_V]` 这些构造出来的矩阵上。
* **chart 数据的存在性**：`N`、`T`、`S` 见 `ChartAssembly.lean`；交空间 `𝒱` 的
  有界有理基见 `ChartInf.lean`（`exists_inf_basis_bounded`）；把 `W₀` 的基补成
  `𝒱` 的基的 `E_Q` 仍未形式化。

「在 poly(𝓛) 位操作内算出」与结论 18 一样**不形式化**（见 `RationalBasis.lean`
的文件头说明）：只形式化存在性与元素位长界。

无 `sorry`、无 `admit`、无新公理。
-/

open Matrix

namespace Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.RationalBasis

/-! ## 1.  有理数的有限和 -/

/-- **有限和的位长界.** `k` 个有理数之和的位长至多比各项位长之和多 `1 + k`
位（每加一次进一位，最后加一个常数位）。 -/
theorem bitLenRat_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℚ) :
    bitLenRat (∑ i ∈ s, f i) ≤ 1 + s.card + ∑ i ∈ s, bitLenRat (f i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [bitLenRat_zero]
  · intro a t ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 : bitLenRat (f a + ∑ i ∈ t, f i)
        ≤ 1 + bitLenRat (f a) + bitLenRat (∑ i ∈ t, f i) := bitLenRat_add _ _
    omega

/-! ## 2.  从「分母界 + 元素位长界」到矩阵位长界 -/

/-- **矩阵位长的组合引理.** 若矩阵 `A` 的公共分母不超过 `D`、每个元素的位长不超过
`B`，则 `bitLenMat A ≤ D.size + B`。

证明只用 `bitLenMat` 的定义与逐元素估计
`bitLenInt (A.num i j) ≤ A.den.size + bitLenRat (A i j)`，不需要分母的整除信息。 -/
theorem bitLenMat_le_of_den_le {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℚ) {D B : ℕ}
    (hden : A.den ≤ D) (hent : ∀ i j, bitLenRat (A i j) ≤ B) :
    bitLenMat A ≤ D.size + B := by
  refine max_le ?_ ?_
  · exact le_trans (Nat.size_le_size hden) (Nat.le_add_right _ _)
  · refine Finset.sup_le ?_
    intro p _
    have h1 : bitLenInt (A.num p.1 p.2) ≤ A.den.size + bitLenRat (A p.1 p.2) :=
      mat_bitLenInt_num_le A p.1 p.2
    have h2 : A.den.size ≤ D.size := Nat.size_le_size hden
    have h3 : bitLenRat (A p.1 p.2) ≤ B := hent p.1 p.2
    omega

/-- **只用元素位长的矩阵位长界.** 若每个元素的位长不超过 `B ≥ 1`，则公共分母整除
各元素分母之积，故 `bitLenMat A ≤ m k B + B`。

这条引理把 `exists_kernel_basis_bounded`（它只给逐元素界）的结论升级成
`bitLenMat` 界，从而可以继续做乘法与拼接。 -/
theorem bitLenMat_le_of_entry_le {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℚ) {B : ℕ}
    (h : ∀ i j, bitLenRat (A i j) ≤ B) (hB : 1 ≤ B) :
    bitLenMat A ≤ m * k * B + B := by
  classical
  -- the denominator divides the product of the entry denominators
  have hdvd : A.den ∣ ∏ i, ∏ j, (A i j).den := by
    rw [Matrix.den_dvd_iff]
    intro i j
    exact (Finset.dvd_prod_of_mem (f := fun j => (A i j).den) (Finset.mem_univ j)).trans
      (Finset.dvd_prod_of_mem (f := fun i => ∏ j, (A i j).den) (Finset.mem_univ i))
  have hprodpos : 0 < ∏ i, ∏ j, (A i j).den :=
    Finset.prod_pos (fun i _ => Finset.prod_pos (fun j _ => Rat.den_pos (A i j)))
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · -- no rows: `A.den = 1` and the sup is empty
    have hden1 : A.den = 1 := Nat.dvd_one.mp (by
      rw [Matrix.den_dvd_iff]
      intro i j
      exact absurd i.isLt (Nat.not_lt_zero _))
    have hden : A.den.size = 1 := by rw [hden1]; decide
    have hsup : (Finset.univ.sup (fun p : Fin 0 × Fin k => bitLenInt (A.num p.1 p.2))) = 0 := by
      refine le_antisymm ?_ (Nat.zero_le _)
      refine Finset.sup_le ?_
      intro p _
      exact absurd p.1.isLt (Nat.not_lt_zero _)
    unfold bitLenMat
    rw [hden, hsup]
    simp only [max_eq_left (Nat.zero_le 1)]
    omega
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · -- no columns
      have hden1 : A.den = 1 := Nat.dvd_one.mp (by
        rw [Matrix.den_dvd_iff]
        intro i j
        exact absurd j.isLt (Nat.not_lt_zero _))
      have hden : A.den.size = 1 := by rw [hden1]; decide
      have hsup : (Finset.univ.sup (fun p : Fin m × Fin 0 => bitLenInt (A.num p.1 p.2))) = 0 := by
        refine le_antisymm ?_ (Nat.zero_le _)
        refine Finset.sup_le ?_
        intro p _
        exact absurd p.2.isLt (Nat.not_lt_zero _)
      unfold bitLenMat
      rw [hden, hsup]
      simp only [max_eq_left (Nat.zero_le 1)]
      omega
    · -- the genuine case: at least one row and one column
      have hu_m : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      have hu_n : ∀ i : Fin m, (Finset.univ : Finset (Fin k)).Nonempty :=
        fun _ => ⟨⟨0, hk⟩, Finset.mem_univ _⟩
      have hdenle : A.den.size ≤ m * k * B := by
        calc A.den.size ≤ (∏ i, ∏ j, (A i j).den).size :=
              Nat.size_le_size (Nat.le_of_dvd hprodpos hdvd)
          _ ≤ ∑ i, ((∏ j, (A i j).den)).size := nat_size_prod_le _ _ hu_m
          _ ≤ ∑ i, ∑ j, ((A i j).den).size :=
              Finset.sum_le_sum (fun i _ => nat_size_prod_le _ _ (hu_n i))
          _ ≤ ∑ i, ∑ j, B := Finset.sum_le_sum (fun i _ =>
              Finset.sum_le_sum (fun j _ =>
                (nat_size_den_le_bitLenRat (A i j)).trans (h i j)))
          _ = m * k * B := by
              rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ,
                Fintype.card_fin, Fintype.card_fin, Nat.nsmul_eq_mul, Nat.nsmul_eq_mul]
              ring
      refine max_le (le_trans hdenle (Nat.le_add_right _ _)) ?_
      refine Finset.sup_le ?_
      intro p _
      have h1 : bitLenInt (A.num p.1 p.2) ≤ A.den.size + bitLenRat (A p.1 p.2) :=
        mat_bitLenInt_num_le A p.1 p.2
      have h2 : bitLenRat (A p.1 p.2) ≤ B := h p.1 p.2
      omega

/-! ## 3.  乘积的位长界 -/

/-- **和的分母界.** 若一组有理数的每个分母都整除 `D`，则它们的和的分母也整除
`D`（分母整除分母的最小公倍数，而最小公倍数整除 `D`）。 -/
theorem rat_sum_den_dvd {ι : Type*} (s : Finset ι) (f : ι → ℚ) {D : ℕ}
    (h : ∀ i ∈ s, (f i).den ∣ D) : (∑ i ∈ s, f i).den ∣ D := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro h
    simp
  · intro a t ha ih h
    rw [Finset.sum_insert ha]
    refine (Rat.add_den_dvd_lcm (f a) (∑ i ∈ t, f i)).trans (Nat.lcm_dvd ?_ ?_)
    · exact h a (Finset.mem_insert_self a t)
    · exact ih (fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- **乘积的公共分母.** `(X * Y).den ≤ X.den * Y.den`：每个元素是若干
「`X` 的元素乘 `Y` 的元素」之和，每项分母整除 `X.den * Y.den`。 -/
theorem mat_den_mul_le {m n k : ℕ} (X : Matrix (Fin m) (Fin n) ℚ) (Y : Matrix (Fin n) (Fin k) ℚ) :
    (X * Y).den ≤ X.den * Y.den := by
  classical
  have hdvd : (X * Y).den ∣ X.den * Y.den := by
    rw [Matrix.den_dvd_iff]
    intro i j
    rw [Matrix.mul_apply]
    refine rat_sum_den_dvd _ _ ?_
    intro t _
    exact (Rat.mul_den_dvd (X i t) (Y t j)).trans
      (Nat.mul_dvd_mul (mat_den_dvd X i t) (mat_den_dvd Y t j))
  exact Nat.le_of_dvd (Nat.mul_pos (mat_den_pos X) (mat_den_pos Y)) hdvd

/-- **乘积的元素位长.** 乘积的每个元素是 `n` 项之和，每项位长 ≤ `τX + τY`，
故 ≤ `1 + n + n (τX + τY)`。 -/
theorem bitLenRat_mul_apply_le {m n k : ℕ} (X : Matrix (Fin m) (Fin n) ℚ)
    (Y : Matrix (Fin n) (Fin k) ℚ) {τX τY : ℕ}
    (hX : bitLenMat X ≤ τX) (hY : bitLenMat Y ≤ τY) (i : Fin m) (j : Fin k) :
    bitLenRat ((X * Y) i j) ≤ 1 + n + n * (τX + τY) := by
  classical
  rw [Matrix.mul_apply]
  have hterm : ∀ t : Fin n, bitLenRat (X i t * Y t j) ≤ τX + τY := by
    intro t
    refine (bitLenRat_mul _ _).trans (Nat.add_le_add ?_ ?_)
    · exact (bitLenRat_le_bitLenMat X i t).trans hX
    · exact (bitLenRat_le_bitLenMat Y t j).trans hY
  have hsum := bitLenRat_sum_le (Finset.univ : Finset (Fin n)) (fun t => X i t * Y t j)
  have hsum2 : ∑ t : Fin n, bitLenRat (X i t * Y t j) ≤ n * (τX + τY) := by
    calc ∑ t : Fin n, bitLenRat (X i t * Y t j) ≤ ∑ _t : Fin n, (τX + τY) :=
          Finset.sum_le_sum (fun t _ => hterm t)
      _ = n * (τX + τY) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
  calc bitLenRat (∑ t, X i t * Y t j)
      ≤ 1 + (Finset.univ : Finset (Fin n)).card + ∑ t : Fin n, bitLenRat (X i t * Y t j) := hsum
    _ = 1 + n + ∑ t : Fin n, bitLenRat (X i t * Y t j) := by
        rw [Finset.card_univ, Fintype.card_fin]
    _ ≤ 1 + n + n * (τX + τY) := Nat.add_le_add_left hsum2 _

/-- **乘积的矩阵位长界.** `bitLenMat (X * Y) ≤ (τX + τY) + (1 + n + n (τX + τY))`。 -/
theorem bitLenMat_mul_le {m n k : ℕ} (X : Matrix (Fin m) (Fin n) ℚ)
    (Y : Matrix (Fin n) (Fin k) ℚ) {τX τY : ℕ}
    (hX : bitLenMat X ≤ τX) (hY : bitLenMat Y ≤ τY) :
    bitLenMat (X * Y) ≤ (τX + τY) + (1 + n + n * (τX + τY)) := by
  have hden : (X.den * Y.den).size ≤ τX + τY :=
    (nat_size_mul_le _ _).trans
      (Nat.add_le_add ((mat_den_size_le_bitLenMat X).trans hX)
        ((mat_den_size_le_bitLenMat Y).trans hY))
  refine (bitLenMat_le_of_den_le (X * Y) (D := X.den * Y.den)
    (B := 1 + n + n * (τX + τY)) (mat_den_mul_le X Y)
    (fun i j => bitLenRat_mul_apply_le X Y hX hY i j)).trans ?_
  omega

/-! ## 4.  竖直与水平拼接 -/

/-- **竖直拼接.** `[vcat X Y]` 是把 `X`（`m₁` 行）堆在 `Y`（`m₂` 行）上面得到的
`(m₁ + m₂) × n` 矩阵，用 `Fin.append` 定义使得两个行块按定义可投影。 -/
def vcat {m₁ m₂ n : ℕ} (X : Matrix (Fin m₁) (Fin n) ℚ) (Y : Matrix (Fin m₂) (Fin n) ℚ) :
    Matrix (Fin (m₁ + m₂)) (Fin n) ℚ :=
  Fin.append X Y

/-- **水平拼接.** `[hcat X Y] = [X Y]`：把 `X`（`n₁` 列）接在 `Y`（`n₂` 列）左边，
得到 `m × (n₁ + n₂)` 矩阵。 -/
def hcat {m n₁ n₂ : ℕ} (X : Matrix (Fin m) (Fin n₁) ℚ) (Y : Matrix (Fin m) (Fin n₂) ℚ) :
    Matrix (Fin m) (Fin (n₁ + n₂)) ℚ :=
  fun i => Fin.append (X i) (Y i)

@[simp] theorem vcat_apply_left {m₁ m₂ n : ℕ} (X : Matrix (Fin m₁) (Fin n) ℚ)
    (Y : Matrix (Fin m₂) (Fin n) ℚ) (i : Fin m₁) (j : Fin n) :
    vcat X Y (Fin.castAdd m₂ i) j = X i j :=
  congrFun (Fin.append_left X Y i) j

@[simp] theorem vcat_apply_right {m₁ m₂ n : ℕ} (X : Matrix (Fin m₁) (Fin n) ℚ)
    (Y : Matrix (Fin m₂) (Fin n) ℚ) (i : Fin m₂) (j : Fin n) :
    vcat X Y (Fin.natAdd m₁ i) j = Y i j :=
  congrFun (Fin.append_right X Y i) j

@[simp] theorem hcat_apply_left {m n₁ n₂ : ℕ} (X : Matrix (Fin m) (Fin n₁) ℚ)
    (Y : Matrix (Fin m) (Fin n₂) ℚ) (i : Fin m) (j : Fin n₁) :
    hcat X Y i (Fin.castAdd n₂ j) = X i j :=
  Fin.append_left (X i) (Y i) j

@[simp] theorem hcat_apply_right {m n₁ n₂ : ℕ} (X : Matrix (Fin m) (Fin n₁) ℚ)
    (Y : Matrix (Fin m) (Fin n₂) ℚ) (i : Fin m) (j : Fin n₂) :
    hcat X Y i (Fin.natAdd n₁ j) = Y i j :=
  Fin.append_right (X i) (Y i) j

/-- 竖直拼接的公共分母仍整除两块分母之积。 -/
theorem mat_den_vcat_le {m₁ m₂ n : ℕ} (X : Matrix (Fin m₁) (Fin n) ℚ)
    (Y : Matrix (Fin m₂) (Fin n) ℚ) : (vcat X Y).den ≤ X.den * Y.den := by
  classical
  have hdvd : (vcat X Y).den ∣ X.den * Y.den := by
    rw [Matrix.den_dvd_iff]
    intro i j
    refine Fin.addCases (motive := fun i => (vcat X Y i j).den ∣ X.den * Y.den) ?_ ?_ i
    · intro a
      rw [vcat_apply_left]
      exact (mat_den_dvd X a j).trans (Nat.dvd_mul_right _ _)
    · intro b
      rw [vcat_apply_right]
      exact (mat_den_dvd Y b j).trans (Nat.dvd_mul_left _ _)
  exact Nat.le_of_dvd (Nat.mul_pos (mat_den_pos X) (mat_den_pos Y)) hdvd

/-- 水平拼接的公共分母仍整除两块分母之积。 -/
theorem mat_den_hcat_le {m n₁ n₂ : ℕ} (X : Matrix (Fin m) (Fin n₁) ℚ)
    (Y : Matrix (Fin m) (Fin n₂) ℚ) : (hcat X Y).den ≤ X.den * Y.den := by
  classical
  have hdvd : (hcat X Y).den ∣ X.den * Y.den := by
    rw [Matrix.den_dvd_iff]
    intro i j
    refine Fin.addCases (motive := fun j => (hcat X Y i j).den ∣ X.den * Y.den) ?_ ?_ j
    · intro a
      rw [hcat_apply_left]
      exact (mat_den_dvd X i a).trans (Nat.dvd_mul_right _ _)
    · intro b
      rw [hcat_apply_right]
      exact (mat_den_dvd Y i b).trans (Nat.dvd_mul_left _ _)
  exact Nat.le_of_dvd (Nat.mul_pos (mat_den_pos X) (mat_den_pos Y)) hdvd

/-- 竖直拼接的元素位长。 -/
theorem bitLenRat_vcat_apply_le {m₁ m₂ n : ℕ} (X : Matrix (Fin m₁) (Fin n) ℚ)
    (Y : Matrix (Fin m₂) (Fin n) ℚ) {τX τY : ℕ}
    (hX : bitLenMat X ≤ τX) (hY : bitLenMat Y ≤ τY) (i : Fin (m₁ + m₂)) (j : Fin n) :
    bitLenRat (vcat X Y i j) ≤ τX + τY := by
  refine Fin.addCases (motive := fun i => bitLenRat (vcat X Y i j) ≤ τX + τY) ?_ ?_ i
  · intro a
    rw [vcat_apply_left]
    exact (bitLenRat_le_bitLenMat X a j).trans (by omega)
  · intro b
    rw [vcat_apply_right]
    exact (bitLenRat_le_bitLenMat Y b j).trans (by omega)

/-- 水平拼接的元素位长。 -/
theorem bitLenRat_hcat_apply_le {m n₁ n₂ : ℕ} (X : Matrix (Fin m) (Fin n₁) ℚ)
    (Y : Matrix (Fin m) (Fin n₂) ℚ) {τX τY : ℕ}
    (hX : bitLenMat X ≤ τX) (hY : bitLenMat Y ≤ τY) (i : Fin m) (j : Fin (n₁ + n₂)) :
    bitLenRat (hcat X Y i j) ≤ τX + τY := by
  refine Fin.addCases (motive := fun j => bitLenRat (hcat X Y i j) ≤ τX + τY) ?_ ?_ j
  · intro a
    rw [hcat_apply_left]
    exact (bitLenRat_le_bitLenMat X i a).trans (by omega)
  · intro b
    rw [hcat_apply_right]
    exact (bitLenRat_le_bitLenMat Y i b).trans (by omega)

/-- **竖直拼接的矩阵位长界.** `bitLenMat [X; Y] ≤ 2 (τX + τY)`。 -/
theorem bitLenMat_vcat_le {m₁ m₂ n : ℕ} (X : Matrix (Fin m₁) (Fin n) ℚ)
    (Y : Matrix (Fin m₂) (Fin n) ℚ) {τX τY : ℕ}
    (hX : bitLenMat X ≤ τX) (hY : bitLenMat Y ≤ τY) :
    bitLenMat (vcat X Y) ≤ 2 * (τX + τY) := by
  have hden : (X.den * Y.den).size ≤ τX + τY :=
    (nat_size_mul_le _ _).trans
      (Nat.add_le_add ((mat_den_size_le_bitLenMat X).trans hX)
        ((mat_den_size_le_bitLenMat Y).trans hY))
  refine (bitLenMat_le_of_den_le (vcat X Y) (D := X.den * Y.den) (B := τX + τY)
    (mat_den_vcat_le X Y) (fun i j => bitLenRat_vcat_apply_le X Y hX hY i j)).trans ?_
  omega

/-- **水平拼接的矩阵位长界.** `bitLenMat [X Y] ≤ 2 (τX + τY)`。 -/
theorem bitLenMat_hcat_le {m n₁ n₂ : ℕ} (X : Matrix (Fin m) (Fin n₁) ℚ)
    (Y : Matrix (Fin m) (Fin n₂) ℚ) {τX τY : ℕ}
    (hX : bitLenMat X ≤ τX) (hY : bitLenMat Y ≤ τY) :
    bitLenMat (hcat X Y) ≤ 2 * (τX + τY) := by
  have hden : (X.den * Y.den).size ≤ τX + τY :=
    (nat_size_mul_le _ _).trans
      (Nat.add_le_add ((mat_den_size_le_bitLenMat X).trans hX)
        ((mat_den_size_le_bitLenMat Y).trans hY))
  refine (bitLenMat_le_of_den_le (hcat X Y) (D := X.den * Y.den) (B := τX + τY)
    (mat_den_hcat_le X Y) (fun i j => bitLenRat_hcat_apply_le X Y hX hY i j)).trans ?_
  omega

end Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.RationalBasis
