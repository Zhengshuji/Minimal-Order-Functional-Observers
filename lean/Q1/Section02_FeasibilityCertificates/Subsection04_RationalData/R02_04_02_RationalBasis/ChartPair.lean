import Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.R02_04_02_RationalBasis.ChartAssembly

/-!
# `S × S` 的基矩阵与行空间刻画

结论 19 的 `𝒱 = T ∩ (S × S)` 需要 `S × S` 的有理基矩阵。本文件定义

* `leftSlice` / `rightSlice`：`Q^{2k} → Q^k` 的两个半片投影（`Fin.castAdd` / `Fin.natAdd`）；
* `pairSpace S = (S × S) ⊆ Q^{2k}`：两个半片都落在 `S` 里的向量构成的子空间；
* `ssMat A_S`：行 `(A_Sᵢ, 0)`、`(0, A_Sⱼ)` 的基矩阵，并证明
  `rowSpace (ssMat A_S) = pairSpace (rowSpace A_S)`，以及位长界。

无 `sorry`、无 `admit`、无新公理。
-/

open Matrix

namespace Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.RationalBasis

/-! ## 12.  半片投影与 `S × S` -/

/-- 左半片：`w ↦ (w 0, …, w (k-1))`。 -/
def leftSlice {k : ℕ} : (Fin (k + k) → ℚ) →ₗ[ℚ] (Fin k → ℚ) where
  toFun := fun w i => w (Fin.castAdd k i)
  map_add' := by intro x y; funext i; rfl
  map_smul' := by intro a x; funext i; rfl

/-- 右半片。 -/
def rightSlice {k : ℕ} : (Fin (k + k) → ℚ) →ₗ[ℚ] (Fin k → ℚ) where
  toFun := fun w i => w (Fin.natAdd k i)
  map_add' := by intro x y; funext i; rfl
  map_smul' := by intro a x; funext i; rfl

@[simp] theorem leftSlice_apply {k : ℕ} (w : Fin (k + k) → ℚ) (i : Fin k) :
    leftSlice w i = w (Fin.castAdd k i) := rfl

@[simp] theorem rightSlice_apply {k : ℕ} (w : Fin (k + k) → ℚ) (i : Fin k) :
    rightSlice w i = w (Fin.natAdd k i) := rfl

/-- `S × S ⊆ Q^{2k}`：两个半片都落在 `S` 中的向量。 -/
def pairSpace {k : ℕ} (S : Submodule ℚ (Fin k → ℚ)) : Submodule ℚ (Fin (k + k) → ℚ) :=
  S.comap leftSlice ⊓ S.comap rightSlice

/-- 两个半片都落在 `S` 中等价于 `w ∈ S × S`。 -/
theorem mem_pairSpace {k : ℕ} {S : Submodule ℚ (Fin k → ℚ)} {w : Fin (k + k) → ℚ} :
    w ∈ pairSpace S ↔ leftSlice w ∈ S ∧ rightSlice w ∈ S := by
  simp [pairSpace, Submodule.mem_comap]

/-! ## 13.  `S × S` 的基矩阵 -/

/-- **`S × S` 的基矩阵.** 行 `(A_Sᵢ, 0)`、`(0, A_Sⱼ)`：`ℓ + ℓ` 行、`k + k` 列。 -/
def ssMat {ℓ k : ℕ} (AS : Matrix (Fin ℓ) (Fin k) ℚ) : Matrix (Fin (ℓ + ℓ)) (Fin (k + k)) ℚ :=
  Fin.append (fun a => Fin.append (AS a) (0 : Fin k → ℚ))
    (fun b => Fin.append (0 : Fin k → ℚ) (AS b))

@[simp] theorem ssMat_left_left {ℓ k : ℕ} (AS : Matrix (Fin ℓ) (Fin k) ℚ) (a : Fin ℓ)
    (i : Fin k) : ssMat AS (Fin.castAdd ℓ a) (Fin.castAdd k i) = AS a i := by
  rw [show ssMat AS (Fin.castAdd ℓ a) = Fin.append (AS a) (0 : Fin k → ℚ) from
    Fin.append_left _ _ a]
  exact Fin.append_left (AS a) (0 : Fin k → ℚ) i

@[simp] theorem ssMat_left_right {ℓ k : ℕ} (AS : Matrix (Fin ℓ) (Fin k) ℚ) (a : Fin ℓ)
    (i : Fin k) : ssMat AS (Fin.castAdd ℓ a) (Fin.natAdd k i) = 0 := by
  rw [show ssMat AS (Fin.castAdd ℓ a) = Fin.append (AS a) (0 : Fin k → ℚ) from
    Fin.append_left _ _ a]
  exact Fin.append_right (AS a) (0 : Fin k → ℚ) i

@[simp] theorem ssMat_right_left {ℓ k : ℕ} (AS : Matrix (Fin ℓ) (Fin k) ℚ) (b : Fin ℓ)
    (i : Fin k) : ssMat AS (Fin.natAdd ℓ b) (Fin.castAdd k i) = 0 := by
  rw [show ssMat AS (Fin.natAdd ℓ b) = Fin.append (0 : Fin k → ℚ) (AS b) from
    Fin.append_right _ _ b]
  exact Fin.append_left (0 : Fin k → ℚ) (AS b) i

@[simp] theorem ssMat_right_right {ℓ k : ℕ} (AS : Matrix (Fin ℓ) (Fin k) ℚ) (b : Fin ℓ)
    (i : Fin k) : ssMat AS (Fin.natAdd ℓ b) (Fin.natAdd k i) = AS b i := by
  rw [show ssMat AS (Fin.natAdd ℓ b) = Fin.append (0 : Fin k → ℚ) (AS b) from
    Fin.append_right _ _ b]
  exact Fin.append_right (0 : Fin k → ℚ) (AS b) i

/-- `ssMat A_S` 的行的左半片。 -/
theorem leftSlice_ssMat_row {ℓ k : ℕ} (AS : Matrix (Fin ℓ) (Fin k) ℚ) (a : Fin ℓ) :
    leftSlice (ssMat AS (Fin.castAdd ℓ a)) = AS.row a := by
  funext i
  simp only [leftSlice_apply, ssMat_left_left]
  rfl

/-- `ssMat A_S` 的行的右半片。 -/
theorem rightSlice_ssMat_row {ℓ k : ℕ} (AS : Matrix (Fin ℓ) (Fin k) ℚ) (a : Fin ℓ) :
    rightSlice (ssMat AS (Fin.castAdd ℓ a)) = 0 := by
  funext i
  simp only [rightSlice_apply, ssMat_left_right, Pi.zero_apply]

/-- **行空间刻画.** `S × S` 的基矩阵的行空间正是 `pairSpace S`。 -/
theorem rowSpace_ssMat {ℓ k : ℕ} (AS : Matrix (Fin ℓ) (Fin k) ℚ) :
    rowSpace (ssMat AS) = pairSpace (rowSpace AS) := by
  classical
  refine le_antisymm ?_ ?_
  · -- each row lies in `S × S`
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    refine Fin.addCases (motive := fun i => ssMat AS i ∈ pairSpace (rowSpace AS)) ?_ ?_ i
    · intro a
      rw [mem_pairSpace]
      exact ⟨leftSlice_ssMat_row AS a ▸ Submodule.subset_span ⟨a, rfl⟩,
        rightSlice_ssMat_row AS a ▸ Submodule.zero_mem _⟩
    · intro b
      refine mem_pairSpace.mpr ⟨?_, ?_⟩
      · rw [show leftSlice (ssMat AS (Fin.natAdd ℓ b)) = 0 from by
          funext i; simp only [leftSlice_apply, ssMat_right_left, Pi.zero_apply]]
        exact Submodule.zero_mem _
      · rw [show rightSlice (ssMat AS (Fin.natAdd ℓ b)) = AS.row b from by
          funext i; simp only [rightSlice_apply, ssMat_right_right]; rfl]
        exact Submodule.subset_span ⟨b, rfl⟩
  · -- every pair of `S`-vectors is a combination of the rows
    intro w hw
    rw [mem_pairSpace] at hw
    obtain ⟨hwL, hwR⟩ := hw
    obtain ⟨u, hu⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hwL
    obtain ⟨v, hv⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hwR
    have hw' : w = ∑ a : Fin ℓ, u a • (ssMat AS).row (Fin.castAdd ℓ a)
        + ∑ b : Fin ℓ, v b • (ssMat AS).row (Fin.natAdd ℓ b) := by
      funext i
      refine Fin.addCases (motive := fun i => w i = _) ?_ ?_ i
      · intro a
        have h1 : w (Fin.castAdd k a) = ∑ c : Fin ℓ, u c * AS c a := by
          have h := congrFun hu a
          simpa [Matrix.row, Finset.sum_apply, smul_eq_mul] using h.symm
        rw [h1]
        simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.row,
          ssMat_left_left, ssMat_right_left, mul_zero, Finset.sum_const_zero, add_zero]
      · intro b
        have h1 : w (Fin.natAdd k b) = ∑ c : Fin ℓ, v c * AS c b := by
          have h := congrFun hv b
          simpa [Matrix.row, Finset.sum_apply, smul_eq_mul] using h.symm
        rw [h1]
        simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.row,
          ssMat_left_right, ssMat_right_right, mul_zero, Finset.sum_const_zero, zero_add]
    rw [hw']
    refine Submodule.add_mem _ ?_ ?_
    · exact Submodule.sum_mem _ (fun a _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨Fin.castAdd ℓ a, rfl⟩))
    · exact Submodule.sum_mem _ (fun b _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨Fin.natAdd ℓ b, rfl⟩))

/-! ## 14.  `S × S` 的位长界 -/

/-- `bitLenMat` 至少为 `1`。 -/
theorem one_le_bitLenMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) : 1 ≤ bitLenMat A := by
  have h1 : 0 < A.den.size := Nat.size_pos.mpr (mat_den_pos A)
  have h2 := mat_den_size_le_bitLenMat A
  omega

/-- `ssMat` 的元素位长。 -/
theorem bitLenRat_ssMat_apply_le {ℓ k : ℕ} (AS : Matrix (Fin ℓ) (Fin k) ℚ) {τ : ℕ}
    (hAS : bitLenMat AS ≤ τ) (i : Fin (ℓ + ℓ)) (j : Fin (k + k)) :
    bitLenRat (ssMat AS i j) ≤ τ := by
  have hτ : 1 ≤ τ := (one_le_bitLenMat AS).trans hAS
  refine Fin.addCases (motive := fun i => bitLenRat (ssMat AS i j) ≤ τ) ?_ ?_ i
  · intro a
    refine Fin.addCases (motive := fun j => bitLenRat (ssMat AS (Fin.castAdd ℓ a) j) ≤ τ)
      ?_ ?_ j
    · intro i
      rw [ssMat_left_left]
      exact (bitLenRat_le_bitLenMat AS a i).trans hAS
    · intro i
      rw [ssMat_left_right, bitLenRat_zero]
      exact hτ
  · intro b
    refine Fin.addCases (motive := fun j => bitLenRat (ssMat AS (Fin.natAdd ℓ b) j) ≤ τ)
      ?_ ?_ j
    · intro i
      rw [ssMat_right_left, bitLenRat_zero]
      exact hτ
    · intro i
      rw [ssMat_right_right]
      exact (bitLenRat_le_bitLenMat AS b i).trans hAS

/-- `ssMat` 的公共分母不超过 `A_S` 的公共分母。 -/
theorem mat_den_ssMat_le {ℓ k : ℕ} (AS : Matrix (Fin ℓ) (Fin k) ℚ) :
    (ssMat AS).den ≤ AS.den := by
  classical
  have hdvd : (ssMat AS).den ∣ AS.den := by
    rw [Matrix.den_dvd_iff]
    intro i j
    refine Fin.addCases (motive := fun i => (ssMat AS i j).den ∣ AS.den) ?_ ?_ i
    · intro a
      refine Fin.addCases (motive := fun j => (ssMat AS (Fin.castAdd ℓ a) j).den ∣ AS.den)
        ?_ ?_ j
      · intro i
        rw [ssMat_left_left]
        exact mat_den_dvd AS a i
      · intro i
        rw [ssMat_left_right]
        exact one_dvd _
    · intro b
      refine Fin.addCases (motive := fun j => (ssMat AS (Fin.natAdd ℓ b) j).den ∣ AS.den)
        ?_ ?_ j
      · intro i
        rw [ssMat_right_left]
        exact one_dvd _
      · intro i
        rw [ssMat_right_right]
        exact mat_den_dvd AS b i
  exact Nat.le_of_dvd (mat_den_pos AS) hdvd

/-- **`S × S` 的基矩阵的位长界.** `bitLenMat (ssMat A_S) ≤ 2 τ`。 -/
theorem bitLenMat_ssMat_le {ℓ k : ℕ} (AS : Matrix (Fin ℓ) (Fin k) ℚ) {τ : ℕ}
    (hAS : bitLenMat AS ≤ τ) : bitLenMat (ssMat AS) ≤ catBitLen τ τ := by
  have h := bitLenMat_le_of_den_le (ssMat AS) (D := AS.den) (B := τ)
    (mat_den_ssMat_le AS) (fun i j => bitLenRat_ssMat_apply_le AS hAS i j)
  have hden : AS.den.size ≤ τ := (mat_den_size_le_bitLenMat AS).trans hAS
  unfold catBitLen
  omega

end Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.RationalBasis
