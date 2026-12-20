import Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.R02_04_02_RationalBasis.ChartAssembly

/-!
# 交空间 `𝒱 = T ∩ U` 的有界有理基

结论 19 的 `𝒱` 构造：给定 `T = row A_T`、`U = row A_U`（`A_T`、`A_U` 的元素位长
有界），用结论 18 求 `K = ker [A_Tᵀ  -A_Uᵀ]` 的核基，再把 `K` 的前 `d_T` 行与
`A_T` 相乘得到 `𝒱` 的有理生成组，最后用 `exists_row_basis_bounded` 取有理基。

本文件给出 `𝒱` 的基与显式位长界。

无 `sorry`、无 `admit`、无新公理。
-/

open Matrix

namespace Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.RationalBasis

/-! ## 7.  堆叠转置 `[A_Tᵀ  -A_Uᵀ]` -/

/-- 堆叠转置 `[A_Tᵀ, -A_Uᵀ]`：`N × (d_T + d_U)` 矩阵，第 `i` 行是
`(A_T a i)_a` 接上 `(-A_U b i)_b`。 -/
def stackedTranspose {N dT dU : ℕ} (AT : Matrix (Fin dT) (Fin N) ℚ)
    (AU : Matrix (Fin dU) (Fin N) ℚ) : Matrix (Fin N) (Fin (dT + dU)) ℚ :=
  fun i => Fin.append (fun a => AT a i) (fun b => -AU b i)

@[simp] theorem stackedTranspose_apply_left {N dT dU : ℕ} (AT : Matrix (Fin dT) (Fin N) ℚ)
    (AU : Matrix (Fin dU) (Fin N) ℚ) (i : Fin N) (a : Fin dT) :
    stackedTranspose AT AU i (Fin.castAdd dU a) = AT a i :=
  Fin.append_left _ _ a

@[simp] theorem stackedTranspose_apply_right {N dT dU : ℕ} (AT : Matrix (Fin dT) (Fin N) ℚ)
    (AU : Matrix (Fin dU) (Fin N) ℚ) (i : Fin N) (b : Fin dU) :
    stackedTranspose AT AU i (Fin.natAdd dT b) = -AU b i :=
  Fin.append_right _ _ b

/-- 取负不改变有理数的位长。 -/
theorem bitLenRat_neg (q : ℚ) : bitLenRat (-q) = bitLenRat q := by
  unfold bitLenRat
  rw [Rat.neg_num, Rat.neg_den, bitLenInt_neg]

/-- 堆叠转置的元素位长。 -/
theorem bitLenRat_stackedTranspose_apply_le {N dT dU : ℕ} (AT : Matrix (Fin dT) (Fin N) ℚ)
    (AU : Matrix (Fin dU) (Fin N) ℚ) {τ : ℕ} (hAT : bitLenMat AT ≤ τ) (hAU : bitLenMat AU ≤ τ)
    (i : Fin N) (j : Fin (dT + dU)) : bitLenRat (stackedTranspose AT AU i j) ≤ τ := by
  refine Fin.addCases (motive := fun j => bitLenRat (stackedTranspose AT AU i j) ≤ τ) ?_ ?_ j
  · intro a
    rw [stackedTranspose_apply_left]
    exact (bitLenRat_le_bitLenMat AT a i).trans hAT
  · intro b
    rw [stackedTranspose_apply_right, bitLenRat_neg]
    exact (bitLenRat_le_bitLenMat AU b i).trans hAU

/-- 堆叠转置的公共分母整除 `A_T.den * A_U.den`。 -/
theorem mat_den_stackedTranspose_le {N dT dU : ℕ} (AT : Matrix (Fin dT) (Fin N) ℚ)
    (AU : Matrix (Fin dU) (Fin N) ℚ) :
    (stackedTranspose AT AU).den ≤ AT.den * AU.den := by
  classical
  have hdvd : (stackedTranspose AT AU).den ∣ AT.den * AU.den := by
    rw [Matrix.den_dvd_iff]
    intro i j
    refine Fin.addCases (motive := fun j => (stackedTranspose AT AU i j).den ∣ AT.den * AU.den)
      ?_ ?_ j
    · intro a
      rw [stackedTranspose_apply_left]
      exact (mat_den_dvd AT a i).trans (Nat.dvd_mul_right _ _)
    · intro b
      rw [stackedTranspose_apply_right, Rat.neg_den]
      exact (mat_den_dvd AU b i).trans (Nat.dvd_mul_left _ _)
  exact Nat.le_of_dvd (Nat.mul_pos (mat_den_pos AT) (mat_den_pos AU)) hdvd

/-- **堆叠转置的位长界.** `bitLenMat [A_Tᵀ  -A_Uᵀ] ≤ 2 (τ + τ)`。 -/
theorem bitLenMat_stackedTranspose_le {N dT dU : ℕ} (AT : Matrix (Fin dT) (Fin N) ℚ)
    (AU : Matrix (Fin dU) (Fin N) ℚ) {τ : ℕ} (hAT : bitLenMat AT ≤ τ) (hAU : bitLenMat AU ≤ τ) :
    bitLenMat (stackedTranspose AT AU) ≤ catBitLen τ τ := by
  have hden : (AT.den * AU.den).size ≤ τ + τ :=
    (nat_size_mul_le _ _).trans
      (Nat.add_le_add ((mat_den_size_le_bitLenMat AT).trans hAT)
        ((mat_den_size_le_bitLenMat AU).trans hAU))
  refine (bitLenMat_le_of_den_le (stackedTranspose AT AU) (D := AT.den * AU.den) (B := τ)
    (mat_den_stackedTranspose_le AT AU)
    (fun i j => bitLenRat_stackedTranspose_apply_le AT AU hAT hAU i j)).trans ?_
  unfold catBitLen
  omega

/-! ## 8.  `𝒱` 的生成矩阵 -/

/-- 由核基 `K` 与 `A_T` 得到的 `𝒱` 的生成矩阵：第 `t` 行是 `K` 的第 `t` 列
前 `d_T` 个分量与 `A_T` 的行作线性组合。 -/
def infGen {N dT dU dk : ℕ} (K : Matrix (Fin (dT + dU)) (Fin dk) ℚ)
    (AT : Matrix (Fin dT) (Fin N) ℚ) : Matrix (Fin dk) (Fin N) ℚ :=
  (K.submatrix (fun a : Fin dT => Fin.castAdd dU a) id)ᵀ * AT

/-- `𝒱` 生成矩阵的元素公式。 -/
theorem infGen_apply {N dT dU dk : ℕ} (K : Matrix (Fin (dT + dU)) (Fin dk) ℚ)
    (AT : Matrix (Fin dT) (Fin N) ℚ) (t : Fin dk) (i : Fin N) :
    infGen K AT t i = ∑ a : Fin dT, K (Fin.castAdd dU a) t * AT a i := by
  simp [infGen, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply]

/-- 生成矩阵的行是 `A_T` 的行的组合，故落在 `row A_T` 中。 -/
theorem infGen_row_mem_rowSpace {N dT dU dk : ℕ} (K : Matrix (Fin (dT + dU)) (Fin dk) ℚ)
    (AT : Matrix (Fin dT) (Fin N) ℚ) (t : Fin dk) :
    (infGen K AT).row t ∈ rowSpace AT := by
  have hrow : (infGen K AT).row t = ∑ a : Fin dT, (K (Fin.castAdd dU a) t) • AT.row a := by
    funext i
    simp [infGen_apply, Matrix.row, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hrow]
  exact Submodule.sum_mem _ (fun a _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨a, rfl⟩))

/-- 生成矩阵的行也落在 `row A_U` 中：核关系 `[A_Tᵀ  -A_Uᵀ] K = 0` 说明前段与后段
的组合相同。 -/
theorem infGen_row_mem_rowSpace_right {N dT dU dk : ℕ} (K : Matrix (Fin (dT + dU)) (Fin dk) ℚ)
    (AT : Matrix (Fin dT) (Fin N) ℚ) (AU : Matrix (Fin dU) (Fin N) ℚ)
    (hWK : stackedTranspose AT AU * K = 0) (t : Fin dk) :
    (infGen K AT).row t ∈ rowSpace AU := by
  have hrow : (infGen K AT).row t = ∑ b : Fin dU, (K (Fin.natAdd dT b) t) • AU.row b := by
    funext i
    have hkey : ∑ a : Fin dT, AT a i * K (Fin.castAdd dU a) t
        = ∑ b : Fin dU, AU b i * K (Fin.natAdd dT b) t := by
      have h0 := congrFun (congrFun hWK i) t
      rw [Matrix.mul_apply] at h0
      rw [Fin.sum_univ_add (f := fun j => stackedTranspose AT AU i j * K j t)] at h0
      simp only [stackedTranspose_apply_left, stackedTranspose_apply_right, neg_mul,
        Finset.sum_neg_distrib, Matrix.zero_apply] at h0
      linarith
    simp only [Matrix.row, Finset.sum_apply]
    rw [show (infGen K AT) t i = ∑ a : Fin dT, K (Fin.castAdd dU a) t * AT a i from
      infGen_apply K AT t i]
    calc ∑ a : Fin dT, K (Fin.castAdd dU a) t * AT a i
        = ∑ a : Fin dT, AT a i * K (Fin.castAdd dU a) t :=
          Finset.sum_congr rfl (fun a _ => mul_comm _ _)
      _ = ∑ b : Fin dU, AU b i * K (Fin.natAdd dT b) t := hkey
      _ = ∑ b : Fin dU, K (Fin.natAdd dT b) t * AU b i :=
          Finset.sum_congr rfl (fun b _ => mul_comm _ _)
  rw [hrow]
  exact Submodule.sum_mem _ (fun b _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨b, rfl⟩))

/-! ## 9.  交空间的基与位长界 -/

/-- `infGen` 的位长参数：核基 `K` 的位长 → 截断转置 `K_topᵀ` 的位长 → 乘积
`K_topᵀ A_T` 的位长。 -/
noncomputable def infGenBound {N dT dU : ℕ} (AT : Matrix (Fin dT) (Fin N) ℚ)
    (AU : Matrix (Fin dU) (Fin N) ℚ) (τ : ℕ) : ℕ :=
  let WS := stackedTranspose AT AU
  let dk := (dT + dU) - WS.rank
  let τK := tauM WS (catBitLen τ τ)
  let τKtop := dk * dT * τK + τK
  prodBitLen dT τKtop τ

/-- **交空间的有界有理基.** 设 `T = row A_T`、`U = row A_U`，`A_T`、`A_U` 的元素
位长 ≤ `τ`。则存在 `[A_Tᵀ  -A_Uᵀ]` 的核基 `K` 与 `𝒱 = T ∩ U` 的有理基 `A_V`
（行数等于秩、行空间等于 `𝒱`），且 `A_V` 的元素位长 ≤
`tauM (infGen K A_T) (infGenBound A_T A_U τ)`。 -/
theorem exists_inf_basis_bounded {N dT dU : ℕ} (AT : Matrix (Fin dT) (Fin N) ℚ)
    (AU : Matrix (Fin dU) (Fin N) ℚ) {τ : ℕ}
    (hAT : bitLenMat AT ≤ τ) (hAU : bitLenMat AU ≤ τ) :
    ∃ (K : Matrix (Fin (dT + dU)) (Fin ((dT + dU) - (stackedTranspose AT AU).rank)) ℚ)
      (dV : ℕ) (AV : Matrix (Fin dV) (Fin N) ℚ),
      stackedTranspose AT AU * K = 0 ∧
        rowSpace AV = (rowSpace AT ⊓ rowSpace AU) ∧
        AV.rank = dV ∧
        (∀ i j, bitLenRat (AV i j) ≤ tauM (infGen K AT) (infGenBound AT AU τ)) := by
  classical
  have hWS : bitLenMat (stackedTranspose AT AU) ≤ catBitLen τ τ :=
    bitLenMat_stackedTranspose_le AT AU hAT hAU
  obtain ⟨K, hWK, hKrank, hKbound, _hKden⟩ := exists_kernel_basis_bounded (stackedTranspose AT AU) hWS
  have hker := ker_eq_range_of_kernel_basis (stackedTranspose AT AU) K hWK hKrank
  -- ### the two inclusions `row (infGen K AT) ⊆ T` and `⊆ U`
  have hsubT : rowSpace (infGen K AT) ≤ rowSpace AT := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨t, rfl⟩
    exact infGen_row_mem_rowSpace K AT t
  have hsubU : rowSpace (infGen K AT) ≤ rowSpace AU := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨t, rfl⟩
    exact infGen_row_mem_rowSpace_right K AT AU hWK t
  -- ### the reverse inclusion
  have hsup : rowSpace AT ⊓ rowSpace AU ≤ rowSpace (infGen K AT) := by
    intro w hw
    obtain ⟨hwT, hwU⟩ := Submodule.mem_inf.mp hw
    obtain ⟨u, hu⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hwT
    obtain ⟨v, hv⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hwU
    -- coordinate forms of the two representations
    have hwi : ∀ i : Fin N, (∑ a : Fin dT, u a * AT a i) = w i := by
      intro i
      simpa [Matrix.row, Finset.sum_apply, smul_eq_mul] using congrFun hu i
    have hwv : ∀ i : Fin N, (∑ b : Fin dU, v b * AU b i) = w i := by
      intro i
      simpa [Matrix.row, Finset.sum_apply, smul_eq_mul] using congrFun hv i
    -- the combined coefficient vector
    let c : Fin (dT + dU) → ℚ := Fin.addCases (motive := fun _ => ℚ) u v
    have hc_left : ∀ a : Fin dT, c (Fin.castAdd dU a) = u a := fun a => Fin.addCases_left a
    have hc_right : ∀ b : Fin dU, c (Fin.natAdd dT b) = v b := fun b => Fin.addCases_right b
    have hc : c ∈ LinearMap.ker (stackedTranspose AT AU).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      funext i
      simp only [Pi.zero_apply]
      rw [Matrix.mulVec_apply_eq_sum]
      rw [Fin.sum_univ_add (f := fun j => stackedTranspose AT AU i j * c j)]
      simp only [stackedTranspose_apply_left, stackedTranspose_apply_right, neg_mul,
        Finset.sum_neg_distrib, hc_left, hc_right]
      have h1 : ∑ a : Fin dT, AT a i * u a = ∑ a : Fin dT, u a * AT a i :=
        Finset.sum_congr rfl (fun a _ => mul_comm _ _)
      have h2 : ∑ b : Fin dU, AU b i * v b = ∑ b : Fin dU, v b * AU b i :=
        Finset.sum_congr rfl (fun b _ => mul_comm _ _)
      rw [hwi i, hwv i] at *
      linarith
    -- hence it is a combination of the columns of `K`
    have hc' : c ∈ LinearMap.range K.mulVecLin := by
      rw [← hker]
      exact hc
    obtain ⟨y, hy⟩ := LinearMap.mem_range.mp hc'
    have hcy : ∀ j : Fin (dT + dU), c j = ∑ t : Fin (dT + dU - (stackedTranspose AT AU).rank), K j t * y t := by
      intro j
      have h := congrFun hy j
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_apply_eq_sum] at h
      exact h.symm
    -- assemble `w` as a combination of the rows of `infGen K AT`
    have hw' : w = ∑ t : Fin (dT + dU - (stackedTranspose AT AU).rank), y t • (infGen K AT).row t := by
      funext i
      calc w i = ∑ a : Fin dT, u a * AT a i := (hwi i).symm
        _ = ∑ a : Fin dT, (∑ t : Fin (dT + dU - (stackedTranspose AT AU).rank), K (Fin.castAdd dU a) t * y t) * AT a i := by
              refine Finset.sum_congr rfl (fun a _ => ?_)
              rw [← hcy (Fin.castAdd dU a), hc_left a]
        _ = ∑ a : Fin dT, ∑ t : Fin (dT + dU - (stackedTranspose AT AU).rank), (K (Fin.castAdd dU a) t * y t) * AT a i := by
              refine Finset.sum_congr rfl (fun a _ => ?_)
              rw [Finset.sum_mul]
        _ = ∑ t : Fin (dT + dU - (stackedTranspose AT AU).rank), ∑ a : Fin dT, (K (Fin.castAdd dU a) t * y t) * AT a i :=
              Finset.sum_comm
        _ = ∑ t : Fin (dT + dU - (stackedTranspose AT AU).rank), y t * (∑ a : Fin dT, K (Fin.castAdd dU a) t * AT a i) := by
              refine Finset.sum_congr rfl (fun t _ => ?_)
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun a _ => ?_)
              ring
        _ = ∑ t : Fin (dT + dU - (stackedTranspose AT AU).rank), y t * (infGen K AT).row t i := by
              refine Finset.sum_congr rfl (fun t _ => ?_)
              simp [Matrix.row, infGen_apply]
        _ = (∑ t : Fin (dT + dU - (stackedTranspose AT AU).rank),
              y t • (infGen K AT).row t) i := by
              simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hw']
    exact Submodule.sum_mem _ (fun t _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨t, rfl⟩))
  have hEq : rowSpace (infGen K AT) = rowSpace AT ⊓ rowSpace AU :=
    le_antisymm (le_inf hsubT hsubU) hsup
  -- ### the bit-length bound
  have hB : 1 ≤ tauM (stackedTranspose AT AU) (catBitLen τ τ) := one_le_tauM _ _
  have hKtop : bitLenMat ((K.submatrix (fun a : Fin dT => Fin.castAdd dU a) id)ᵀ)
      ≤ ((dT + dU) - (stackedTranspose AT AU).rank) * dT
          * tauM (stackedTranspose AT AU) (catBitLen τ τ)
        + tauM (stackedTranspose AT AU) (catBitLen τ τ) := by
    refine bitLenMat_le_of_entry_le _ ?_ hB
    intro i j
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
    exact hKbound (Fin.castAdd dU j) i
  have hMV : bitLenMat (infGen K AT)
      ≤ prodBitLen dT (((dT + dU) - (stackedTranspose AT AU).rank) * dT
            * tauM (stackedTranspose AT AU) (catBitLen τ τ)
          + tauM (stackedTranspose AT AU) (catBitLen τ τ)) τ := by
    have h := bitLenMat_mul_le ((K.submatrix (fun a : Fin dT => Fin.castAdd dU a) id)ᵀ) AT
      hKtop hAT
    simpa [infGen, prodBitLen] using h
  obtain ⟨AV, hAVrank, hAVspan, hAVbound⟩ := exists_row_basis_bounded (infGen K AT) hMV
  refine ⟨K, _, AV, hWK, ?_, hAVrank, ?_⟩
  · rw [hAVspan, hEq]
  · intro i j
    exact hAVbound i j

end Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.RationalBasis
