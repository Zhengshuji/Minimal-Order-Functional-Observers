import Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.R02_04_02_RationalBasis.ChartPair

/-!
# 基的补全 `E_Q`（结论 19 的最后一块）

设 `A_V` 是 `𝒱` 的有理基（`dV` 行、行独立），`E₀` 是 `W₀ ≤ 𝒱` 的有理基（`dW` 行）。
本文件构造 `E_Q` 使 `[E₀; E_Q]` 是 `𝒱` 的基，且 `E_Q` 的元素是 `A_V` 的**行**
（故位长不增）。

构造：由 `E₀ = C · A_V`（系数矩阵 `C`，`rank C = dW`）取 `C` 的一个非零 `dW × dW`
子式（列指标 `κ`），把 `A_V` 其余行的指标作补集并重排，令 `P` 为对应的 0-1 选择
矩阵、`E_Q = P · A_V`。则 `[E₀; E_Q] = [C; P] · A_V`，而 `[C; P]` 行独立：在 `κ`
列上 `P` 的行为零（故 `C` 部分为零），在补集列上 `P` 是单位阵（故其余系数为零）。
于是 `[E₀; E_Q]` 与 `A_V` 有相同的行空间，秩都是 `dV`。

无 `sorry`、无 `admit`、无新公理。
-/

open Matrix

namespace Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.RationalBasis

open Q1.Section02_FeasibilityCertificates.Subsection03_Certificates.ZeroFreeRows

/-! ## 15.  选择矩阵与 `[C; P]` -/

/-- 补集选择矩阵：行 `t` 是 `e.symm t` 处的单位行。 -/
def selMat {dW dV : ℕ} (κ : Fin dW → Fin dV)
    (e : {j : Fin dV // j ∉ Set.range κ} ≃ Fin (dV - dW)) :
    Matrix (Fin (dV - dW)) (Fin dV) ℚ :=
  fun t j => if j = ((e.symm t : {j : Fin dV // j ∉ Set.range κ}) : Fin dV) then 1 else 0

/-- `[C; P]`：系数矩阵与选择矩阵的竖直拼接。 -/
def complMat {dW dV : ℕ} (C : Matrix (Fin dW) (Fin dV) ℚ)
    (P : Matrix (Fin (dV - dW)) (Fin dV) ℚ) :
    Matrix (Fin (dW + (dV - dW))) (Fin dV) ℚ :=
  vcat C P

/-! ## 16.  满行秩的右乘保秩 -/

/-- **满行秩的右乘保秩.** 若 `A : Matrix (Fin dV) (Fin N) ℚ` 的行独立
（`A.rank = dV`），则对任意 `M : Matrix (Fin k) (Fin dV)`，`rank (M * A) = rank M`。 -/
theorem rank_mul_of_full_row_rank {k dV N : ℕ} (M : Matrix (Fin k) (Fin dV) ℚ)
    (A : Matrix (Fin dV) (Fin N) ℚ) (hA : A.rank = dV) :
    (M * A).rank = M.rank := by
  have htop : LinearMap.range A.mulVecLin = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    have h1 : Module.finrank ℚ ↥(LinearMap.range A.mulVecLin) = A.rank := rfl
    have h2 : Module.finrank ℚ (Fin dV → ℚ) = dV := by simp
    rw [h1, hA, h2]
  have h1 : (M * A).rank = Module.finrank ℚ ↥(LinearMap.range (M * A).mulVecLin) := rfl
  have h2 : M.rank = Module.finrank ℚ ↥(LinearMap.range M.mulVecLin) := rfl
  rw [h1, h2, Matrix.mulVecLin_mul, LinearMap.range_comp, htop, Submodule.map_top]

/-! ## 17.  `E_Q` 补全 -/

/-- **基的补全.** 设 `A_V` 行独立（`rank = dV`），`E₀` 行独立（`rank = dW`）且
`row E₀ ≤ row A_V`。则存在 `E_Q`，其行是 `A_V` 的行，使 `[E₀; E_Q]` 是 `row A_V`
的基（行空间相同、秩为 `dV`），且元素位长不超过 `A_V` 的元素位长界。 -/
theorem exists_completion_bounded {N dV dW : ℕ} (AV : Matrix (Fin dV) (Fin N) ℚ)
    (E0 : Matrix (Fin dW) (Fin N) ℚ) {τ : ℕ}
    (hAV : ∀ i j, bitLenRat (AV i j) ≤ τ) (hsub : rowSpace E0 ≤ rowSpace AV)
    (hAVrank : AV.rank = dV) (hE0rank : E0.rank = dW) :
    ∃ EQ : Matrix (Fin (dV - dW)) (Fin N) ℚ,
      rowSpace (vcat E0 EQ) = rowSpace AV ∧ (vcat E0 EQ).rank = dV ∧
        ∀ i j, bitLenRat (EQ i j) ≤ τ := by
  classical
  -- (1) `E₀ = C · A_V`
  have hex : ∀ a : Fin dW, ∃ c : Fin dV → ℚ, ∑ i, c i • AV.row i = E0.row a := by
    intro a
    exact (Submodule.mem_span_range_iff_exists_fun ℚ).mp
      (hsub (Submodule.subset_span ⟨a, rfl⟩))
  let C : Matrix (Fin dW) (Fin dV) ℚ := fun a i => Classical.choose (hex a) i
  have hCapply : ∀ (a : Fin dW) (i : Fin dV), C a i = Classical.choose (hex a) i :=
    fun a i => rfl
  have hC : C * AV = E0 := by
    ext a j
    have h := congrFun (Classical.choose_spec (hex a)) j
    simp only [Matrix.row, Finset.sum_apply] at h
    simp only [Matrix.mul_apply, hCapply]
    exact h
  -- (2) `rank C = dW`
  have hCrank : C.rank = dW := by
    have h1 : E0.rank ≤ C.rank := by
      rw [← hC]
      exact Matrix.rank_mul_le_left C AV
    have h2 : C.rank ≤ dW := Matrix.rank_le_height C
    omega
  -- (3) a nonzero `dW × dW` minor at the columns `κ`
  obtain ⟨κ, hκ, hdetκ⟩ := exists_invertible_cols C hCrank
  -- (4) the complement of `range κ`
  have hrange : Fintype.card {j : Fin dV // j ∈ Set.range κ} = dW := by
    have h : Fintype.card (Fin dW) = Fintype.card {j : Fin dV // j ∈ Set.range κ} :=
      Fintype.card_congr (Equiv.ofBijective
        (fun k : Fin dW => (⟨κ k, ⟨k, rfl⟩⟩ : {j : Fin dV // j ∈ Set.range κ}))
        ⟨by intro a b hab; exact hκ (Subtype.ext_iff.mp hab), by
          rintro ⟨i, hi⟩
          obtain ⟨k, hk⟩ := hi
          exact ⟨k, Subtype.ext hk⟩⟩)
    simpa using h.symm
  have hcard : Fintype.card {j : Fin dV // j ∉ Set.range κ} = dV - dW := by
    have h := Fintype.card_subtype_compl (fun j : Fin dV => j ∈ Set.range κ)
    simp only [Fintype.card_fin] at h
    rw [h, hrange]
  let e : {j : Fin dV // j ∉ Set.range κ} ≃ Fin (dV - dW) := Fintype.equivFinOfCardEq hcard
  let P : Matrix (Fin (dV - dW)) (Fin dV) ℚ := selMat κ e
  have hPapply : ∀ (t : Fin (dV - dW)) (j : Fin dV),
      P t j = if j = ((e.symm t : {j : Fin dV // j ∉ Set.range κ}) : Fin dV) then 1 else 0 :=
    fun t j => rfl
  let EQ : Matrix (Fin (dV - dW)) (Fin N) ℚ := P * AV
  have hEQapply : ∀ (t : Fin (dV - dW)) (j : Fin N), EQ t j = (P * AV) t j := fun t j => rfl
  -- (5) `P` on the `κ`-columns and on the complement columns
  have hP_range : ∀ (t : Fin (dV - dW)) (b : Fin dW), P t (κ b) = 0 := by
    intro t b
    rw [hPapply]
    have hne : ¬ (κ b = ((e.symm t : {j : Fin dV // j ∉ Set.range κ}) : Fin dV)) := by
      intro h
      exact (e.symm t).2 ⟨b, h⟩
    rw [ite_eq_right hne]
  have hP_compl : ∀ (t t' : Fin (dV - dW)),
      P t (((e.symm t' : {j : Fin dV // j ∉ Set.range κ}) : Fin dV)) = if t' = t then 1 else 0 := by
    intro t t'
    rw [hPapply]
    have hiff : (((e.symm t' : {j : Fin dV // j ∉ Set.range κ}) : Fin dV) =
        ((e.symm t : {j : Fin dV // j ∉ Set.range κ}) : Fin dV)) ↔ t' = t := by
      constructor
      · intro h
        exact e.symm.injective (Subtype.ext h)
      · intro h
        rw [h]
    by_cases h : t' = t
    · rw [ite_eq_left h, ite_eq_left (hiff.mpr h)]
    · rw [ite_eq_right h, ite_eq_right (fun hh => h (hiff.mp hh))]
  -- (6) the rows of `[C; P]` are linearly independent
  have hli : LinearIndependent ℚ (complMat C P).row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    -- (6a) the `C` coefficients vanish
    have hfirst : ∀ a : Fin dW, g (Fin.castAdd (dV - dW) a) = 0 := by
      have hzero : (fun a : Fin dW => g (Fin.castAdd (dV - dW) a)) = 0 := by
        refine Matrix.eq_zero_of_mulVec_eq_zero (M := (C.submatrix id κ)ᵀ) ?_ ?_
        · rw [Matrix.det_transpose]
          exact hdetκ
        · funext b
          rw [Matrix.mulVec_apply_eq_sum]
          have hcol := congrFun hg (κ b)
          rw [Finset.sum_apply] at hcol
          simp only [Matrix.row, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcol
          rw [Fin.sum_univ_add (f := fun i => g i * (complMat C P) i (κ b))] at hcol
          simp only [complMat, vcat_apply_left, vcat_apply_right] at hcol
          have hz : ∑ t : Fin (dV - dW), g (Fin.natAdd dW t) * P t (κ b) = 0 :=
            Finset.sum_eq_zero (fun t _ => by rw [hP_range t b, mul_zero])
          rw [hz, add_zero] at hcol
          calc ∑ a : Fin dW, ((C.submatrix id κ)ᵀ) b a * g (Fin.castAdd (dV - dW) a)
              = ∑ a : Fin dW, C a (κ b) * g (Fin.castAdd (dV - dW) a) := by
                refine Finset.sum_congr rfl (fun a _ => ?_)
                simp
            _ = ∑ a : Fin dW, g (Fin.castAdd (dV - dW) a) * C a (κ b) :=
                Finset.sum_congr rfl (fun a _ => mul_comm _ _)
            _ = 0 := by simpa using hcol
      intro a
      simpa using congrFun hzero a
    -- (6b) the `P` coefficients vanish
    have hsecond : ∀ t : Fin (dV - dW), g (Fin.natAdd dW t) = 0 := by
      intro t
      have hcol := congrFun hg (((e.symm t : {j : Fin dV // j ∉ Set.range κ}) : Fin dV))
      rw [Finset.sum_apply] at hcol
      simp only [Matrix.row, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcol
      rw [Fin.sum_univ_add
        (f := fun i => g i * (complMat C P) i (((e.symm t : {j : Fin dV // j ∉ Set.range κ}) : Fin dV)))]
        at hcol
      simp only [complMat, vcat_apply_left, vcat_apply_right] at hcol
      have hz : ∑ a : Fin dW,
          g (Fin.castAdd (dV - dW) a) * C a (((e.symm t : {j : Fin dV // j ∉ Set.range κ}) : Fin dV))
          = 0 := Finset.sum_eq_zero (fun a _ => by rw [hfirst a, zero_mul])
      rw [hz, zero_add] at hcol
      have hsingle : ∑ t' : Fin (dV - dW),
          g (Fin.natAdd dW t') * P t' (((e.symm t : {j : Fin dV // j ∉ Set.range κ}) : Fin dV))
          = g (Fin.natAdd dW t) := by
        rw [Finset.sum_eq_single t]
        · rw [hP_compl t t]
          simp
        · intro t' _ ht'
          rw [hP_compl t' t, ite_eq_right (fun h : t = t' => ht' h.symm), mul_zero]
        · intro hnot
          exact absurd (Finset.mem_univ t) hnot
      rw [hsingle] at hcol
      exact hcol
    -- (6c) `g = 0`
    intro i
    exact Fin.addCases (motive := fun i => g i = 0) hfirst hsecond i
  -- (7) `dW ≤ dV` and the rank of `[C; P]`
  have hdWle : dW ≤ dV := by
    have h1 : Module.finrank ℚ ↥(rowSpace E0) ≤ Module.finrank ℚ ↥(rowSpace AV) :=
      Submodule.finrank_mono hsub
    have h2 : Module.finrank ℚ ↥(rowSpace E0) = dW := by
      unfold rowSpace
      rw [← Matrix.rank_eq_finrank_span_row E0, hE0rank]
    have h3 : Module.finrank ℚ ↥(rowSpace AV) = dV := by
      unfold rowSpace
      rw [← Matrix.rank_eq_finrank_span_row AV, hAVrank]
    omega
  have hMrank : (complMat C P).rank = dV := by
    rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card hli]
    simp only [Fintype.card_fin]
    omega
  -- (8) `[E₀; E_Q] = [C; P] · A_V`
  have hME : vcat E0 EQ = complMat C P * AV := by
    ext i j
    refine Fin.addCases (motive := fun i => vcat E0 EQ i j = (complMat C P * AV) i j) ?_ ?_ i
    · intro a
      rw [vcat_apply_left, Matrix.mul_apply]
      have hrow : (complMat C P) (Fin.castAdd (dV - dW) a) = C a := by
        funext i
        rw [complMat, vcat_apply_left]
      rw [hrow]
      exact (congrFun (congrFun hC a) j).symm
    · intro t
      rw [vcat_apply_right, Matrix.mul_apply, hEQapply]
      have hrow : (complMat C P) (Fin.natAdd dW t) = P t := by
        funext i
        rw [complMat, vcat_apply_right]
      rw [hrow]
      rfl
  -- (9) rank and row space of `[E₀; E_Q]`
  have hrank : (vcat E0 EQ).rank = dV := by
    rw [hME, rank_mul_of_full_row_rank (complMat C P) AV hAVrank, hMrank]
  have hsub' : rowSpace (vcat E0 EQ) ≤ rowSpace AV := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    refine Fin.addCases (motive := fun i => (vcat E0 EQ).row i ∈ rowSpace AV) ?_ ?_ i
    · intro a
      have hrow : (vcat E0 EQ).row (Fin.castAdd (dV - dW) a) = E0.row a := by
        funext j
        simp only [Matrix.row, vcat_apply_left]
      rw [hrow]
      exact hsub (Submodule.subset_span ⟨a, rfl⟩)
    · intro t
      have hrow : (vcat E0 EQ).row (Fin.natAdd dW t) = ∑ i : Fin dV, P t i • AV.row i := by
        funext j
        rw [Finset.sum_apply]
        simp only [Matrix.row, vcat_apply_right, hEQapply, Matrix.mul_apply, Pi.smul_apply,
          smul_eq_mul]
      rw [hrow]
      exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨i, rfl⟩))
  have hEq : rowSpace (vcat E0 EQ) = rowSpace AV := by
    refine Submodule.eq_of_le_of_finrank_eq hsub' ?_
    have h1 : Module.finrank ℚ ↥(rowSpace (vcat E0 EQ)) = dV := by
      unfold rowSpace
      rw [← Matrix.rank_eq_finrank_span_row (vcat E0 EQ), hrank]
    have h2 : Module.finrank ℚ ↥(rowSpace AV) = dV := by
      unfold rowSpace
      rw [← Matrix.rank_eq_finrank_span_row AV, hAVrank]
    rw [h1, h2]
  -- (10) the entry bound
  refine ⟨EQ, hEq, hrank, ?_⟩
  intro t j
  have hval : EQ t j = AV (((e.symm t : {j : Fin dV // j ∉ Set.range κ}) : Fin dV)) j := by
    rw [hEQapply, Matrix.mul_apply]
    rw [Finset.sum_eq_single (((e.symm t : {j : Fin dV // j ∉ Set.range κ}) : Fin dV))]
    · rw [hPapply]
      simp
    · intro i _ hi
      rw [hPapply, ite_eq_right hi, zero_mul]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  rw [hval]
  exact hAV _ j

end Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.RationalBasis
