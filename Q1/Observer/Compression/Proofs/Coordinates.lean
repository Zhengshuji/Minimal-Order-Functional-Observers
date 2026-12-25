import Architect
import Q1.Observer.Compression.Statements
import Q1.Observer.Compression.Proofs.FullColumnRank
import Q1.LinearAlgebra.PivotFactorization
import Q1.LinearAlgebra.RowSpace.Actions
import Q1.LinearAlgebra.Compression.Internal.Lifting
import Q1.LinearAlgebra.Compression.Proofs.Spectral

/-!
# 02.02.02 目标空间坐标化压缩：证明

先在目标行空间中取坐标，再用列主元分解合并两种压缩。
-/

namespace Q1.Observer.Compression

open Matrix
open Q1.LinearAlgebra.Compression
open Q1.LinearAlgebra.RowCore

variable {K : Type*} [Field K]

/-- 由压缩谱条件在零频率处得到秩相等。 -/
theorem rank_eq_of_compressedSpectral {q k : Type*} [Fintype q] [Fintype k]
    (H HA : Matrix q k K) (h : compressedSpectral H HA) : HA.rank = H.rank := by
  have h0 := h 0
  change (pencil H HA 0).rank = H.rank at h0
  have hneg : pencil H HA 0 = -HA := by simp [pencil]
  rw [hneg, Q1.LinearAlgebra.Compression.rank_neg_eq HA] at h0
  exact h0

/-- 列满秩的矩阵有左逆。 -/
theorem exists_left_inverse_of_rank_eq {m : Type*} [Fintype m] [DecidableEq m] {ω : ℕ}
    (X : Matrix m (Fin ω) K) (h : X.rank = ω) :
    ∃ XL : Matrix (Fin ω) m K, XL * X = 1 := by
  have hker : Module.finrank K ↥(LinearMap.ker X.mulVecLin) = 0 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (f := X.mulVecLin)
    have hran : Module.finrank K ↥(LinearMap.range X.mulVecLin) = ω := by
      rw [Matrix.finrank_range_mulVecLin]
      exact h
    have hdom : Module.finrank K (Fin ω → K) = ω := by simp
    rw [hran, hdom] at hrn
    omega
  have hbot : LinearMap.ker X.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hker
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective X.mulVecLin hbot
  refine ⟨(Matrix.toLin').symm g, ?_⟩
  have hto : Matrix.toLin' ((Matrix.toLin').symm g) = g := LinearEquiv.apply_symm_apply _ _
  have hXL : ((Matrix.toLin').symm g : Matrix (Fin ω) m K).mulVecLin = g := hto
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_apply', Matrix.toLin'_apply', Matrix.mulVecLin_mul,
    Matrix.mulVecLin_one, hXL]
  exact hg

/-- 行满秩的矩阵有右逆。 -/
theorem exists_right_inverse_of_rank_eq {m : Type*} [Fintype m] [DecidableEq m] {ω : ℕ}
    (B : Matrix (Fin ω) m K) (h : B.rank = ω) :
    ∃ C : Matrix m (Fin ω) K, B * C = 1 := by
  have hT : B.transpose.rank = ω := by
    simpa [Matrix.rank_transpose] using h
  obtain ⟨L, hL⟩ := exists_left_inverse_of_rank_eq B.transpose hT
  refine ⟨L.transpose, ?_⟩
  have h' := congrArg Matrix.transpose hL
  simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using h'

/-- 任意 `G` 的束恒等式；不要求 `G` 已写成 `F X`。 -/
theorem pencil_eq_mul_general {q k ω : Type*} [Fintype q] [Fintype k] [Fintype ω]
    (X : Matrix q ω K) (B : Matrix ω k K) (G : Matrix q ω K) (lam : K) :
    lam • (X * B) - G * B = (lam • X - G) * B := by
  simp [Matrix.sub_mul, Matrix.smul_mul]

/-- 02.02.02 §3.2：行空间落在目标空间 `S` 中。 -/
@[blueprint "target.rows_eq_subset"
  (title := /-- 02.02.02 §3.2 行空间落入目标空间 -/)
  (statement := /-- 若 $H=LN$、$H_A=LAN$ 满足压缩代数与谱条件，则 $\operatorname{row}H_A=\operatorname{row}H$，且它包含于目标行空间 $S=\operatorname{row}(AN)$。 -/)
  (proof := /-- 代数条件给出 $\operatorname{row}H_A\le\operatorname{row}H$，谱条件在零频率给出秩相等，所以行空间相等；再由 $\operatorname{row}(LAN)\le\operatorname{row}(AN)$ 得到包含。 -/)
  (hasProof := true) (latexEnv := "claim")]
theorem rows_eq_and_subset_targetSpace {q n k : Type*}
    [Fintype q] [Fintype n] [Fintype k] [DecidableEq n]
    (L : Matrix q n K) (A : Matrix n n K) (N : Matrix n k K)
    (hA : compressedAlgebraic (L * N) (L * A * N))
    (hS : compressedSpectral (L * N) (L * A * N)) :
    rowSpace (L * A * N) = rowSpace (L * N) ∧
      rowSpace (L * A * N) ≤ targetRowSpace N A := by
  have hle : rowSpace (L * A * N) ≤ rowSpace (L * N) :=
    (compressedAlgebraic_iff_rowSpace (L * N) (L * A * N)).mp hA
  have hrank : (L * A * N).rank = (L * N).rank :=
    rank_eq_of_compressedSpectral (L * N) (L * A * N) hS
  have hfin : Module.finrank K ↥(rowSpace (L * A * N))
      = Module.finrank K ↥(rowSpace (L * N)) := by
    rw [← rank_eq_finrank_rowSpace, ← rank_eq_finrank_rowSpace]
    exact hrank
  refine ⟨Submodule.eq_of_le_of_finrank_eq hle hfin, ?_⟩
  rw [Matrix.mul_assoc]
  exact Q1.LinearAlgebra.Compression.rowSpace_mul_le L (A * N)

example : rows_eq_and_subset_targetSpace_statement := @rows_eq_and_subset_targetSpace

/-- 02.02.02 §3.3：目标空间中的坐标化。 -/
@[blueprint "target.coordinates"
  (title := /-- 02.02.02 §3.3 空间坐标化 -/)
  (statement := /-- 若 $(5a)(5b)$ 成立，且 $B_S$ 的行空间等于 $S=\operatorname{row}(AN)$，则存在 $\hat H,\hat H_A$ 使 $H=\hat HB_S$、$H_A=\hat H_AB_S$。 -/)
  (proof := /-- 由 §3.2 有 $\operatorname{row}H,\operatorname{row}H_A\le\operatorname{row}B_S$；逐行取左乘因子得到两个坐标矩阵。 -/)
  (hasProof := true) (latexEnv := "proposition")]
theorem exists_target_coordinates {q n k ℓ : ℕ}
    (L : Matrix (Fin q) (Fin n) K) (A : Matrix (Fin n) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K)
    (B_S : Matrix (Fin ℓ) (Fin k) K)
    (hBS : rowSpace B_S = targetRowSpace N A)
    (hA : compressedAlgebraic (L * N) (L * A * N))
    (hS : compressedSpectral (L * N) (L * A * N)) :
    ∃ Hhat HAhat : Matrix (Fin q) (Fin ℓ) K,
      L * N = Hhat * B_S ∧ L * A * N = HAhat * B_S := by
  have hproj := rows_eq_and_subset_targetSpace L A N hA hS
  have hHle : rowSpace (L * N) ≤ rowSpace B_S := by
    rw [hBS, ← hproj.1]
    exact hproj.2
  have hHAle : rowSpace (L * A * N) ≤ rowSpace B_S := by
    rw [hBS]
    exact hproj.2
  obtain ⟨Hhat, hHhat⟩ :=
    exists_mul_eq_of_rowSpace_le B_S (L * N) hHle
  obtain ⟨HAhat, hHAhat⟩ :=
    exists_mul_eq_of_rowSpace_le B_S (L * A * N) hHAle
  exact ⟨Hhat, HAhat, hHhat.symm, hHAhat.symm⟩

example : exists_target_coordinates_statement := @exists_target_coordinates

/-- 02.02.02 §3.4：两种压缩的合并形式。 -/
@[blueprint "target.combine"
  (title := /-- 02.02.02 §3.4 两种压缩的合并形式 -/)
  (statement := /-- 若 $B_S$ 行满秩、$H=\hat HB_S$、$H_A=\hat H_AB_S$ 且 $(5a)(5b)$ 成立，则存在 $\omega$、列满秩 $\hat X,\hat G$ 与行满秩 $T$，使 $\hat H=\hat XT$、$\hat H_A=\hat GT$，从而 $H=\hat XTB_S$、$H_A=\hat GTB_S$。 -/)
  (proof := /-- 右乘 $B_S$ 在行空间上单射，故 $\operatorname{row}\hat H=\operatorname{row}\hat H_A$；取 $\hat H$ 的列主元分解 $\hat H=\hat XT$，再用行空间包含把 $\hat H_A$ 写成 $\hat GT$。 -/)
  (hasProof := true) (latexEnv := "corollary")]
theorem combined_two_compressions {q k ℓ : ℕ}
    (B_S : Matrix (Fin ℓ) (Fin k) K) (hBrank : B_S.rank = ℓ)
    (H HA : Matrix (Fin q) (Fin k) K)
    (Hhat HAhat : Matrix (Fin q) (Fin ℓ) K)
    (hH : H = Hhat * B_S) (hHA : HA = HAhat * B_S)
    (hA : compressedAlgebraic H HA) (hS : compressedSpectral H HA) :
    ∃ (ω : ℕ) (Xhat Ghat : Matrix (Fin q) (Fin ω) K)
      (T : Matrix (Fin ω) (Fin ℓ) K),
      H.rank = ω ∧ Hhat.rank = ω ∧
        Xhat.rank = ω ∧ Ghat.rank = ω ∧ T.rank = ω ∧
        Hhat = Xhat * T ∧ HAhat = Ghat * T ∧
        H = Xhat * T * B_S ∧ HA = Ghat * T * B_S := by
  classical
  obtain ⟨C_S, hBC⟩ := exists_right_inverse_of_rank_eq B_S hBrank
  have hHrank : H.rank = Hhat.rank := by
    rw [hH, rank_mul_eq_of_mul_eq_one Hhat B_S C_S hBC]
  have hrow_le : rowSpace HA ≤ rowSpace H :=
    (compressedAlgebraic_iff_rowSpace H HA).mp hA
  have hrank : HA.rank = H.rank :=
    rank_eq_of_compressedSpectral H HA hS
  have hfin : Module.finrank K ↥(rowSpace HA) = Module.finrank K ↥(rowSpace H) := by
    rw [← rank_eq_finrank_rowSpace, ← rank_eq_finrank_rowSpace, hrank]
  have hrow : rowSpace HA = rowSpace H :=
    Submodule.eq_of_le_of_finrank_eq hrow_le hfin
  have hinj : Function.Injective (Matrix.vecMulLinear B_S) := by
    intro u v huv
    have hvec : Matrix.vecMul u B_S = Matrix.vecMul v B_S := by
      simpa [Matrix.vecMulLinear_apply] using huv
    have h := congrArg (fun w => Matrix.vecMul w C_S) hvec
    simpa [Matrix.vecMul_vecMul, hBC] using h
  have hmap : (rowSpace Hhat).map (Matrix.vecMulLinear B_S) =
      (rowSpace HAhat).map (Matrix.vecMulLinear B_S) := by
    rw [← Q1.LinearAlgebra.RowSpace.rowSpace_mul_eq_map Hhat B_S,
      ← Q1.LinearAlgebra.RowSpace.rowSpace_mul_eq_map HAhat B_S,
      hH.symm, hHA.symm, hrow]
  have hrow_hat : rowSpace Hhat = rowSpace HAhat :=
    (Submodule.map_injective_of_injective hinj).eq_iff.mp hmap
  obtain ⟨j, hli, T, ⟨hXT, hTid⟩, -⟩ :=
    Q1.LinearAlgebra.PivotFactorization.exists_pivot_factorization (K := K) Hhat rfl
  let Xhat : Matrix (Fin q) (Fin Hhat.rank) K := Hhat.submatrix id j
  have hliX : LinearIndependent K Xhat.col := by
    have hcol : Xhat.col = Hhat.col ∘ j := by
      funext i
      rfl
    rw [hcol]
    exact hli
  have hXrank : Xhat.rank = Hhat.rank := by
    rw [← Matrix.finrank_span_range_col Xhat, finrank_span_eq_card hliX]
    simp
  have hTrank : T.rank = Hhat.rank := by
    have hle1 : (T.submatrix id j).rank ≤ T.rank :=
      Matrix.rank_submatrix_le_of_finite_width T id j
    have h1 : Hhat.rank ≤ T.rank := by
      simpa [hTid] using hle1
    have h2 : T.rank ≤ Hhat.rank := Matrix.rank_le_height T
    omega
  obtain ⟨CT, hTCT⟩ := exists_right_inverse_of_rank_eq T hTrank
  have hrowT_le : rowSpace Hhat ≤ rowSpace T := by
    have h := Q1.LinearAlgebra.Compression.rowSpace_mul_le Xhat T
    rwa [hXT] at h
  have hfinT : Module.finrank K ↥(rowSpace Hhat) = Module.finrank K ↥(rowSpace T) := by
    rw [← rank_eq_finrank_rowSpace, ← rank_eq_finrank_rowSpace, hTrank]
  have hrowHT : rowSpace Hhat = rowSpace T :=
    Submodule.eq_of_le_of_finrank_eq hrowT_le hfinT
  have hrowHAT : rowSpace HAhat = rowSpace T := by
    rw [← hrow_hat, hrowHT]
  have hZle : rowSpace HAhat ≤ rowSpace T := by rw [hrowHAT]
  obtain ⟨Ghat, hGT⟩ := exists_mul_eq_of_rowSpace_le T HAhat hZle
  have hHArank : HAhat.rank = Hhat.rank := by
    rw [rank_eq_finrank_rowSpace HAhat, rank_eq_finrank_rowSpace Hhat, hrow_hat]
  have hGrank : Ghat.rank = Hhat.rank := by
    calc Ghat.rank = (Ghat * T).rank :=
          (rank_mul_eq_of_mul_eq_one Ghat T CT hTCT).symm
      _ = HAhat.rank := by rw [hGT]
      _ = Hhat.rank := hHArank
  refine ⟨Hhat.rank, Xhat, Ghat, T, hHrank, rfl, hXrank, hGrank, hTrank,
    hXT.symm, hGT.symm, ?_, ?_⟩
  · calc
      H = Hhat * B_S := hH
      _ = (Xhat * T) * B_S := congrArg (fun M => M * B_S) hXT.symm
      _ = Xhat * T * B_S := rfl
  · calc
      HA = HAhat * B_S := hHA
      _ = (Ghat * T) * B_S := congrArg (fun M => M * B_S) hGT.symm
      _ = Ghat * T * B_S := rfl

example : combined_two_compressions_statement := @combined_two_compressions

/-- 02.02.02 §3.5：坐标化后的数据恢复原矩阵束。 -/
@[blueprint "target.recovery"
  (title := /-- 02.02.02 §3.5 坐标恢复 -/)
  (statement := /-- 若 $H=\hat HB_S$、$H_A=\hat H_AB_S$，则对每个频率 $\lambda$ 有 $P(\lambda)=(\lambda\hat H-\hat H_A)B_S$。 -/)
  (proof := /-- 代入 $H,H_A$ 的坐标表示并展开矩阵减法与数乘。 -/)
  (hasProof := true) (latexEnv := "claim")]
theorem coordinate_recovery {q k ℓ : ℕ}
    (H HA : Matrix (Fin q) (Fin k) K)
    (Hhat HAhat : Matrix (Fin q) (Fin ℓ) K)
    (B_S : Matrix (Fin ℓ) (Fin k) K)
    (hH : H = Hhat * B_S) (hHA : HA = HAhat * B_S) (lam : K) :
    lam • H - HA = (lam • Hhat - HAhat) * B_S := by
  rw [hH, hHA]
  exact pencil_eq_mul_general Hhat B_S HAhat lam

example : coordinate_recovery_statement := @coordinate_recovery

/-- 02.02.02 §3.6：两种压缩后的恢复。 -/
@[blueprint "target.combined_recovery"
  (title := /-- 02.02.02 §3.6 两种压缩后的恢复 -/)
  (statement := /-- 对任意频率 $\lambda$，有 $P(\lambda)=(\lambda\hat X-\hat G)TB_S$，其中 $P(\lambda)=\lambda(\hat XTB_S)-\hat GTB_S$。 -/)
  (proof := /-- 依次使用束恒等式，把 $TB_S$ 与 $T$ 分别提出来。 -/)
  (hasProof := true) (latexEnv := "corollary")]
theorem combined_coordinate_recovery {q k ℓ ω : ℕ}
    (Xhat Ghat : Matrix (Fin q) (Fin ω) K)
    (T : Matrix (Fin ω) (Fin ℓ) K)
    (B_S : Matrix (Fin ℓ) (Fin k) K) (lam : K) :
    lam • (Xhat * T * B_S) - Ghat * T * B_S =
      (lam • Xhat - Ghat) * T * B_S := by
  calc
    lam • (Xhat * T * B_S) - Ghat * T * B_S
        = (lam • (Xhat * T) - Ghat * T) * B_S :=
          pencil_eq_mul_general (Xhat * T) B_S (Ghat * T) lam
    _ = ((lam • Xhat - Ghat) * T) * B_S := by
          rw [pencil_eq_mul_general Xhat T Ghat lam]
    _ = (lam • Xhat - Ghat) * T * B_S := rfl

example : combined_coordinate_recovery_statement := @combined_coordinate_recovery

/-- 02.02.02 §3.7：坐标选择的非唯一性。 -/
@[blueprint "target.nonunique"
  (title := /-- 02.02.02 §3.7 坐标选择的非唯一性 -/)
  (statement := /-- 存在两个不同的行基与对应坐标矩阵，它们都有秩 $1$ 且恢复出同一个矩阵 $H$，但行基和坐标矩阵各自不同。 -/)
  (proof := /-- 取 $B_1=1$、$B_2=2$，坐标矩阵分别取 $\hat H_1=1$、$\hat H_2=1/2$；两种选择都恢复出 $H=1$，但 $B_1\ne B_2$、$\hat H_1\ne\hat H_2$。 -/)
  (hasProof := true) (latexEnv := "remark")]
theorem coordinate_basis_nonunique : coordinate_basis_nonunique_statement := by
  let B₁ : Matrix (Fin 1) (Fin 1) ℂ := !![1]
  let B₂ : Matrix (Fin 1) (Fin 1) ℂ := !![2]
  let Hhat₁ : Matrix (Fin 1) (Fin 1) ℂ := !![1]
  let Hhat₂ : Matrix (Fin 1) (Fin 1) ℂ := !![(1 / 2 : ℂ)]
  have hB₁ : B₁.rank = 1 := by
    have h : (1 : Matrix (Fin 1) (Fin 1) ℂ) * B₁ = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [B₁, Matrix.mul_apply]
    exact rank_eq_of_left_inverse B₁ (1 : Matrix (Fin 1) (Fin 1) ℂ) h
  have hB₂ : B₂.rank = 1 := by
    have h : !![(1 / 2 : ℂ)] * B₂ = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [B₂, Matrix.mul_apply] <;> norm_num
    exact rank_eq_of_left_inverse B₂ !![(1 / 2 : ℂ)] h
  have hHhat₁ : Hhat₁.rank = 1 := by
    have h : (1 : Matrix (Fin 1) (Fin 1) ℂ) * Hhat₁ = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Hhat₁, Matrix.mul_apply]
    exact rank_eq_of_left_inverse Hhat₁ (1 : Matrix (Fin 1) (Fin 1) ℂ) h
  have hHhat₂ : Hhat₂.rank = 1 := by
    have h : !![(1 : ℂ)] * Hhat₂ = !![(1 / 2 : ℂ)] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Hhat₂, Matrix.mul_apply]
    have hne : Hhat₂ ≠ 0 := by
      intro hzero
      have := congrFun (congrFun hzero 0) 0
      simp [Hhat₂] at this
    have hleft : !![(2 : ℂ)] * Hhat₂ = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Hhat₂, Matrix.mul_apply] <;> norm_num
    exact rank_eq_of_left_inverse Hhat₂ !![(2 : ℂ)] hleft
  have hBne : B₁ ≠ B₂ := by
    intro h
    have hval := congrFun (congrFun h 0) 0
    simp [B₁, B₂] at hval
  have hHne : Hhat₁ ≠ Hhat₂ := by
    intro h
    have hval := congrFun (congrFun h 0) 0
    simp [Hhat₁, Hhat₂] at hval
  have hprod : Hhat₁ * B₁ = Hhat₂ * B₂ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B₁, B₂, Hhat₁, Hhat₂, Matrix.mul_apply] <;> norm_num
  exact ⟨B₁, B₂, Hhat₁, Hhat₂, hB₁, hB₂, hBne, hHhat₁, hHhat₂, hprod, hHne⟩

example : coordinate_basis_nonunique_statement := @coordinate_basis_nonunique

end Q1.Observer.Compression
