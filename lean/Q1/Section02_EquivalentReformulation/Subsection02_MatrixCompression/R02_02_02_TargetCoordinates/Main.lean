import Q1.Section00_EquivalentReformulation.Subsection01_Compression.R00_01_02_CompressionCriterion.Main
import Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.R00_02_01_AttainablePairs.Main
import Q1.Section00_EquivalentReformulation.Subsection03_Projections.R00_03_02_StructureBound.Projection
import Q1.Section00_EquivalentReformulation.Subsection03_Projections.R00_03_02_StructureBound.CoordinateChange
import Q1.Section02_EquivalentReformulation.Subsection02_MatrixCompression.R02_02_01_FullColumnRank.Main
import Q1.Section02_EquivalentReformulation.Tools.GeneralizedInverse
import Q1.Section02_EquivalentReformulation.Tools.PivotFactorization
import Q1.Tools.BasisExtraction
import Q1.Tools.RowSpace

/-!
# 02.02.02 目标空间坐标化压缩

Section 02 接口：在压缩数据 `(H, H_A)` 上取目标行空间 `S = row (A N)`，
用 `S` 的行基 `B_S` 把 `H, H_A` 坐标化为 `H = Ĥ B_S`、`H_A = Ĥ_A B_S`，
再在坐标上作全列秩分解并合并两种压缩为
`H = X̂ T B_S`、`H_A = Ĝ T B_S`。

本文件覆盖 02.02.02 的 §5 条目：

* `targetRowSpace`（02.02.02.1）；
* `rows_eq_and_subset_targetSpace`（02.02.02.2，薄封装旧 R00.03.02）；
* `exists_target_row_basis` / `exists_target_coordinates`（02.02.02.3）；
* `combined_two_compressions`（02.02.02.4）；
* `coordinate_recovery`（02.02.02.5）；
* `combined_coordinate_recovery`（02.02.02.6）。

存在性部分补齐：目标行空间的行基 `B_S` 由 `exists_injective_linearIndependent`
从 `row (A N)` 的行中选出；合并压缩的公共行因子 `T` 复用
`PivotFactorization.exists_pivot_factorization`，列满秩性由秩关系得到。
-/

namespace Q1.Section02_EquivalentReformulation.Subsection02_MatrixCompression.TargetCoordinates

open Matrix
open Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion
open Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.AttainablePairs
open Q1.Section00_EquivalentReformulation.Subsection03_Projections.StructureBound
open Q1.Section02_EquivalentReformulation.Tools.GeneralizedInverse
open Q1.Section02_EquivalentReformulation.Subsection02_MatrixCompression.FullColumnRank

variable {K : Type*} [Field K]

/-! ## 02.02.02.1 目标行空间 -/

/-- 02.02.02.1：目标行空间 `S = row (A * N)`。 -/
def targetRowSpace {n k : Type*} [Fintype n] [Fintype k]
    (N : Matrix n k K) (A : Matrix n n K) : Submodule K (k → K) :=
  rowSpace (A * N)

/-! ## 02.02.02.2 行空间落在 `S` 中 -/

/-- 02.02.02.2：若 `(H, H_A) = (L N, L A N)` 满足 `(5a)(5b)`，则
`row H_A = row H`，且两者都落在目标行空间 `S = row (A N)` 中。
这是旧 `R00_03_02_StructureBound` 对应声明的 Section 02 薄封装。 -/
theorem rows_eq_and_subset_targetSpace {q n k : Type*}
    [Fintype q] [Fintype n] [Fintype k] [DecidableEq n]
    (L : Matrix q n K) (A : Matrix n n K) (N : Matrix n k K)
    (hA : compressedAlgebraic (L * N) (L * A * N))
    (hS : compressedSpectral (L * N) (L * A * N)) :
    rowSpace (L * A * N) = rowSpace (L * N) ∧
      rowSpace (L * A * N) ≤ targetRowSpace N A := by
  have h := projections_eq_and_contained_S L A N hA hS
  exact ⟨h.1, by simpa [targetRowSpace] using h.2⟩

/-! ## 02.02.02.3 目标空间坐标化 -/

/-- 02.02.02.3 的存在性：`row (A N)` 有一组由自身行选出的基 `B_S`。 -/
theorem exists_target_row_basis {n k : ℕ}
    (N : Matrix (Fin n) (Fin k) K) (A : Matrix (Fin n) (Fin n) K) :
    ∃ B_S : Matrix (Fin (A * N).rank) (Fin k) K,
      B_S.rank = (A * N).rank ∧ rowSpace B_S = targetRowSpace N A := by
  classical
  let M : Matrix (Fin n) (Fin k) K := A * N
  have hspan : Module.finrank K (Submodule.span K (Set.range M.row)) = M.rank :=
    (Matrix.rank_eq_finrank_span_row M).symm
  obtain ⟨ρ, hρ, hLI⟩ :=
    Q1.Section02_FeasibilityCertificates.Subsection03_Certificates.ZeroFreeRows.exists_injective_linearIndependent
      (K := K) (v := M.row) hspan
  let B_S : Matrix (Fin M.rank) (Fin k) K := M.submatrix ρ id
  have hrow : B_S.row = M.row ∘ ρ := by
    funext i
    rfl
  have hBrank : B_S.rank = M.rank := by
    rw [Matrix.rank_eq_finrank_span_row, hrow, finrank_span_eq_card hLI]
    simp
  refine ⟨B_S, ?_, ?_⟩
  · simpa [M] using hBrank
  · change rowSpace B_S = rowSpace M
    apply Submodule.eq_of_le_of_finrank_eq
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨ρ i, rfl⟩
    · rw [← rank_eq_finrank_rowSpace B_S, ← rank_eq_finrank_rowSpace M]
      exact hBrank

/-- 02.02.02.3：行空间包含于 `row B_S` 时，每个矩阵都可写成坐标矩阵右乘 `B_S`。 -/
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
  have hHsub : rowSpace (L * N) ≤ rowSpace (A * N) := by
    rw [← hproj.1]
    exact hproj.2
  have hHZ : ∀ i, (L * N) i ∈ rowSpace B_S := fun i => by
    rw [hBS]
    exact hHsub (Submodule.subset_span ⟨i, rfl⟩)
  have hHAZ : ∀ i, (L * A * N) i ∈ rowSpace B_S := fun i => by
    rw [hBS]
    exact hproj.2 (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨Hhat, hHhat⟩ := exists_matrix_lift B_S (L * N) hHZ
  obtain ⟨HAhat, hHAhat⟩ := exists_matrix_lift B_S (L * A * N) hHAZ
  exact ⟨Hhat, HAhat, hHhat.symm, hHAhat.symm⟩

/-! ## 02.02.02.4 两种压缩的合并形式 -/

/-- 02.02.02.4：在坐标 `(Ĥ, Ĥ_A)` 上取公共行基 `T`，得到合并压缩
`Ĥ = X̂ T`、`Ĥ_A = Ĝ T`（`X̂, Ĝ` 列满秩，`T` 行满秩），从而
`H = X̂ T B_S`、`H_A = Ĝ T B_S`。 -/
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
  have hrank : HA.rank = H.rank := rank_eq_of_compressedSpectral H HA hS
  have hfin : Module.finrank K ↥(rowSpace HA) = Module.finrank K ↥(rowSpace H) := by
    rw [← rank_eq_finrank_rowSpace, ← rank_eq_finrank_rowSpace, hrank]
  have hrow : rowSpace HA = rowSpace H :=
    Submodule.eq_of_le_of_finrank_eq hrow_le hfin
  -- 右乘行满秩 `B_S` 在行向量上单射，故坐标的行空间相同。
  have hinj : Function.Injective (rowMul B_S) := by
    intro u v huv
    have h := congrArg (fun w => w ᵥ* C_S) huv
    have hrowu : rowMul B_S u = u ᵥ* B_S := by
      change B_S.transpose *ᵥ u = u ᵥ* B_S
      exact Matrix.mulVec_transpose B_S u
    have hrowv : rowMul B_S v = v ᵥ* B_S := by
      change B_S.transpose *ᵥ v = v ᵥ* B_S
      exact Matrix.mulVec_transpose B_S v
    rw [hrowu, hrowv] at h
    rw [Matrix.vecMul_vecMul u B_S C_S, Matrix.vecMul_vecMul v B_S C_S, hBC] at h
    simpa using h
  have hmap : (rowSpace Hhat).map (rowMul B_S) = (rowSpace HAhat).map (rowMul B_S) := by
    rw [← rowSpace_mul_eq_map Hhat B_S, ← rowSpace_mul_eq_map HAhat B_S,
      hH.symm, hHA.symm, hrow]
  have hrow_hat : rowSpace Hhat = rowSpace HAhat :=
    (Submodule.map_injective_of_injective hinj).eq_iff.mp hmap
  -- 在 `Ĥ` 上取行基 `T`，并写成 `Ĥ = X̂ T`。
  obtain ⟨j, hli, T, ⟨hXT, hTid⟩, -⟩ :=
    Q1.Section02_EquivalentReformulation.Tools.PivotFactorization.exists_pivot_factorization
      (K := K) Hhat rfl
  let Xhat : Matrix (Fin q) (Fin Hhat.rank) K := Hhat.submatrix id j
  have hliX : LinearIndependent K Xhat.col := by
    have hcol : Xhat.col = Hhat.col ∘ j := by
      funext i
      rfl
    rw [hcol]
    exact hli
  have hXrank : Xhat.rank = Hhat.rank := by
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hliX]
    simp
  have hTrank : T.rank = Hhat.rank := by
    have hle1 : (T.submatrix id j).rank ≤ T.rank := Matrix.rank_submatrix_le T id j
    have h1 : Hhat.rank ≤ T.rank := by
      simpa [hTid] using hle1
    have h2 : T.rank ≤ Hhat.rank := Matrix.rank_le_height T
    omega
  obtain ⟨CT, hTCT⟩ := exists_right_inverse_of_rank_eq T hTrank
  have hrowT_le : rowSpace Hhat ≤ rowSpace T := by
    have h := rowSpace_mul_le Xhat T
    rwa [hXT] at h
  have hfinT : Module.finrank K ↥(rowSpace Hhat) = Module.finrank K ↥(rowSpace T) := by
    rw [← rank_eq_finrank_rowSpace, ← rank_eq_finrank_rowSpace, hTrank]
  have hrowHT : rowSpace Hhat = rowSpace T :=
    Submodule.eq_of_le_of_finrank_eq hrowT_le hfinT
  have hrowHAT : rowSpace HAhat = rowSpace T := by
    rw [← hrow_hat, hrowHT]
  -- 把 `Ĥ_A` 写成 `Ĝ T`。
  have hZ : ∀ i, HAhat i ∈ rowSpace T := fun i => by
    rw [← hrowHAT]
    exact Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨Ghat, hGT⟩ := exists_matrix_lift T HAhat hZ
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

/-- 02.02.02.4（原始数据形式）：在 `(5a)(5b)` 与行基 `B_S` 下，
同时得到目标坐标 `(Ĥ, Ĥ_A)` 与合并压缩 `H = X̂ T B_S`、`H_A = Ĝ T B_S`。 -/
theorem combined_two_compressions_of_feasible {q n k ℓ : ℕ}
    (L : Matrix (Fin q) (Fin n) K) (A : Matrix (Fin n) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K)
    (B_S : Matrix (Fin ℓ) (Fin k) K) (hBrank : B_S.rank = ℓ)
    (hBS : rowSpace B_S = targetRowSpace N A)
    (hA : compressedAlgebraic (L * N) (L * A * N))
    (hS : compressedSpectral (L * N) (L * A * N)) :
    ∃ (Hhat HAhat : Matrix (Fin q) (Fin ℓ) K) (ω : ℕ)
      (Xhat Ghat : Matrix (Fin q) (Fin ω) K)
      (T : Matrix (Fin ω) (Fin ℓ) K),
      L * N = Hhat * B_S ∧ L * A * N = HAhat * B_S ∧
        (L * N).rank = ω ∧ Hhat.rank = ω ∧
        Xhat.rank = ω ∧ Ghat.rank = ω ∧ T.rank = ω ∧
        Hhat = Xhat * T ∧ HAhat = Ghat * T ∧
        L * N = Xhat * T * B_S ∧ L * A * N = Ghat * T * B_S := by
  obtain ⟨Hhat, HAhat, hH, hHA⟩ := exists_target_coordinates L A N B_S hBS hA hS
  obtain ⟨ω, Xhat, Ghat, T, hHω, hHhatω, hX, hG, hT, hXT, hGT, hHout, hHAout⟩ :=
    combined_two_compressions B_S hBrank (L * N) (L * A * N) Hhat HAhat hH hHA hA hS
  exact ⟨Hhat, HAhat, ω, Xhat, Ghat, T, hH, hHA, hHω, hHhatω, hX, hG, hT,
    hXT, hGT, hHout, hHAout⟩

/-! ## 02.02.02.5 坐标恢复 -/

/-- 02.02.02.5：坐标化后的数据恢复原来的矩阵束 `P(λ)`。 -/
theorem coordinate_recovery {q k ℓ : ℕ}
    (H HA : Matrix (Fin q) (Fin k) K)
    (Hhat HAhat : Matrix (Fin q) (Fin ℓ) K)
    (B_S : Matrix (Fin ℓ) (Fin k) K)
    (hH : H = Hhat * B_S) (hHA : HA = HAhat * B_S) (lam : K) :
    lam • H - HA = (lam • Hhat - HAhat) * B_S := by
  rw [hH, hHA]
  exact pencil_eq_mul Hhat B_S HAhat lam

/-! ## 02.02.02.6 两种压缩后的恢复 -/

/-- 02.02.02.6：由 `(X̂, Ĝ, T, B_S)` 恢复原来的矩阵束 `P(λ)`。 -/
theorem combined_coordinate_recovery {q k ℓ ω : ℕ}
    (Xhat Ghat : Matrix (Fin q) (Fin ω) K)
    (T : Matrix (Fin ω) (Fin ℓ) K)
    (B_S : Matrix (Fin ℓ) (Fin k) K) (lam : K) :
    lam • (Xhat * T * B_S) - Ghat * T * B_S =
      (lam • Xhat - Ghat) * T * B_S := by
  calc
    lam • (Xhat * T * B_S) - Ghat * T * B_S
        = (lam • (Xhat * T) - Ghat * T) * B_S :=
          pencil_eq_mul (Xhat * T) B_S (Ghat * T) lam
    _ = ((lam • Xhat - Ghat) * T) * B_S := by
          rw [pencil_eq_mul Xhat T Ghat lam]
    _ = (lam • Xhat - Ghat) * T * B_S := rfl

end Q1.Section02_EquivalentReformulation.Subsection02_MatrixCompression.TargetCoordinates
