import Q1.Foundations.R00_01_02_CompressionCriterion.Definitions
import Q1.Foundations.R00_01_02_CompressionCriterion.RowSpace
import Q1.Foundations.R00_01_02_CompressionCriterion.Algebraic
import Q1.Foundations.R00_01_02_CompressionCriterion.Spectral

/-!
`Q1/Foundations/R00_01_02_CompressionCriterion/Main.lean`

00.01.02《压缩判据（代数与谱形式）》的**定理目录**。阅读顺序与文档第 3 节一致。

设置：`K` 为域，`C, CA : K^{p×n}`，`L, LA : K^{q×n}`，`N : K^{n×k}` 且
`col N = ker [CA; C]`；压缩块 `H = L N`、`H_A = LA N`，`ω = rank H`。

定义（唯一来源 `Definitions.lean`）：`rawAlgebraic`（(5a) 原始形式）、
`rawSpectral`（(5b) 原始形式）、`compressedAlgebraic`（(5a) 压缩形式）、
`SpectralCondition`（(5b) 的每点秩形式）。

定理（与文档结论 2 的编号一一对应）：

1. `algebraic_iff_rowSpace`、`compressed_algebraic_iff_rowSpace`：
   (5a) ⟺ `row H_A ⊆ row H`（原始形式与压缩形式）；
2. `exists_factor_of_algebraic`：(5a) ⟹ 存在 `F` 使 `H_A = F H`；
3. `spectral_iff_pointwise`：(5b) ⟺ 对每个 `λ`，`rank (λH − H_A) = rank H`（同域版本）；
   `pencil_eq_of_factor`：`λH − F H = (λI − F) H`；
4. `rank_eq_of_spectral`：(5b) ⟹ `rank H_A = rank H`；
   以及打包形式 `compression_criterion`。

证明分别在 `RowSpace.lean`、`Algebraic.lean`、`Spectral.lean`；`Auxiliary.lean` 提供秩–零化度工具。
`(5b)` 的复参数版本（实数据、`λ ∈ ℂ`）不在本目录，见 01.01.06/01.01.07 的复化桥。
-/

namespace Q1.Foundations.CompressionCriterion

open Matrix

variable {K : Type*} [Field K]

/-! ### 定义

文档 §3 的核心定义在 `Definitions.lean`（唯一来源，避免与证明文件互相 import）：
`rawAlgebraic`、`rawSpectral`、`compressedAlgebraic`、`SpectralCondition`。
本文件不重复声明它们，只在其上按文档顺序陈述命题。
-/

/-! ### 结论 2(1)：(5a) 的行空间形式 -/

/-- (5a)（原始形式）当且仅当 `row LA ⊆ row L ⊔ row CA ⊔ row C`。 -/
theorem algebraic_iff_rowSpace {p q n : Type*} [Fintype p] [Fintype q] [Fintype n]
    (C CA : Matrix p n K) (L LA : Matrix q n K) :
    rawAlgebraic C CA L LA ↔
      rowSpace LA ≤ rowSpace L ⊔ rowSpace CA ⊔ rowSpace C :=
  rawAlgebraic_iff_rowSpace_raw C CA L LA

/-- (5a)（压缩形式）当且仅当 `row H_A ⊆ row H`。 -/
theorem compressed_algebraic_iff_rowSpace {q k : Type*} [Fintype q] [Fintype k]
    (H HA : Matrix q k K) :
    compressedAlgebraic H HA ↔ rowSpace HA ≤ rowSpace H :=
  compressedAlgebraic_iff_rowSpace H HA

/-! ### 结论 2(2)：(5a) 蕴涵 `H_A = F H` -/

/-- 若 (5a) 成立，则存在 `q × q` 矩阵 `F` 使 `H_A = F H`。 -/
theorem exists_factor_of_algebraic {p q n k : Type*}
    [Fintype p] [Fintype q] [Fintype n] [Fintype k] [DecidableEq q]
    (C CA : Matrix p n K) (L LA : Matrix q n K) (N : Matrix n k K)
    (hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker)
    (h : rawAlgebraic C CA L LA) :
    ∃ F : Matrix q q K, LA * N = F * (L * N) :=
  exists_factor_of_rawAlgebraic C CA L LA N hN h

/-! ### 结论 2(3)：(5b) 的每点秩形式与 `P(λ) = (λI − F)H` -/

/-- (5b) 当且仅当对每个 `λ`，`rank (λH − H_A) = rank H`。

这是**同域版本**：`λ` 取在矩阵所在域 `K` 中。实数据、`λ ∈ ℂ` 的版本需要复化，
见 01.01.06（`complexify`）与 01.01.07（`spectral_real_iff_minors`）。 -/
theorem spectral_iff_pointwise {p q n k : Type*}
    [Fintype p] [Fintype q] [Fintype n] [Fintype k]
    (C CA : Matrix p n K) (L LA : Matrix q n K) (N : Matrix n k K)
    (hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker) :
    rawSpectral C CA L LA ↔ SpectralCondition (L * N) (LA * N) :=
  rawSpectral_iff_compressed C CA L LA N hN

/-- 由 `H_A = F H` 得 `λH − F H = (λI − F) H`。 -/
theorem pencil_eq_of_factor {q k : Type*} [Fintype q] [Fintype k] [DecidableEq q]
    (F : Matrix q q K) (H : Matrix q k K) (lam : K) :
    lam • H - F * H = (lam • (1 : Matrix q q K) - F) * H := by
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]

/-! ### 结论 2(4)：(5b) 蕴涵 `rank H_A = rank H` -/

/-- 若 (5b) 成立，则 `rank H_A = rank H`（文档的 (4) 其实只需 (5b)）。 -/
theorem rank_eq_of_spectral {p q n k : Type*}
    [Fintype p] [Fintype q] [Fintype n] [Fintype k]
    (C CA : Matrix p n K) (L LA : Matrix q n K) (N : Matrix n k K)
    (hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker)
    (h : rawSpectral C CA L LA) :
    (LA * N).rank = (L * N).rank :=
  rank_HA_eq_rank_H_of_rawSpectral C CA L LA N hN h

/-! ### 打包形式（向后兼容） -/

/-- **压缩判据（00.01.02 结论 2）**：设 `N` 的列张成 `ker [CA; C]`，则

1. (5a) `↔` 压缩代数条件，且 `⟹ H_A = F H`；
2. (5b) `↔` 压缩谱条件，且 `⟹ rank H_A = rank H`。
-/
theorem compression_criterion {p q n k : Type*}
    [Fintype p] [Fintype q] [Fintype n] [Fintype k] [DecidableEq q]
    (C CA : Matrix p n K) (L LA : Matrix q n K) (N : Matrix n k K)
    (hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker) :
    (rawAlgebraic C CA L LA ↔ compressedAlgebraic (L * N) (LA * N)) ∧
      (rawAlgebraic C CA L LA → ∃ F : Matrix q q K, LA * N = F * (L * N)) ∧
      (rawSpectral C CA L LA ↔ compressedSpectral (L * N) (LA * N)) ∧
      (rawSpectral C CA L LA → (LA * N).rank = (L * N).rank) :=
  ⟨rawAlgebraic_iff_compressed C CA L LA N hN,
   fun h => exists_factor_of_rawAlgebraic C CA L LA N hN h,
   rawSpectral_iff_compressed C CA L LA N hN,
   fun h => rank_HA_eq_rank_H_of_rawSpectral C CA L LA N hN h⟩

end Q1.Foundations.CompressionCriterion
