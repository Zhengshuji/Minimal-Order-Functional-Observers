import Q1.Foundations.R00_01_02_CompressionCriterion.RowSpace
import Q1.Foundations.R00_01_02_CompressionCriterion.Algebraic
import Q1.Foundations.R00_01_02_CompressionCriterion.Spectral

/-!
Formalization of the Claims of 00.01.02: Compression Criterion.
-/

namespace Q1.Foundations.CompressionCriterion

open Matrix

variable {K : Type*} [Field K]

/--
[Claim 1] (5a) 的行空间形式（原始数据）。

数学内容：若 `col N = ker [CA; C]`，则 (5a) 等价于
`row LA ⊆ row L ⊔ row CA ⊔ row C`。

对应文档：00.01.02，Claim 1。
-/
theorem claim1_rowSpace {p q n : Type*} [Fintype p] [Fintype q] [Fintype n]
    (C CA : Matrix p n K) (L LA : Matrix q n K) :
    rawAlgebraic C CA L LA ↔
      rowSpace LA ≤ rowSpace L ⊔ rowSpace CA ⊔ rowSpace C :=
  rawAlgebraic_iff_rowSpace_raw C CA L LA

/--
[Claim 1] (5a) 的行空间形式（压缩数据）。

数学内容：(5a) 的压缩形式等价于 `row H_A ⊆ row H`。

对应文档：00.01.02，Claim 1。
-/
theorem claim1_rowSpace_compressed {q k : Type*} [Fintype q] [Fintype k]
    (H HA : Matrix q k K) :
    compressedAlgebraic H HA ↔ rowSpace HA ≤ rowSpace H :=
  compressedAlgebraic_iff_rowSpace H HA

/--
[Claim 2] (5a) 蕴涵因子化 `H_A = F H`。

数学内容：若 (5a) 成立，则存在 `q × q` 矩阵 `F`，使 `H_A = F H`。

对应文档：00.01.02，Claim 2。
-/
theorem claim2_factor {p q n k : Type*}
    [Fintype p] [Fintype q] [Fintype n] [Fintype k] [DecidableEq q]
    (C CA : Matrix p n K) (L LA : Matrix q n K) (N : Matrix n k K)
    (hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker)
    (h : rawAlgebraic C CA L LA) :
    ∃ F : Matrix q q K, LA * N = F * (L * N) :=
  exists_factor_of_rawAlgebraic C CA L LA N hN h

/--
[Claim 3] (5b) 的每点秩形式。

数学内容：`(5b) ↔ ∀ λ, rank (λH − H_A) = rank H`（同域版本）。

对应文档：00.01.02，Claim 3。
-/
theorem claim3_pointwise {p q n k : Type*}
    [Fintype p] [Fintype q] [Fintype n] [Fintype k]
    (C CA : Matrix p n K) (L LA : Matrix q n K) (N : Matrix n k K)
    (hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker) :
    rawSpectral C CA L LA ↔ SpectralCondition (L * N) (LA * N) :=
  rawSpectral_iff_compressed C CA L LA N hN

/--
[Claim 3] 铅笔分解 `P(λ) = (λI − F)H`。

数学内容：由 `H_A = F H` 得 `λH − F H = (λI − F) H`。

对应文档：00.01.02，Claim 3（第二句）。
-/
theorem claim3_pencil_eq {q k : Type*} [Fintype q] [Fintype k] [DecidableEq q]
    (F : Matrix q q K) (H : Matrix q k K) (lam : K) :
    lam • H - F * H = (lam • (1 : Matrix q q K) - F) * H := by
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]

/--
[Claim 4] (5b) 蕴涵 `rank H_A = rank H`。

数学内容：若 (5b) 成立，则 `rank H_A = rank H`（不需要 (5a)）。

对应文档：00.01.02，Claim 4。
-/
theorem claim4_rank_eq {p q n k : Type*}
    [Fintype p] [Fintype q] [Fintype n] [Fintype k]
    (C CA : Matrix p n K) (L LA : Matrix q n K) (N : Matrix n k K)
    (hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker)
    (h : rawSpectral C CA L LA) :
    (LA * N).rank = (L * N).rank :=
  rank_HA_eq_rank_H_of_rawSpectral C CA L LA N hN h

end Q1.Foundations.CompressionCriterion
