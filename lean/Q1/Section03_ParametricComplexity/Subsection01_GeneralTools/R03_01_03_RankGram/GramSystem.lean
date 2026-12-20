import Mathlib.LinearAlgebra.Matrix.Rank
import Q1.Tools.RowSpace

/-!
`Q1/Section02_FeasibilityCertificates/Subsection03_Certificates/R02_03_02_GramCertificate/GramSystem.lean`

02.03.02 的 Gram 方程部分：对实矩阵 `Z` 与向量 `e0`，

`e0 ∈ row Z ↔ ∃ x, (Zᵀ Z) x = e0`。

这是Proposition 5 的最后一步（"行空间包含 ↔ Gram 方程可解"）；
"(5b) ↔ e0 ∈ row Z" 的 Bézout/窗口部分尚未迁入。
-/

set_option linter.unnecessarySimpa false

open Matrix Module

namespace Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.RankGram.GramCertificate

open Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion

/-- `Z` 的行空间是 `Zᵀ` 的乘法的像。 -/
theorem rowSpace_eq_range_transpose {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m]
    (Z : Matrix m k ℝ) :
    rowSpace Z = LinearMap.range (Matrix.transpose Z).mulVecLin := by
  rw [← range_eq_rowSpace]
  have hmap : Matrix.vecMulLinear Z = (Matrix.transpose Z).mulVecLin := by
    ext v
    simpa using (Matrix.vecMul_transpose (A := Matrix.transpose Z) v)
  rw [hmap]

/-- 实矩阵的 Gram 矩阵与转置有相同的像。 -/
theorem range_transpose_mul_self {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m]
    (Z : Matrix m k ℝ) :
    LinearMap.range ((Matrix.transpose Z * Z).mulVecLin) =
      LinearMap.range (Matrix.transpose Z).mulVecLin := by
  have hle : LinearMap.range ((Matrix.transpose Z * Z).mulVecLin) ≤
      LinearMap.range (Matrix.transpose Z).mulVecLin := by
    rintro _ ⟨x, rfl⟩
    refine ⟨Z.mulVecLin x, ?_⟩
    rw [Matrix.mulVecLin_mul]
    rfl
  have hdim : Module.finrank ℝ ↥(LinearMap.range ((Matrix.transpose Z * Z).mulVecLin)) =
      Module.finrank ℝ ↥(LinearMap.range (Matrix.transpose Z).mulVecLin) := by
    change (Matrix.transpose Z * Z).rank = (Matrix.transpose Z).rank
    rw [Matrix.rank_transpose_mul_self, Matrix.rank_transpose]
  exact Submodule.eq_of_le_of_finrank_eq hle hdim

/-- Gram 方程形式：`e0` 在 `Zᵀ` 的像中当且仅当 `ZᵀZ x = e0` 有解。 -/
theorem mem_range_transpose_iff_exists_gram {m k : Type*} [Fintype m] [Fintype k]
    [DecidableEq m] (Z : Matrix m k ℝ) (e0 : k → ℝ) :
    e0 ∈ LinearMap.range (Matrix.transpose Z).mulVecLin ↔
      ∃ x : k → ℝ, (Matrix.transpose Z * Z) *ᵥ x = e0 := by
  rw [← range_transpose_mul_self Z]
  exact LinearMap.mem_range

/-- **Gram 证书**（Proposition 5 的 Gram 方程部分）：
`e0 ∈ row Z` 当且仅当 `ZᵀZ x = e0` 有解。 -/
theorem gram_certificate {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m]
    (Z : Matrix m k ℝ) (e0 : k → ℝ) :
    e0 ∈ rowSpace Z ↔
      ∃ x : k → ℝ, (Matrix.transpose Z * Z) *ᵥ x = e0 := by
  rw [rowSpace_eq_range_transpose, mem_range_transpose_iff_exists_gram]

end Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.RankGram.GramCertificate
