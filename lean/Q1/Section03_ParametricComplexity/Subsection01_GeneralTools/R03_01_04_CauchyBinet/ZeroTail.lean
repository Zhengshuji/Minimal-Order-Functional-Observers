import Mathlib
import Q1.Tools.RowSpace
import Q1.Section00_EquivalentReformulation.Subsection03_Projections.R00_03_02_StructureBound.CoordinateChange

/-! 02.02.03 的零尾列压缩：`W ⊆ S × S` 时 `[H H_A]` 的尾列为零。 -/

namespace Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.CauchyBinet.GramKernel

open Matrix
open Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion
open Q1.Section00_EquivalentReformulation.Subsection03_Projections.StructureBound

variable {K : Type*} [Field K]

/-- 把 `H`、`HA` 横拼成 `[H H_A]` 的列索引矩阵。 -/
def pairMatrix {q k : ℕ} (H HA : Matrix (Fin q) (Fin k) K) :
    Matrix (Fin q) (Fin (k + k)) K :=
  fun i j => Fin.addCases (H i) (HA i) j

/-- **零尾列压缩**：若 `row[H H_A]` 落在前 `ℓ` 个坐标子空间 `S × S` 中，
则 `H`、`H_A` 的第 `j > ℓ` 列全为零。 -/
theorem tail_columns_zero {q k ℓ : ℕ} (H HA : Matrix (Fin q) (Fin k) K)
    (hℓ : ℓ ≤ k) (W : Submodule K (Fin (k + k) → K))
    (hrow : rowSpace (pairMatrix (K := K) H HA) ≤ W)
    (hW : W ≤ firstCoordSubmodule (K := K) (m := k + k) ℓ (by omega)) :
    (∀ (i : Fin q) (j : Fin k), ℓ ≤ (j : ℕ) → H i j = 0) ∧
      (∀ (i : Fin q) (j : Fin k), ℓ ≤ (j : ℕ) → HA i j = 0) := by
  constructor
  · intro i j hj
    have hrowi : pairMatrix (K := K) H HA i ∈ rowSpace (pairMatrix (K := K) H HA) :=
      Submodule.subset_span ⟨i, rfl⟩
    have hmem : pairMatrix (K := K) H HA i ∈
        firstCoordSubmodule (K := K) (m := k + k) ℓ (by omega) := hW (hrow hrowi)
    have hz := (mem_firstCoordSubmodule_iff (K := K) (m := k + k) ℓ (by omega)
      (pairMatrix (K := K) H HA i)).mp hmem
    have hcoord : ℓ ≤ (Fin.castAdd k j).val := by simpa using hj
    simpa [pairMatrix] using hz (Fin.castAdd k j) hcoord
  · intro i j hj
    have hrowi : pairMatrix (K := K) H HA i ∈ rowSpace (pairMatrix (K := K) H HA) :=
      Submodule.subset_span ⟨i, rfl⟩
    have hmem : pairMatrix (K := K) H HA i ∈
        firstCoordSubmodule (K := K) (m := k + k) ℓ (by omega) := hW (hrow hrowi)
    have hz := (mem_firstCoordSubmodule_iff (K := K) (m := k + k) ℓ (by omega)
      (pairMatrix (K := K) H HA i)).mp hmem
    have hcoord : ℓ ≤ (Fin.natAdd k j).val := by simp; omega
    have hz' : pairMatrix (K := K) H HA i (Fin.natAdd k j) = 0 :=
      hz (Fin.natAdd k j) hcoord
    simpa only [pairMatrix, Fin.addCases_right] using hz'

end Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.CauchyBinet.GramKernel
