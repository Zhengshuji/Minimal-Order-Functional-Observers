import Q1.Section00_EquivalentReformulation.Subsection01_Compression.R00_01_02_CompressionCriterion.Auxiliary
import Q1.Section00_EquivalentReformulation.Subsection01_Compression.R00_01_02_CompressionCriterion.Definitions

/-!
`Q1/Section00_EquivalentReformulation/Subsection01_Compression/R00_01_02_CompressionCriterion/Algebraic.lean`

00.01.02 的代数部分：(5a) 的压缩等价，以及 (5a) ⟹ `H_A = F H`。
-/

namespace Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion

open Matrix

variable {K : Type*} [Field K]

/-- **(5a) 的行空间形式（原始数据版本）**：
`rank [LA; L; CA; C] = rank [L; CA; C]` 当且仅当 `row LA ≤ row L ⊔ row CA ⊔ row C`。 -/
theorem rawAlgebraic_iff_rowSpace_raw {p q n : Type*} [Fintype p] [Fintype q] [Fintype n]
    (C CA : Matrix p n K) (L LA : Matrix q n K) :
    rawAlgebraic C CA L LA ↔
      rowSpace LA ≤ rowSpace L ⊔ rowSpace CA ⊔ rowSpace C := by
  unfold rawAlgebraic
  rw [rank_fromRows_eq_rank_iff, rowSpace_fromRows, rowSpace_fromRows, sup_assoc]

/-- **(5a) 的行空间形式（压缩数据版本）**：`rank [H_A; H] = rank H ↔ row H_A ≤ row H`。 -/
theorem compressedAlgebraic_iff_rowSpace {q k : Type*} [Fintype q] [Fintype k]
    (H HA : Matrix q k K) :
    compressedAlgebraic H HA ↔ rowSpace HA ≤ rowSpace H := by
  unfold compressedAlgebraic
  exact rank_fromRows_eq_rank_iff HA H

/-- **(5a) 的矩阵层等价。** -/
theorem rawAlgebraic_iff_compressed {p q n k : Type*}
    [Fintype p] [Fintype q] [Fintype n] [Fintype k]
    (C CA : Matrix p n K) (L LA : Matrix q n K) (N : Matrix n k K)
    (hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker) :
    rawAlgebraic C CA L LA ↔ compressedAlgebraic (L * N) (LA * N) := by
  have hP : (Matrix.fromRows L (Matrix.fromRows CA C)).mulVecLin.ker =
      Submodule.map N.mulVecLin ((L * N).mulVecLin.ker) :=
    ker_fromRows_eq_map L (Matrix.fromRows CA C) N hN
  have hmap :
      Submodule.map LA.mulVecLin
          (Submodule.map N.mulVecLin ((L * N).mulVecLin.ker)) =
        Submodule.map (LA * N).mulVecLin ((L * N).mulVecLin.ker) :=
    map_ker_eq LA N _
  have hraw : rawAlgebraic C CA L LA ↔
      Module.finrank K ↥(Submodule.map LA.mulVecLin
        (Matrix.fromRows L (Matrix.fromRows CA C)).mulVecLin.ker) = 0 := by
    have hrank : (Matrix.fromRows LA (Matrix.fromRows L (Matrix.fromRows CA C))).rank =
        (Matrix.fromRows L (Matrix.fromRows CA C)).rank +
          Module.finrank K ↥(Submodule.map LA.mulVecLin
            (Matrix.fromRows L (Matrix.fromRows CA C)).mulVecLin.ker) := by
      rw [rank_fromRows_comm (A := LA) (B := Matrix.fromRows L (Matrix.fromRows CA C))]
      exact Q1.Section00_EquivalentReformulation.Subsection01_Compression.RankIdentity.rank_fromRows_add_map
        (Matrix.fromRows L (Matrix.fromRows CA C)) LA
    unfold rawAlgebraic
    rw [hrank]
    constructor
    · intro h; omega
    · intro h; rw [h]; omega
  have hcomp : compressedAlgebraic (L * N) (LA * N) ↔
      Module.finrank K ↥(Submodule.map (LA * N).mulVecLin
        ((L * N).mulVecLin.ker)) = 0 := by
    have hrank : (Matrix.fromRows (LA * N) (L * N)).rank =
        (L * N).rank +
          Module.finrank K ↥(Submodule.map (LA * N).mulVecLin ((L * N).mulVecLin.ker)) := by
      rw [rank_fromRows_comm (A := LA * N) (B := L * N)]
      exact Q1.Section00_EquivalentReformulation.Subsection01_Compression.RankIdentity.rank_fromRows_add_map (L * N) (LA * N)
    unfold compressedAlgebraic
    rw [hrank]
    constructor
    · intro h; omega
    · intro h; rw [h]; omega
  rw [hraw, hcomp, hP, hmap]

/-- **(5a) 的行空间形式**：`row (H_A) ≤ row H`。 -/
theorem rawAlgebraic_iff_rowSpace {p q n k : Type*}
    [Fintype p] [Fintype q] [Fintype n] [Fintype k]
    (C CA : Matrix p n K) (L LA : Matrix q n K) (N : Matrix n k K)
    (hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker) :
    rawAlgebraic C CA L LA ↔ rowSpace (LA * N) ≤ rowSpace (L * N) := by
  rw [rawAlgebraic_iff_compressed C CA L LA N hN]
  exact rank_fromRows_eq_rank_iff (LA * N) (L * N)

/-- 行空间包含于 `row H` 的矩阵都是 `F H`。 -/
theorem exists_factor_of_rowSpace_le {q k : Type*} [Fintype q] [Fintype k] [DecidableEq q]
    (H HA : Matrix q k K) (h : rowSpace HA ≤ rowSpace H) :
    ∃ F : Matrix q q K, HA = F * H := by
  have hex : ∀ i : q, ∃ u : q → K, Matrix.vecMul u H = HA i := by
    intro i
    have hi : HA i ∈ rowSpace H := h (Submodule.subset_span ⟨i, rfl⟩)
    rw [← range_eq_rowSpace] at hi
    obtain ⟨u, hu⟩ := hi
    exact ⟨u, hu⟩
  choose u hu using hex
  let F : Matrix q q K := fun i j => u i j
  refine ⟨F, ?_⟩
  ext i j
  rw [Matrix.mul_apply]
  exact (congrFun (hu i) j).symm

/-- **Claim 2(ii)**：`H_A` 是 `H` 的行组合。 -/
theorem exists_factor_of_rawAlgebraic {p q n k : Type*}
    [Fintype p] [Fintype q] [Fintype n] [Fintype k] [DecidableEq q]
    (C CA : Matrix p n K) (L LA : Matrix q n K) (N : Matrix n k K)
    (hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker)
    (h : rawAlgebraic C CA L LA) :
    ∃ F : Matrix q q K, LA * N = F * (L * N) := by
  have hrow := (rawAlgebraic_iff_rowSpace C CA L LA N hN).mp h
  exact exists_factor_of_rowSpace_le (L * N) (LA * N) hrow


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

end Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion
