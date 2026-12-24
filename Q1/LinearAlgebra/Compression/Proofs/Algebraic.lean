import Architect
import Q1.LinearAlgebra.Compression.Statements
import Q1.LinearAlgebra.Compression.Internal.Criterion
import Q1.LinearAlgebra.Compression.Internal.RowSpace

/-! 02.01.01 §3.4–3.5 两条代数判据与因子化。 -/

namespace Q1.LinearAlgebra.Compression

open Matrix
open Q1.LinearAlgebra.RowCore

variable {K : Type*} [Field K]

/-- 压缩形式的 `(5a)` 等价于行空间包含。 -/
theorem compressedAlgebraic_iff_rowSpace {q k : Type*} [Fintype q] [Fintype k]
    (H HA : Matrix q k K) : compressedAlgebraic H HA ↔ rowSpace HA ≤ rowSpace H := by
  unfold compressedAlgebraic
  exact rank_fromRows_eq_rank_iff HA H

/-- `(5a)` 的矩阵层压缩等价。 -/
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
      exact rank_fromRows_add_map (Matrix.fromRows L (Matrix.fromRows CA C)) LA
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
      exact rank_fromRows_add_map (L * N) (LA * N)
    unfold compressedAlgebraic
    rw [hrank]
    constructor
    · intro h; omega
    · intro h; rw [h]; omega
  rw [hraw, hcomp, hP, hmap]

/-- 一般域形式的 `(5a)` 行空间判据。 -/
theorem rawAlgebraic_iff_rowSpace_general {K : Type*} [Field K] {p q n k : Type*}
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

/-- 一般域形式的因子化判据。 -/
theorem rawAlgebraic_iff_exists_factor_general {K : Type*} [Field K] {p q n k : Type*}
    [Fintype p] [Fintype q] [Fintype n] [Fintype k] [DecidableEq q]
    (C CA : Matrix p n K) (L LA : Matrix q n K) (N : Matrix n k K)
    (hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker) :
    rawAlgebraic C CA L LA ↔ ∃ F : Matrix q q K, LA * N = F * (L * N) := by
  constructor
  · intro h
    have hrow := (rawAlgebraic_iff_rowSpace_general C CA L LA N hN).mp h
    obtain ⟨F, hF⟩ := exists_factor_of_rowSpace_le (L * N) (LA * N) hrow
    exact ⟨F, hF⟩
  · rintro ⟨F, hF⟩
    refine (rawAlgebraic_iff_rowSpace_general C CA L LA N hN).mpr ?_
    rw [hF]
    exact rowSpace_mul_le F (L * N)

/-- 02.01.01.4：`(5a)` 的行空间形式（复域）。 -/
@[blueprint "compression.algebraic"
  (title := /-- 02.01.01 §3.4 行空间形式 -/)
  (statement := /-- 若 $N$ 的列张成 $\ker[CA;C]$，则 $(5a)$ 等价于 $\operatorname{row}H_A\subseteq\operatorname{row}H$，其中 $H=LN,\ H_A=LAN$。 -/)
  (proof := /-- 对 $[LA;L;CA;C]$ 与 $[L;CA;C]$ 分别应用秩恒等式消去公共块 $CA,C$。 -/)
  (hasProof := true) (latexEnv := "proposition")]
theorem rawAlgebraic_iff_rowSpace {p q n k : Type*}
    [Fintype p] [Fintype q] [Fintype n] [Fintype k]
    (C CA : Matrix p n ℂ) (L LA : Matrix q n ℂ) (N : Matrix n k ℂ)
    (hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker) :
    rawAlgebraic C CA L LA ↔ rowSpace (LA * N) ≤ rowSpace (L * N) :=
  rawAlgebraic_iff_rowSpace_general C CA L LA N hN

/-- 02.01.01.5：`(5a)` 等价于同一方阵的因子化（复域）。 -/
@[blueprint "compression.factor"
  (title := /-- 02.01.01 §3.5 因子化 -/)
  (statement := /-- 在 $(5a)$ 的行空间形式下，$(5a)$ 等价于存在 $q\times q$ 矩阵 $F$ 使 $H_A=FH$。 -/)
  (proof := /-- 正向逐行取 $H_A$ 行的线性组合系数；反向由乘积的行空间包含直接得到。 -/)
  (hasProof := true) (latexEnv := "corollary")]
theorem rawAlgebraic_iff_exists_factor {p q n k : Type*}
    [Fintype p] [Fintype q] [Fintype n] [Fintype k] [DecidableEq q]
    (C CA : Matrix p n ℂ) (L LA : Matrix q n ℂ) (N : Matrix n k ℂ)
    (hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker) :
    rawAlgebraic C CA L LA ↔ ∃ F : Matrix q q ℂ, LA * N = F * (L * N) :=
  rawAlgebraic_iff_exists_factor_general C CA L LA N hN

example : rawAlgebraic_iff_rowSpace_statement := @rawAlgebraic_iff_rowSpace
example : rawAlgebraic_iff_exists_factor_statement := @rawAlgebraic_iff_exists_factor

/-- 因子化给出矩阵束分解 `P(λ) = (λI - F) H`。 -/
theorem pencil_eq_of_factor {q n k : Type*} [Fintype q] [Fintype n] [Fintype k]
    [DecidableEq q]
    (L : Matrix q n K) (N : Matrix n k K) (LA : Matrix q n K) (F : Matrix q q K)
    (hF : LA * N = F * (L * N)) (lam : K) :
    pencil (L * N) (LA * N) lam = (lam • (1 : Matrix q q K) - F) * (L * N) := by
  unfold pencil
  rw [hF, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]

end Q1.LinearAlgebra.Compression
