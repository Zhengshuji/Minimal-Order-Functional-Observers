import Q1.Foundations.R00_01_02_CompressionCriterion.Auxiliary
import Q1.Foundations.R00_01_02_CompressionCriterion.Definitions

/-!
`Q1/Foundations/R00_01_02_CompressionCriterion/Spectral.lean`

00.01.02 的谱部分：(5b) 的压缩等价、常数秩的两种说法、
以及 (5b) ⟹ `rank H_A = rank H`。
-/

namespace Q1.Foundations.CompressionCriterion

open Matrix

variable {K : Type*} [Field K]

/-- **(5b) 的矩阵层等价。** -/
theorem rawSpectral_iff_compressed {p q n k : Type*}
    [Fintype p] [Fintype q] [Fintype n] [Fintype k]
    (C CA : Matrix p n K) (L LA : Matrix q n K) (N : Matrix n k K)
    (hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker) :
    rawSpectral C CA L LA ↔ compressedSpectral (L * N) (LA * N) := by
  have hsub : ∀ lam : K, (lam • L - LA) * N = lam • (L * N) - LA * N := by
    intro lam
    simp [Matrix.sub_mul, Matrix.smul_mul]
  constructor
  · intro h lam
    have h1 := h lam
    rw [rank_fromRows_eq_rank_add_mul (P := Matrix.fromRows CA C) (X := lam • L - LA) N hN] at h1
    rw [rank_fromRows_eq_rank_add_mul (P := Matrix.fromRows CA C) (X := L) N hN] at h1
    rw [hsub lam] at h1
    show (lam • (L * N) - LA * N).rank = (L * N).rank
    omega
  · intro h lam
    rw [rank_fromRows_eq_rank_add_mul (P := Matrix.fromRows CA C) (X := lam • L - LA) N hN]
    rw [rank_fromRows_eq_rank_add_mul (P := Matrix.fromRows CA C) (X := L) N hN]
    rw [hsub lam]
    rw [h lam]

/-- 取负不改变秩。 -/
theorem rank_neg_eq {q k : Type*} [Fintype q] [Fintype k] (M : Matrix q k K) :
    (-M).rank = M.rank := by
  have h : (-M) = (-1 : K) • M := by simp
  rw [h, Matrix.rank_smul_of_mem_nonZeroDivisors M
    ((mem_nonZeroDivisors_iff_ne_zero).mpr (by norm_num))]

/-- 常秩铅笔在 `λ = 0` 处给出 `rank H_A = rank H`。 -/
theorem rank_eq_of_compressedSpectral {q k : Type*} [Fintype q] [Fintype k]
    (H HA : Matrix q k K) (h : compressedSpectral H HA) : HA.rank = H.rank := by
  have h0 := h 0
  have hneg : (0 : K) • H - HA = -HA := by simp
  rw [hneg] at h0
  rw [← rank_neg_eq HA]
  exact h0

/-- **Claim 2(iv)**：`rawSpectral` 给出 `rank H_A = rank H`。 -/
theorem rank_HA_eq_rank_H_of_rawSpectral {p q n k : Type*}
    [Fintype p] [Fintype q] [Fintype n] [Fintype k]
    (C CA : Matrix p n K) (L LA : Matrix q n K) (N : Matrix n k K)
    (hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker)
    (h : rawSpectral C CA L LA) :
    (LA * N).rank = (L * N).rank :=
  rank_eq_of_compressedSpectral (L * N) (LA * N) ((rawSpectral_iff_compressed C CA L LA N hN).mp h)

/-- 常数秩的两种说法等价。 -/
theorem hasConstantRank_iff_rankIndependent {q k : Type*} [Fintype q] [Fintype k]
    (H HA : Matrix q k K) :
    HasConstantRank H HA ↔ RankIndependentOfScalar H HA := by
  constructor
  · rintro ⟨r, hr⟩ z w
    rw [hr z, hr w]
  · intro h
    exact ⟨(0 : K) • H - HA |>.rank, fun z => h z 0⟩

/-- 论文的谱条件是常数秩的特例。 -/
theorem spectralCondition_hasConstantRank {q k : Type*} [Fintype q] [Fintype k]
    (H HA : Matrix q k K) (h : SpectralCondition H HA) : HasConstantRank H HA :=
  ⟨H.rank, h⟩

end Q1.Foundations.CompressionCriterion
