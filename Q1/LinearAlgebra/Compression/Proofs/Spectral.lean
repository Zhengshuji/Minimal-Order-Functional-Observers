import Architect
import Q1.LinearAlgebra.Compression.Statements
import Q1.LinearAlgebra.Compression.Internal.Criterion

/-! 02.01.01 §3.6–3.7 谱判据的逐点秩形式与压缩块秩相等。 -/

namespace Q1.LinearAlgebra.Compression

open Matrix

variable {K : Type*} [Field K]

/-- 一般域形式的 `(5b)` 逐点秩判据。 -/
theorem rawSpectral_iff_pointwiseRank_general {K : Type*} [Field K] {p q n k : Type*}
    [Fintype p] [Fintype q] [Fintype n] [Fintype k]
    (C CA : Matrix p n K) (L LA : Matrix q n K) (N : Matrix n k K)
    (hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker) :
    rawSpectral C CA L LA ↔
      ∀ lam : K, (pencil (L * N) (LA * N) lam).rank = (L * N).rank := by
  have hsub : ∀ lam : K, (lam • L - LA) * N = lam • (L * N) - LA * N := by
    intro lam
    simp [Matrix.sub_mul, Matrix.smul_mul]
  constructor
  · intro h lam
    have h1 := h lam
    rw [rank_fromRows_eq_rank_add_mul (P := Matrix.fromRows CA C) (X := lam • L - LA) N hN] at h1
    rw [rank_fromRows_eq_rank_add_mul (P := Matrix.fromRows CA C) (X := L) N hN] at h1
    rw [hsub lam] at h1
    simpa [pencil] using h1
  · intro h lam
    rw [rank_fromRows_eq_rank_add_mul (P := Matrix.fromRows CA C) (X := lam • L - LA) N hN]
    rw [rank_fromRows_eq_rank_add_mul (P := Matrix.fromRows CA C) (X := L) N hN]
    rw [hsub lam]
    have := h lam
    simpa [pencil] using this

/-- 取负不改变秩。 -/
theorem rank_neg_eq {q k : Type*} [Fintype q] [Fintype k] (M : Matrix q k K) :
    (-M).rank = M.rank := by
  have h : (-M) = (-1 : K) • M := by simp
  rw [h, Matrix.rank_smul_of_mem_nonZeroDivisors M
    ((mem_nonZeroDivisors_iff_ne_zero).mpr (by norm_num))]

/-- 一般域形式的秩相等推论。 -/
theorem rank_HA_eq_rank_H_of_rawSpectral_general {K : Type*} [Field K]
    {p q n k : Type*}
    [Fintype p] [Fintype q] [Fintype n] [Fintype k]
    (C CA : Matrix p n K) (L LA : Matrix q n K) (N : Matrix n k K)
    (hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker)
    (h : rawSpectral C CA L LA) :
    (LA * N).rank = (L * N).rank := by
  have h0 := (rawSpectral_iff_pointwiseRank_general C CA L LA N hN).mp h 0
  have hneg : pencil (L * N) (LA * N) 0 = -(LA * N) := by simp [pencil]
  rw [hneg, rank_neg_eq] at h0
  exact h0

/-- 02.01.01.6：`(5b)` 等价于对全部频率的逐点秩条件（复域）。 -/
@[blueprint "compression.spectral"
  (title := /-- 02.01.01 §3.6 逐点秩形式 -/)
  (statement := /-- 若 $N$ 的列张成 $\ker[CA;C]$，则 $(5b)$ 等价于：对每个 $\lambda\in\mathbb C$，$\operatorname{rank}(\lambda H-H_A)=\operatorname{rank}H$。 -/)
  (proof := /-- 逐频率对 $[\lambda L-LA;CA;C]$ 与 $[L;CA;C]$ 应用秩恒等式，消去公共块并化简 $(\lambda L-LA)N$。 -/)
  (hasProof := true) (latexEnv := "proposition")]
theorem rawSpectral_iff_pointwiseRank {p q n k : Type*}
    [Fintype p] [Fintype q] [Fintype n] [Fintype k]
    (C CA : Matrix p n ℂ) (L LA : Matrix q n ℂ) (N : Matrix n k ℂ)
    (hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker) :
    rawSpectral C CA L LA ↔
      ∀ lam : ℂ, (pencil (L * N) (LA * N) lam).rank = (L * N).rank :=
  rawSpectral_iff_pointwiseRank_general C CA L LA N hN

/-- 02.01.01.7：`(5b)` 给出 `rank H_A = rank H`（复域）。 -/
@[blueprint "compression.zero"
  (title := /-- 02.01.01 §3.7 秩相等 -/)
  (statement := /-- 若 $(5b)$ 成立，则 $\operatorname{rank}H_A=\operatorname{rank}H$。 -/)
  (proof := /-- 在逐点秩条件中取 $\lambda=0$，并使用取负不改变秩。 -/)
  (hasProof := true) (latexEnv := "corollary")]
theorem rank_HA_eq_rank_H_of_rawSpectral {p q n k : Type*}
    [Fintype p] [Fintype q] [Fintype n] [Fintype k]
    (C CA : Matrix p n ℂ) (L LA : Matrix q n ℂ) (N : Matrix n k ℂ)
    (hN : N.mulVecLin.range = (Matrix.fromRows CA C).mulVecLin.ker)
    (h : rawSpectral C CA L LA) :
    (LA * N).rank = (L * N).rank :=
  rank_HA_eq_rank_H_of_rawSpectral_general C CA L LA N hN h

example : rawSpectral_iff_pointwiseRank_statement := @rawSpectral_iff_pointwiseRank
example : rank_HA_eq_rank_H_of_rawSpectral_statement :=
  @rank_HA_eq_rank_H_of_rawSpectral

end Q1.LinearAlgebra.Compression
