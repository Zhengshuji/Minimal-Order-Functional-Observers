import Architect
import Q1.LinearAlgebra.Compression.Statements
import Q1.LinearAlgebra.Compression.Internal.Lifting
import Q1.LinearAlgebra.Compression.Internal.RowSpace

/-! 02.01.01 §3.8–3.9 固定行相容时的提升。 -/

namespace Q1.LinearAlgebra.Compression

open Matrix
open Q1.LinearAlgebra.RowCore

/-- 02.01.01.9：自由行提升存在当且仅当自由行对落在 `row [N AN]` 中。 -/
@[blueprint "compression.lift"
  (title := /-- 02.01.01 §3.9 提升 -/)
  (statement := /-- 前 $r_0$ 行已由 $L_0$ 固定时，存在自由行块 $R$ 使 $H=LN,\ H_A=LAN$，当且仅当 $\operatorname{row}[H_f,H_{A,f}]\subseteq\operatorname{row}[N,AN]$。 -/)
  (proof := /-- 正向由 $[H_f,H_{A,f}]=R[N,AN]$；反向对行空间包含的每一行取左乘因子，合并成 $R$，固定行由前 $r_0$ 行条件给出。 -/)
  (hasProof := true) (latexEnv := "proposition")]
theorem lift_iff_rowSpace_pair {r0 r n k : ℕ}
    (L0 : Matrix (Fin r0) (Fin n) ℂ) (N : Matrix (Fin n) (Fin k) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) (Hf HAf : Matrix (Fin r) (Fin k) ℂ) :
    (∃ R : Matrix (Fin r) (Fin n) ℂ,
        (Matrix.fromRows L0 R) * N = Matrix.fromRows (L0 * N) Hf ∧
          (Matrix.fromRows L0 R) * A * N = Matrix.fromRows (L0 * A * N) HAf) ↔
      rowSpace (Matrix.fromCols Hf HAf) ≤ rowSpace (pairMatrix N A) := by
  constructor
  · rintro ⟨R, hRN, hRAN⟩
    have hRN' : R * N = Hf := by
      rw [Matrix.fromRows_mul] at hRN
      ext i j
      have h := congrFun (congrFun hRN (Sum.inr i)) j
      simpa using h
    have hRAN' : R * A * N = HAf := by
      have hmul : (Matrix.fromRows L0 R) * A * N =
          Matrix.fromRows ((L0 * A) * N) ((R * A) * N) := by
        rw [Matrix.fromRows_mul, Matrix.fromRows_mul]
      rw [hmul] at hRAN
      ext i j
      have h := congrFun (congrFun hRAN (Sum.inr i)) j
      simpa [Matrix.mul_assoc] using h
    have hR : R * Matrix.fromCols N (A * N) = Matrix.fromCols Hf HAf := by
      rw [Matrix.mul_fromCols]
      rw [show R * (A * N) = HAf by simpa [Matrix.mul_assoc] using hRAN', hRN']
    rw [show pairMatrix N A = Matrix.fromCols N (A * N) from rfl, ← hR]
    exact rowSpace_mul_le R (Matrix.fromCols N (A * N))
  · intro hpair
    have hpair' : rowSpace (Matrix.fromCols Hf HAf) ≤
        rowSpace (Matrix.fromCols N (A * N)) := by
      simpa [pairMatrix] using hpair
    obtain ⟨R, hR⟩ := exists_mul_eq_of_rowSpace_le
      (Matrix.fromCols N (A * N)) (Matrix.fromCols Hf HAf) hpair'
    have hcols : Matrix.fromCols (R * N) (R * (A * N)) = Matrix.fromCols Hf HAf := by
      rw [← Matrix.mul_fromCols, hR]
    have hRN : R * N = Hf := by
      have h := congrArg Matrix.toCols₁ hcols
      simpa using h
    have hRAN : R * A * N = HAf := by
      have h := congrArg Matrix.toCols₂ hcols
      simpa [Matrix.mul_assoc] using h
    refine ⟨R, ?_, ?_⟩
    · rw [Matrix.fromRows_mul, hRN]
    · rw [Matrix.fromRows_mul, Matrix.fromRows_mul, hRAN]

example : lift_iff_rowSpace_pair_statement := @lift_iff_rowSpace_pair

end Q1.LinearAlgebra.Compression
