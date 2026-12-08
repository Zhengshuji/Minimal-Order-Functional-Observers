/-
R00.01.03：全列秩压缩与 Q 的构造

把压缩矩阵束 `P(lam) = lam • H - H_A` 经秩分解 `H = X * B` 写成 `P = Q * B`，
其中 `Q(lam) = lam • X - G`、`G = F * X`、`H_A = F * H`。
-/
import Q1.Section00_EquivalentReformulation.Subsection01_Compression.R00_01_02_CompressionCriterion.Main
import Mathlib.LinearAlgebra.Matrix.Rank

namespace Q1.Section00_EquivalentReformulation.Subsection01_Compression.FullColumnRank

variable {K : Type*} [Field K]

/-- Claim 1：`P(lam) = Q(lam) * B`。 -/
theorem pencil_eq_mul {q k ω : ℕ} (X : Matrix (Fin q) (Fin ω) K)
    (B : Matrix (Fin ω) (Fin k) K) (F : Matrix (Fin q) (Fin q) K) (lam : K) :
    lam • (X * B) - (F * X) * B = (lam • X - F * X) * B := by
  simp [Matrix.sub_mul, Matrix.smul_mul]

/-- Claim 1：`Q(lam) = (lam I - F) * X`。 -/
theorem pencilQ_eq {q ω : ℕ} (X : Matrix (Fin q) (Fin ω) K)
    (F : Matrix (Fin q) (Fin q) K) (lam : K) :
    lam • X - F * X = (lam • (1 : Matrix (Fin q) (Fin q) K) - F) * X := by
  simp [Matrix.sub_mul, Matrix.smul_mul]

/-- Claim 2：`rank (M * B) = rank M`（`B` 有右逆 `C`）。 -/
theorem rank_mul_eq_of_mul_eq_one {m n p : ℕ} (M : Matrix (Fin m) (Fin n) K)
    (B : Matrix (Fin n) (Fin p) K) (C : Matrix (Fin p) (Fin n) K) (h : B * C = 1) :
    (M * B).rank = M.rank := by
  have h1 : M * B * C = M := by rw [Matrix.mul_assoc, h, Matrix.mul_one]
  refine le_antisymm (Matrix.rank_mul_le_left M B) ?_
  calc M.rank = (M * B * C).rank := by rw [h1]
    _ ≤ (M * B).rank := Matrix.rank_mul_le_left (M * B) C

/-- Claim 2：`rank P(lam) = rank Q(lam)`。 -/
theorem rank_pencil_eq_rank_pencilQ {q k ω : ℕ} (X : Matrix (Fin q) (Fin ω) K)
    (B : Matrix (Fin ω) (Fin k) K) (F : Matrix (Fin q) (Fin q) K)
    (C : Matrix (Fin k) (Fin ω) K) (h : B * C = 1) (lam : K) :
    (lam • (X * B) - (F * X) * B).rank = (lam • X - F * X).rank := by
  rw [pencil_eq_mul]
  exact rank_mul_eq_of_mul_eq_one _ B C h

/-- Proposition 1：`(5b)` 对 `P` 与对 `Q` 等价。 -/
theorem spectral_iff_rank_pencilQ {q k ω : ℕ} (X : Matrix (Fin q) (Fin ω) K)
    (B : Matrix (Fin ω) (Fin k) K) (F : Matrix (Fin q) (Fin q) K)
    (C : Matrix (Fin k) (Fin ω) K) (h : B * C = 1) :
    (∀ lam : K, (lam • (X * B) - (F * X) * B).rank = ω) ↔
      (∀ lam : K, (lam • X - F * X).rank = ω) := by
  refine forall_congr' (fun lam => ?_)
  rw [rank_pencil_eq_rank_pencilQ X B F C h lam]

end Q1.Section00_EquivalentReformulation.Subsection01_Compression.FullColumnRank
