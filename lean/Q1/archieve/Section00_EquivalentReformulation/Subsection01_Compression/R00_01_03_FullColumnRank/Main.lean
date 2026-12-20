/-
R00.01.03：全列秩压缩与 Q 的构造

把压缩矩阵束 `P(lam) = lam • H - H_A` 经秩分解 `H = X * B` 写成 `P = Q * B`，
其中 `Q(lam) = lam • X - G`、`G = F * X`、`H_A = F * H`。
-/
import Q1.Section00_EquivalentReformulation.Subsection01_Compression.R00_01_02_CompressionCriterion.Main
import Mathlib.LinearAlgebra.Matrix.Rank

namespace Q1.Section00_EquivalentReformulation.Subsection01_Compression.FullColumnRank

variable {K : Type*} [Field K]

/-- Claim 1：`(5a)` 的坐标形式。`H = X * B` 时，
`∃ F, HA = F * H` 与 `∃ G, HA = G * B` 等价（`XL` 为 `X` 的左逆）。 -/
theorem exists_factor_iff_exists_factor_mul {q k ω : ℕ} (X : Matrix (Fin q) (Fin ω) K)
    (B : Matrix (Fin ω) (Fin k) K) (H HA : Matrix (Fin q) (Fin k) K) (hH : H = X * B)
    (XL : Matrix (Fin ω) (Fin q) K) (hXL : XL * X = 1) :
    (∃ F : Matrix (Fin q) (Fin q) K, HA = F * H) ↔
      (∃ G : Matrix (Fin q) (Fin ω) K, HA = G * B) := by
  constructor
  · rintro ⟨F, hF⟩
    exact ⟨F * X, by rw [hF, hH, Matrix.mul_assoc]⟩
  · rintro ⟨G, hG⟩
    refine ⟨G * XL, ?_⟩
    rw [hG, hH, ← Matrix.mul_assoc (G * XL) X B, Matrix.mul_assoc G XL X,
      hXL, Matrix.mul_one]

/-- Claim 2：`P(λ) = Q(λ) * B`。 -/
theorem pencil_eq_mul {q k ω : ℕ} (X : Matrix (Fin q) (Fin ω) K)
    (B : Matrix (Fin ω) (Fin k) K) (F : Matrix (Fin q) (Fin q) K) (lam : K) :
    lam • (X * B) - (F * X) * B = (lam • X - F * X) * B := by
  simp [Matrix.sub_mul, Matrix.smul_mul]

/-- Claim 2：`Q(lam) = (lam I - F) * X`。 -/
theorem pencilQ_eq {q ω : ℕ} (X : Matrix (Fin q) (Fin ω) K)
    (F : Matrix (Fin q) (Fin q) K) (lam : K) :
    lam • X - F * X = (lam • (1 : Matrix (Fin q) (Fin q) K) - F) * X := by
  simp [Matrix.sub_mul, Matrix.smul_mul]

/-- Claim 3：`rank (M * B) = rank M`（`B` 有右逆 `C`）。 -/
theorem rank_mul_eq_of_mul_eq_one {m n p : ℕ} (M : Matrix (Fin m) (Fin n) K)
    (B : Matrix (Fin n) (Fin p) K) (C : Matrix (Fin p) (Fin n) K) (h : B * C = 1) :
    (M * B).rank = M.rank := by
  have h1 : M * B * C = M := by rw [Matrix.mul_assoc, h, Matrix.mul_one]
  refine le_antisymm (Matrix.rank_mul_le_left M B) ?_
  calc M.rank = (M * B * C).rank := by rw [h1]
    _ ≤ (M * B).rank := Matrix.rank_mul_le_left (M * B) C

/-- Claim 3：`rank P(λ) = rank Q(λ)`。 -/
theorem rank_pencil_eq_rank_pencilQ {q k ω : ℕ} (X : Matrix (Fin q) (Fin ω) K)
    (B : Matrix (Fin ω) (Fin k) K) (F : Matrix (Fin q) (Fin q) K)
    (C : Matrix (Fin k) (Fin ω) K) (h : B * C = 1) (lam : K) :
    (lam • (X * B) - (F * X) * B).rank = (lam • X - F * X).rank := by
  rw [pencil_eq_mul]
  exact rank_mul_eq_of_mul_eq_one _ B C h

/-- Claim 4 / Proposition 3：`(5b)` 对 `P` 与对 `Q` 等价。 -/
theorem spectral_iff_rank_pencilQ {q k ω : ℕ} (X : Matrix (Fin q) (Fin ω) K)
    (B : Matrix (Fin ω) (Fin k) K) (F : Matrix (Fin q) (Fin q) K)
    (C : Matrix (Fin k) (Fin ω) K) (h : B * C = 1) :
    (∀ lam : K, (lam • (X * B) - (F * X) * B).rank = ω) ↔
      (∀ lam : K, (lam • X - F * X).rank = ω) := by
  refine forall_congr' (fun lam => ?_)
  rw [rank_pencil_eq_rank_pencilQ X B F C h lam]

end Q1.Section00_EquivalentReformulation.Subsection01_Compression.FullColumnRank
