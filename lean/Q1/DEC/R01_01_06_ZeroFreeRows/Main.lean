import Q1.DEC.R01_01_06_ZeroFreeRows.MinorRank

/-!
`Q1/DEC/R01_01_06_ZeroFreeRows/Main.lean`

01.01.06 结论 24 的前两条等价（(i) ⇔ (ii)）：
铅笔 `Q(λ)=λX−G` 在每点秩为 `ω`，当且仅当其极大子式没有公共根。
-/

open Matrix Polynomial
open scoped BigOperators

namespace Q1.DEC.ZeroFreeRows

variable {K : Type*} [Field K]

/-- 铅笔 `λ X - G` 作为多项式矩阵。 -/
noncomputable def pencil {q ω : ℕ} (X G : Matrix (Fin q) (Fin ω) K) :
    Matrix (Fin q) (Fin ω) K[X] :=
  fun i j => Polynomial.C (X i j) * Polynomial.X - Polynomial.C (G i j)

/-- 在 `z` 处求值给出 `z • X - G`。 -/
theorem pencil_map_eval {q ω : ℕ} (X G : Matrix (Fin q) (Fin ω) K) (z : K) :
    (pencil X G).map (Polynomial.eval z) = z • X - G := by
  ext i j
  simp only [pencil, Matrix.map_apply, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- 方阵的秩为 `ω` 当且仅当存在非零 `ω × ω` 子式。 -/
theorem rank_eq_iff_minor {q ω : ℕ} (M : Matrix (Fin q) (Fin ω) K) :
    M.rank = ω ↔ ∃ (ρ : Fin ω → Fin q) (κ : Fin ω → Fin ω),
      (M.submatrix ρ κ).det ≠ 0 := by
  have hle : M.rank ≤ ω := by
    simpa using Matrix.rank_le_card_width M
  exact rank_eq_iff_exists_det_submatrix_ne_zero M hle

/-- **结论 24，(i) ⇔ (ii)**：`∀ z, rank(λX−G)=ω` 当且仅当极大子式没有公共根。 -/
theorem spectral_iff_minors {q ω : ℕ} (X G : Matrix (Fin q) (Fin ω) K) :
    (∀ z : K, (z • X - G).rank = ω) ↔
      ∀ z : K, ∃ (ρ : Fin ω → Fin q) (κ : Fin ω → Fin ω),
        (maximalMinor (pencil X G) ρ κ).eval z ≠ 0 := by
  constructor
  · intro h z
    obtain ⟨ρ, κ, hdet⟩ := (rank_eq_iff_minor (z • X - G)).mp (h z)
    refine ⟨ρ, κ, ?_⟩
    rw [eval_maximalMinor, pencil_map_eval]
    exact hdet
  · intro h z
    obtain ⟨ρ, κ, hdet⟩ := h z
    have h' : (maximalMinor (pencil X G) ρ κ).eval z ≠ 0 := hdet
    rw [eval_maximalMinor, pencil_map_eval] at h'
    exact (rank_eq_iff_minor (z • X - G)).mpr ⟨ρ, κ, h'⟩

end Q1.DEC.ZeroFreeRows
