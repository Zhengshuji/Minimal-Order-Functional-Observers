import Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.R03_01_04_CauchyBinet.Auxiliary
import Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.R03_01_04_CauchyBinet.CauchyBinet
import Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.R03_01_04_CauchyBinet.Kernel

/-!
02.02.03 结论 17 的单块行列式恒等式：`det(Bᵀ A B) = det B * det A * det B`。
这是把 `P = Q B` 的 Gram 核化为 `det(BBᵀ) * K_Q` 的代数基础。
-/

open Matrix Polynomial

set_option linter.style.haveILetI false

namespace Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.CauchyBinet.GramKernel

variable {K : Type*} [Field K]

/-- 结论 17 的单块恒等式。 -/
theorem det_transpose_mul_mul {ω : ℕ} (B A : Matrix (Fin ω) (Fin ω) K) :
    (Bᵀ * A * B).det = B.det * A.det * B.det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]


/-- 结论 17 的 Cauchy–Binet 求和：`det(B Bᵀ) = ∑_J det(B_J)^2`。 -/
theorem det_mul_transpose_eq_sum_det_sq {ω k : ℕ} (B : Matrix (Fin ω) (Fin k) K) :
    (B * Bᵀ).det
      = ∑ J : Set.powersetCard (Fin k) ω,
          ((B.submatrix id (colEmb J)).det) ^ 2 := by
  rw [Matrix.det_mul_transpose_eq_sum_det_submatrix]
  apply Finset.sum_congr rfl
  intro J _
  simp [colEmb]
  ring

/-- `colEmb` 在 `Fin ω` 的唯一 `ω` 元列集上就是恒等嵌入。 -/
theorem colEmb_univ {ω : ℕ} (J : Set.powersetCard (Fin ω) ω) :
    colEmb J = OrderEmbedding.id (Fin ω) := by
  have hJ : (J : Finset (Fin ω)) = Finset.univ := by
    rw [← Finset.card_eq_iff_eq_univ]
    simp
  have hJ' : J = ⟨Finset.univ, by simp⟩ := Subtype.ext hJ
  rw [hJ']
  funext x
  exact DFunLike.congr_fun (Finset.orderEmbOfFin_unique' (s := (Finset.univ : Finset (Fin ω)))
    (h := by simp) (f := OrderEmbedding.id (Fin ω)) (by intro x; simp)).symm x

/-- 列数恰为 `ω` 时，Gram 核就是单个行列式。 -/
theorem gramKernelEval_self {q ω : ℕ} (Q : Matrix (Fin q) (Fin ω) K[X])
    (lam mu : K) :
    gramKernelEval ω Q lam mu
      = ((Q.map (Polynomial.eval lam))ᵀ *
          (Q.map (Polynomial.eval mu))).det := by
  classical
  haveI : Unique (Set.powersetCard (Fin ω) ω) :=
    { default := ⟨Finset.univ, by simp⟩
      uniq := fun J => Subtype.ext (by
        rw [← Finset.card_eq_iff_eq_univ]
        simp) }
  unfold gramKernelEval
  rw [Fintype.sum_unique]
  simp [selectedCols, colEmb_univ, OrderEmbedding.coe_id]

/-- 从 `Q * B.map C` 中抽出列集 `J` 的列，等于 `Q` 乘以从 `B` 中抽出的列。 -/
theorem selectedCols_mul_map_C {q ω k : ℕ}
    (Q : Matrix (Fin q) (Fin ω) K[X]) (B : Matrix (Fin ω) (Fin k) K)
    (J : Set.powersetCard (Fin k) ω) :
    selectedCols (Q * B.map Polynomial.C) J
      = Q * (B.submatrix id (colEmb J)).map Polynomial.C := by
  rw [selectedCols,
    Matrix.submatrix_mul _ _ id id (colEmb J) Function.bijective_id,
    Matrix.submatrix_id_id, Matrix.submatrix_map]

/-- 抽出的列在 `lam` 处求值后，等于 `Q(lam)` 乘以抽出的 `B` 的列。 -/
theorem selectedCols_mul_map_C_eval {q ω k : ℕ}
    (Q : Matrix (Fin q) (Fin ω) K[X]) (B : Matrix (Fin ω) (Fin k) K)
    (J : Set.powersetCard (Fin k) ω) (lam : K) :
    ((selectedCols (Q * B.map Polynomial.C) J).map (Polynomial.eval lam))
      = Q.map (Polynomial.eval lam) * B.submatrix id (colEmb J) := by
  rw [selectedCols]
  ext i j
  simp [Matrix.mul_apply, Matrix.map_apply, Polynomial.eval_finsetSum,
    Polynomial.eval_mul]

/-- 单个 `ω × ω` 方块的行列式因子：把两侧共同的因子 `B` 提出来。 -/
theorem det_gram_factor {q ω : ℕ}
    (B : Matrix (Fin ω) (Fin ω) K) (A₁ A₂ : Matrix (Fin q) (Fin ω) K) :
    ((A₁ * B)ᵀ * (A₂ * B)).det = B.det ^ 2 * (A₁ᵀ * A₂).det := by
  have hmat : (A₁ * B)ᵀ * (A₂ * B) = Bᵀ * (A₁ᵀ * A₂) * B := by
    rw [Matrix.transpose_mul]
    calc (Bᵀ * A₁ᵀ) * (A₂ * B)
        = Bᵀ * (A₁ᵀ * (A₂ * B)) := Matrix.mul_assoc _ _ _
      _ = Bᵀ * ((A₁ᵀ * A₂) * B) := by
            rw [← Matrix.mul_assoc A₁ᵀ A₂ B]
      _ = (Bᵀ * (A₁ᵀ * A₂)) * B := (Matrix.mul_assoc _ _ _).symm
  rw [hmat, det_transpose_mul_mul]
  ring

/-- **结论 17**（因子形式）：若 `P = Q * B`，则
`K_P(λ,μ) = det(B Bᵀ) * K_Q(λ,μ)`。 -/
theorem gramKernel_factor {q ω k : ℕ}
    (Q : Matrix (Fin q) (Fin ω) K[X]) (B : Matrix (Fin ω) (Fin k) K)
    (lam mu : K) :
    gramKernelEval ω (Q * B.map Polynomial.C) lam mu
      = (B * Bᵀ).det * gramKernelEval ω Q lam mu := by
  classical
  have hterm : ∀ J : Set.powersetCard (Fin k) ω,
      (((selectedCols (Q * B.map Polynomial.C) J).map (Polynomial.eval lam))ᵀ *
        ((selectedCols (Q * B.map Polynomial.C) J).map (Polynomial.eval mu))).det
      = ((B.submatrix id (colEmb J)).det) ^ 2 *
          ((Q.map (Polynomial.eval lam))ᵀ *
            (Q.map (Polynomial.eval mu))).det := by
    intro J
    rw [selectedCols_mul_map_C_eval, selectedCols_mul_map_C_eval]
    exact det_gram_factor (B.submatrix id (colEmb J))
      (Q.map (Polynomial.eval lam)) (Q.map (Polynomial.eval mu))
  have hQ : gramKernelEval ω Q lam mu
      = ((Q.map (Polynomial.eval lam))ᵀ *
          (Q.map (Polynomial.eval mu))).det :=
    gramKernelEval_self Q lam mu
  calc gramKernelEval ω (Q * B.map Polynomial.C) lam mu
      = ∑ J : Set.powersetCard (Fin k) ω,
          ((B.submatrix id (colEmb J)).det) ^ 2 *
            ((Q.map (Polynomial.eval lam))ᵀ *
              (Q.map (Polynomial.eval mu))).det := by
        unfold gramKernelEval
        exact Finset.sum_congr rfl fun J _ => hterm J
    _ = (∑ J : Set.powersetCard (Fin k) ω,
          ((B.submatrix id (colEmb J)).det) ^ 2) *
            ((Q.map (Polynomial.eval lam))ᵀ *
              (Q.map (Polynomial.eval mu))).det := by
        rw [Finset.sum_mul]
    _ = (B * Bᵀ).det *
          ((Q.map (Polynomial.eval lam))ᵀ *
            (Q.map (Polynomial.eval mu))).det := by
        rw [det_mul_transpose_eq_sum_det_sq B]
    _ = (B * Bᵀ).det * gramKernelEval ω Q lam mu := by
        rw [hQ]

end Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.CauchyBinet.GramKernel
