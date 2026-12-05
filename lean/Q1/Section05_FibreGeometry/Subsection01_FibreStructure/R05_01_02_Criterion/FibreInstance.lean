import Mathlib
import Q1.Section05_FibreGeometry.Subsection01_FibreStructure.R05_01_01_FreeRowFibre.RowFibre
import Q1.Section05_FibreGeometry.Subsection01_FibreStructure.R05_01_01_FreeRowFibre.Fibre

/-!
05.01.02 Proposition 2 的纤维实例化：把 05.01.01 Proposition 1 的仿射集
`matrix_rowFibre_eq_coset` 与结论 44 的纤维参数化
`F_U = ∏ᵢ (T ∩ (U - (H_A^0)ᵢ))` 对接。

固定 `H = L₀ N`。Proposition 1 说可达的 `H_A` 是 `H_A^0 + T^q`，其中
`T = {z (A N) : z N = 0}`、`H_A^0 = L₀ (A N)`。本文件证明：再加上 (5a)
条件（每行落在 `U = row H`）后，可行集恰是
`H_A^0 + ∏ᵢ {Gᵢ ∈ T : Gᵢ + (H_A^0)ᵢ ∈ U}`，
即 05.01.02 中 `∃ G' ∈ F_U` 的参数化（论文中取 `H_A^0 = H Z''`，此时
`G'ᵢ ∈ T ∩ (U - Hᵢ Z'')`）。由此，纤维上"存在满足谱条件的点"与参数空间
`F_U` 上"存在使 `λH - H_A^0 - G'` 每点满秩的参数"是同一件事。

No `sorry`, no axioms beyond Lean's three standard ones.
-/

set_option maxHeartbeats 800000

namespace Q1.Section05_FibreGeometry.Subsection01_FibreStructure.Criterion

open Q1.Section05_FibreGeometry.Subsection01_FibreStructure.FreeRowFibre

variable {K : Type*} [Field K]

/-- 纤维方向 `T = {z (A N) : z N = 0}`（05.01.01 的 `T`），即可达集
`{L (A N) : L N = H}` 的仿射方向。 -/
def rowFibreDirection {n k : ℕ} (N : Matrix (Fin n) (Fin k) K)
    (A : Matrix (Fin n) (Fin n) K) : Submodule K (Fin k → K) :=
  (LinearMap.ker (Matrix.vecMulLinear N)).map (Matrix.vecMulLinear (A * N))

/-- `T` 的元素恰是 `z (A N)`，其中 `z N = 0`。 -/
theorem mem_rowFibreDirection {n k : ℕ} (N : Matrix (Fin n) (Fin k) K)
    (A : Matrix (Fin n) (Fin n) K) (x : Fin k → K) :
    x ∈ rowFibreDirection N A ↔
      ∃ z : Fin n → K, Matrix.vecMul z N = 0 ∧ Matrix.vecMul z (A * N) = x := by
  constructor
  · intro hx
    rw [rowFibreDirection, Submodule.mem_map] at hx
    obtain ⟨z, hz, hzx⟩ := hx
    exact ⟨z, by simpa [Matrix.vecMulLinear_apply] using hz,
      by simpa [Matrix.vecMulLinear_apply] using hzx⟩
  · rintro ⟨z, hz, hzx⟩
    rw [rowFibreDirection, Submodule.mem_map]
    exact ⟨z, by simpa [Matrix.vecMulLinear_apply] using hz,
      by simpa [Matrix.vecMulLinear_apply] using hzx⟩

/-- **Proposition 2 的纤维实例化（参数化对接）.** 固定 `H = L₀ N`，令
`U = row H`、`T = {z (A N) : z N = 0}`、`H_A^0 = L₀ (A N)`。则既可达
（`H_A = L (A N)`，`L N = H`）又满足 (5a)（每行落在 `U` 中）的 `H_A`
恰是 `H_A^0 + F_U`，其中
`F_U = ∏ᵢ {Gᵢ ∈ T : Gᵢ + (H_A^0)ᵢ ∈ U}`。

这正是 05.01.02 的 `∃ G' ∈ F_U` 参数化：论文取 `H_A^0 = H Z''`，此时
`G'ᵢ ∈ T ∩ (U - Hᵢ Z'')`，矩阵束为 `λH - H_A^0 - G'`。 -/
theorem matrix_rowFibre_eq_fibre_prod {n k q : ℕ}
    (N : Matrix (Fin n) (Fin k) K) (A : Matrix (Fin n) (Fin n) K)
    (H : Fin q → Fin k → K) (L0 : Fin q → Fin n → K)
    (hL0 : ∀ i, Matrix.vecMul (L0 i) N = H i) :
    {HA : Fin q → Fin k → K |
        (∃ L : Fin q → Fin n → K,
          (∀ i, Matrix.vecMul (L i) N = H i) ∧
            ∀ i, Matrix.vecMul (L i) (A * N) = HA i) ∧
        ∀ i, HA i ∈ Submodule.span K (Set.range H)}
      = {HA : Fin q → Fin k → K |
          ∃ G : Fin q → Fin k → K,
            (∀ i, G i ∈ fibre (rowFibreDirection N A)
              (Submodule.span K (Set.range H)) (Matrix.vecMul (L0 i) (A * N))) ∧
            ∀ i, HA i = Matrix.vecMul (L0 i) (A * N) + G i} := by
  ext HA
  constructor
  · rintro ⟨⟨L, hLN, hLA⟩, hU⟩
    -- 用Proposition 1 把 `H_A` 写成 `H_A^0 + Z (A N)`（`Z N = 0`）
    have hmem : HA ∈ {HA : Fin q → Fin k → K |
        ∃ L : Fin q → Fin n → K,
          (∀ i, Matrix.vecMul (L i) N = H i) ∧
            ∀ i, Matrix.vecMul (L i) (A * N) = HA i} := ⟨L, hLN, hLA⟩
    rw [matrix_rowFibre_eq_coset N A H L0 hL0] at hmem
    obtain ⟨Z, hZ, hHA⟩ := hmem
    refine ⟨fun i => Matrix.vecMul (Z i) (A * N), ?_, ?_⟩
    · intro i
      refine ⟨(mem_rowFibreDirection N A _).mpr ⟨Z i, hZ i, rfl⟩, ?_⟩
      rw [show Matrix.vecMul (Z i) (A * N) + Matrix.vecMul (L0 i) (A * N) = HA i by
        rw [hHA i, add_comm]]
      exact hU i
    · intro i
      exact hHA i
  · rintro ⟨G, hG, hHA⟩
    -- `G i ∈ T` 给出 `Z` 使 `Z N = 0` 且 `Z (A N) = G i`
    choose Z hZN hZG using fun i =>
      (mem_rowFibreDirection N A (G i)).mp (hG i).1
    have hmem : (fun i => Matrix.vecMul (L0 i) (A * N) + G i) ∈
        {HA : Fin q → Fin k → K |
          ∃ L : Fin q → Fin n → K,
            (∀ i, Matrix.vecMul (L i) N = H i) ∧
              ∀ i, Matrix.vecMul (L i) (A * N) = HA i} := by
      rw [matrix_rowFibre_eq_coset N A H L0 hL0]
      exact ⟨Z, hZN, fun i => by rw [hZG i]⟩
    obtain ⟨L, hLN, hLA⟩ := hmem
    refine ⟨⟨L, hLN, ?_⟩, ?_⟩
    · intro i
      rw [hLA i, hHA i]
    · intro i
      rw [hHA i]
      simpa [add_comm] using (hG i).2

/-- 矩阵束 `λH - H_A`。 -/
def pencil {q k : ℕ} (H HA : Fin q → Fin k → K) (lam : K) :
    Matrix (Fin q) (Fin k) K :=
  fun i j => lam * H i j - HA i j

/-- 纤维参数化把矩阵束写成"基点矩阵束减去参数"：
`λH - (H_A^0 + G) = (λH - H_A^0) - G`。 -/
theorem pencil_add_param {q k : ℕ} (H HA0 G : Fin q → Fin k → K) (lam : K) :
    pencil H (fun i => HA0 i + G i) lam
      = fun i j => pencil H HA0 lam i j - G i j := by
  funext i j
  simp [pencil]
  ring

/-- **Proposition 2 的纤维实例化（存在性形式）.** 在纤维上存在满足谱条件
`rank (λH - H_A) = d` 的点，当且仅当在参数空间
`F_U = ∏ᵢ {Gᵢ ∈ T : Gᵢ + (H_A^0)ᵢ ∈ U}` 中存在参数 `G`，使
`rank (λH - H_A^0 - G) = d` 对每个 `λ` 成立。这是把 05.01.02 Proposition 2 的
存在性部分从 `H_A` 搬到参数 `G' ∈ F_U` 的入口；gcd 判据本身由
`Criterion.le_rank_map_of_isUnit_gcd_minor` 等定理负责。 -/
theorem exists_fibre_iff_exists_param {n k q d : ℕ}
    (N : Matrix (Fin n) (Fin k) K) (A : Matrix (Fin n) (Fin n) K)
    (H : Fin q → Fin k → K) (L0 : Fin q → Fin n → K)
    (hL0 : ∀ i, Matrix.vecMul (L0 i) N = H i) :
    (∃ HA : Fin q → Fin k → K,
        HA ∈ {HA : Fin q → Fin k → K |
          (∃ L : Fin q → Fin n → K,
            (∀ i, Matrix.vecMul (L i) N = H i) ∧
              ∀ i, Matrix.vecMul (L i) (A * N) = HA i) ∧
          ∀ i, HA i ∈ Submodule.span K (Set.range H)} ∧
        ∀ lam : K, (pencil H HA lam).rank = d)
      ↔ (∃ G : Fin q → Fin k → K,
          (∀ i, G i ∈ fibre (rowFibreDirection N A)
            (Submodule.span K (Set.range H)) (Matrix.vecMul (L0 i) (A * N))) ∧
          ∀ lam : K,
            Matrix.rank (fun i j =>
              pencil H (fun i => Matrix.vecMul (L0 i) (A * N)) lam i j - G i j) = d) := by
  constructor
  · rintro ⟨HA, hS, hP⟩
    rw [matrix_rowFibre_eq_fibre_prod N A H L0 hL0] at hS
    obtain ⟨G, hG, hHA⟩ := hS
    have hHA' : HA = fun i => Matrix.vecMul (L0 i) (A * N) + G i := funext hHA
    refine ⟨G, hG, ?_⟩
    intro lam
    rw [← pencil_add_param, ← hHA']
    exact hP lam
  · rintro ⟨G, hG, hP⟩
    refine ⟨fun i => Matrix.vecMul (L0 i) (A * N) + G i, ?_, ?_⟩
    · rw [matrix_rowFibre_eq_fibre_prod N A H L0 hL0]
      exact ⟨G, hG, fun i => rfl⟩
    · intro lam
      rw [pencil_add_param]
      exact hP lam

end Q1.Section05_FibreGeometry.Subsection01_FibreStructure.Criterion
