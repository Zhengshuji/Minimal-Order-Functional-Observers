import Q1.Section05_FibreGeometry.Subsection01_FibreStructure.R05_01_02_Criterion.CriterionAssembly
import Q1.Section05_FibreGeometry.Subsection01_FibreStructure.R05_01_02_Criterion.RatSize

/-!
`Q1/Section05_FibreGeometry/Subsection01_FibreStructure/R05_01_02_Criterion/WitnessBitLength.lean`

结论 48 的位长部分：给定清分母恒等式时，有界有理见证及其逐元素位长界。
-/

namespace Q1.Section05_FibreGeometry.Subsection01_FibreStructure.Criterion

open MvPolynomial

/-- **见证矩阵的逐元素位长界.** 设输入 `b,c` 的元素位长 `≤ L`，参数点
`m` 的坐标 `≤ δ`。则仿射见证 `b + ∑ m_r c_r` 的每个元素位长被
`L + (card σ * (L + δ.size + 3) + 2 * card σ + 1) + 2` 控制。 -/
theorem witness_entry_ratSize_le {σ : Type*} [Fintype σ]
    (b : ℚ) (c : σ → ℚ) (m : σ → ℕ) {δ L : ℕ}
    (hb : ratSize b ≤ L) (hc : ∀ r, ratSize (c r) ≤ L) (hm : ∀ r, m r ≤ δ) :
    ratSize (b + ∑ r, (m r : ℚ) * c r) ≤
      L + (Fintype.card σ * (L + δ.size + 3) + 2 * Fintype.card σ + 1) + 2 :=
  ratSize_affine_le b c m hb hc hm

/-- **结论 48 的位长形式（ℚ 上，给定清分母恒等式）.** 设
`C D = ∑ 子式 * c'`、`D ≠ 0`，输入 `b,c` 的元素位长 `≤ L`。
则存在坐标 `≤ deg D` 的参数点，使特化矩阵束每点秩至少 `d`；且见证矩阵
`b + ∑ m_r c_r` 的每个元素位长被显式多项式控制。 -/
theorem exists_witness_bitlength_of_clear_identity {σ : Type*} [Fintype σ] {q k d : ℕ}
    (H b : Fin q → Fin k → ℚ) (c : σ → Fin q → Fin k → ℚ)
    (s : Finset ((Fin d → Fin q) × (Fin d → Fin k)))
    (D : MvPolynomial σ ℚ)
    (c' : (Fin d → Fin q) × (Fin d → Fin k) → Polynomial (MvPolynomial σ ℚ))
    (hD0 : D ≠ 0)
    (hclear : Polynomial.C D =
      ∑ p ∈ s, ((genericPencil (K := ℚ) H b c).submatrix p.1 p.2).det * c' p)
    {L : ℕ} (hb : ∀ i j, ratSize (b i j) ≤ L)
    (hc : ∀ r i j, ratSize (c r i j) ≤ L) :
    ∃ m : σ → ℕ, (∀ r, m r ≤ D.totalDegree) ∧
      (∀ lam : ℚ,
        d ≤ (pencil H (fun i j => b i j + ∑ r, (m r : ℚ) * c r i j) lam).rank) ∧
      (∀ i j, ratSize (b i j + ∑ r, (m r : ℚ) * c r i j) ≤
        L + (Fintype.card σ * (L + D.totalDegree.size + 3) + 2 * Fintype.card σ + 1) + 2) := by
  obtain ⟨m, hm, hrank⟩ :=
    exists_bounded_point_of_clear_identity (K := ℚ) H b c s D c' hD0 hclear
  exact ⟨m, hm, hrank,
    fun i j => witness_entry_ratSize_le (b i j) (fun r => c r i j) m (hb i j) (fun r => hc r i j) hm⟩

end Q1.Section05_FibreGeometry.Subsection01_FibreStructure.Criterion
