import Q1.Section05_FibreGeometry.Subsection01_FibreStructure.R05_01_02_Criterion.RatSize

/-!
`Q1/Section05_FibreGeometry/Subsection01_FibreStructure/R05_01_02_Criterion/WitnessBitLength.lean`

结论 48 的位长部分：见证矩阵 `b + ∑ m_r c_r` 的逐元素位长界。
-/

namespace Q1.Section05_FibreGeometry.Subsection01_FibreStructure.Criterion

/-- **见证矩阵的逐元素位长界.** 设输入 `b,c` 的元素位长 `≤ L`，参数点
`m` 的坐标 `≤ δ`。则仿射见证 `b + ∑ m_r c_r` 的每个元素位长被
`L + (card σ * (L + δ.size + 3) + 2 * card σ + 1) + 2` 控制。 -/
theorem witness_entry_ratSize_le {σ : Type*} [Fintype σ]
    (b : ℚ) (c : σ → ℚ) (m : σ → ℕ) {δ L : ℕ}
    (hb : ratSize b ≤ L) (hc : ∀ r, ratSize (c r) ≤ L) (hm : ∀ r, m r ≤ δ) :
    ratSize (b + ∑ r, (m r : ℚ) * c r) ≤
      L + (Fintype.card σ * (L + δ.size + 3) + 2 * Fintype.card σ + 1) + 2 :=
  ratSize_affine_le b c m hb hc hm

end Q1.Section05_FibreGeometry.Subsection01_FibreStructure.Criterion
