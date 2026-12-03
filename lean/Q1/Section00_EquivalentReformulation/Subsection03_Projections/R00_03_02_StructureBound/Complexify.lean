import Mathlib

/-!
00.03.02 复化桥接的第一块：实向量空间 `V` 复化后，
`dim_ℂ (ℂ ⊗_ℝ V) = dim_ℝ V`。这是 `dim_ℂ Wℂ = dim_ℝ W` 的顶层维数部分。
-/

open Module

namespace Q1.Section00_EquivalentReformulation.Subsection03_Projections.StructureBound

/-- 实向量空间复化后的维数不变。 -/
theorem finrank_complexify (V : Type*) [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] :
    Module.finrank ℂ (TensorProduct ℝ ℂ V) = Module.finrank ℝ V := by
  simpa using (Module.finrank_baseChange (R := ℂ) (S := ℝ) (M' := V))

/-- 子空间作为类型复化后的维数不变（`dim_ℂ Wℂ = dim_ℝ W` 的类型层版本）。 -/
theorem finrank_complexify_submodule (V : Type*) [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (W : Submodule ℝ V) :
    Module.finrank ℂ (TensorProduct ℝ ℂ W) = Module.finrank ℝ W :=
  finrank_complexify W

end Q1.Section00_EquivalentReformulation.Subsection03_Projections.StructureBound
