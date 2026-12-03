import Q1.Section00_EquivalentReformulation.Subsection03_Projections.R00_03_01_RowSpaceForm.ProjectionComplex
import Q1.Section00_EquivalentReformulation.Subsection03_Projections.R00_03_02_StructureBound.Bound

namespace Q1.Section00_EquivalentReformulation.Subsection03_Projections.StructureBound
open Module LinearMap
open Q1.Tools
open Q1.Section00_EquivalentReformulation.Subsection03_Projections.RowSpaceForm

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

/-- 实子空间 `W` 的复化，作为 `Fℂ × Fℂ` 的标准直积子空间。 -/
def pairComplex (W : Submodule ℝ (F × F)) :
    @Submodule ℂ (Complexification F × Complexification F) _ _ Prod.instModule :=
  @Submodule.map ℂ ℂ (Complexification (F × F))
    (Complexification F × Complexification F) _ _ _ _
    (Complexification.instModuleComplexProd) Prod.instModule
    (RingHom.id ℂ) _ (complexifyProdLinear (E := F) (F := F))
    (Q1.Tools.Complexification.complexifySubmodule W)

/-- 成员刻画：实部、虚部分别属于 `W`。 -/
theorem mem_pairComplex (W : Submodule ℝ (F × F))
    (p : Complexification F × Complexification F) :
    p ∈ pairComplex W ↔ (p.1.1, p.2.1) ∈ W ∧ (p.1.2, p.2.2) ∈ W := by
  constructor
  · intro hp
    simp only [pairComplex, Submodule.mem_map] at hp
    obtain ⟨r, hr, rfl⟩ := hp
    exact hr
  · intro hp
    simp only [pairComplex, Submodule.mem_map]
    exact ⟨((p.1.1, p.2.1), (p.1.2, p.2.2)), hp, rfl⟩

end Q1.Section00_EquivalentReformulation.Subsection03_Projections.StructureBound
