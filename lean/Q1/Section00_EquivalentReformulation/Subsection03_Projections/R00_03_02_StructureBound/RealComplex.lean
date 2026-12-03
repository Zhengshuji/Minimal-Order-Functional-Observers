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


/-- 复化保持第一投影。 -/
theorem pi1_pairComplex (W : Submodule ℝ (F × F)) :
    pi1 (K := ℂ) (F := Complexification F) (G := Complexification F)
      (pairComplex W) =
    Q1.Tools.Complexification.complexifySubmodule (E := F)
      (pi1 (K := ℝ) (F := F) (G := F) W) := by
  ext p
  change p ∈ pi1 (K := ℂ) (F := Complexification F) (G := Complexification F)
      (pairComplex W) ↔
    (p.1 ∈ pi1 (K := ℝ) (F := F) (G := F) W ∧
     p.2 ∈ pi1 (K := ℝ) (F := F) (G := F) W)
  constructor
  · intro hp
    simp only [pi1, Submodule.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    have hq' := (mem_pairComplex W q).mp hq
    constructor
    · exact Submodule.mem_map.mpr ⟨(q.1.1, q.2.1), hq'.1, rfl⟩
    · exact Submodule.mem_map.mpr ⟨(q.1.2, q.2.2), hq'.2, rfl⟩
  · rintro ⟨hp1, hp2⟩
    simp only [pi1, Submodule.mem_map] at hp1 hp2
    obtain ⟨x, hx, hxp⟩ := hp1
    obtain ⟨y, hy, hyp⟩ := hp2
    simp only [pi1, Submodule.mem_map]
    refine ⟨((x.1, y.1), (x.2, y.2)), ?_, ?_⟩
    · exact (mem_pairComplex W _).mpr ⟨hx, hy⟩
    · exact Prod.ext hxp hyp

/-- 复化保持第二投影。 -/
theorem pi2_pairComplex (W : Submodule ℝ (F × F)) :
    pi2 (K := ℂ) (F := Complexification F) (G := Complexification F)
      (pairComplex W) =
    Q1.Tools.Complexification.complexifySubmodule (E := F)
      (pi2 (K := ℝ) (F := F) (G := F) W) := by
  ext p
  change p ∈ pi2 (K := ℂ) (F := Complexification F) (G := Complexification F)
      (pairComplex W) ↔
    (p.1 ∈ pi2 (K := ℝ) (F := F) (G := F) W ∧
     p.2 ∈ pi2 (K := ℝ) (F := F) (G := F) W)
  constructor
  · intro hp
    simp only [pi2, Submodule.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    have hq' := (mem_pairComplex W q).mp hq
    constructor
    · exact Submodule.mem_map.mpr ⟨(q.1.1, q.2.1), hq'.1, rfl⟩
    · exact Submodule.mem_map.mpr ⟨(q.1.2, q.2.2), hq'.2, rfl⟩
  · rintro ⟨hp1, hp2⟩
    simp only [pi2, Submodule.mem_map] at hp1 hp2
    obtain ⟨x, hx, hxp⟩ := hp1
    obtain ⟨y, hy, hyp⟩ := hp2
    simp only [pi2, Submodule.mem_map]
    refine ⟨((x.1, y.1), (x.2, y.2)), ?_, ?_⟩
    · exact (mem_pairComplex W _).mpr ⟨hx, hy⟩
    · exact Prod.ext hxp hyp



end Q1.Section00_EquivalentReformulation.Subsection03_Projections.StructureBound
