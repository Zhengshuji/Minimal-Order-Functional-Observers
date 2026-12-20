import Q1.Section00_EquivalentReformulation.Subsection03_Projections.R00_03_01_RowSpaceForm.ProjectionComplex
import Q1.Section00_EquivalentReformulation.Subsection03_Projections.R00_03_02_StructureBound.Structure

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




/-- `pairComplex W` 与 `complexifySubmodule W` 的复线性等价（重排坐标）。 -/
noncomputable def pairComplexEquiv (W : Submodule ℝ (F × F)) :
    ↥(pairComplex W) ≃ₗ[ℂ] ↥(Q1.Tools.Complexification.complexifySubmodule W) where
  toFun p :=
    ⟨((p.val.1.1, p.val.2.1), (p.val.1.2, p.val.2.2)),
      (mem_pairComplex W p.val).mp p.property⟩
  invFun q :=
    ⟨((q.val.1.1, q.val.2.1), (q.val.1.2, q.val.2.2)),
      (mem_pairComplex W _).mpr ⟨q.property.1, q.property.2⟩⟩
  left_inv p := by
    ext <;> rfl
  right_inv q := by
    ext <;> rfl
  map_add' p q := by
    ext <;> rfl
  map_smul' c p := by
    ext <;> rfl

/-- 复化重排保持复维数。 -/
theorem finrank_pairComplex [FiniteDimensional ℝ F]
    (W : Submodule ℝ (F × F)) :
    Module.finrank ℂ ↥(pairComplex W) = Module.finrank ℝ ↥W := by
  rw [(pairComplexEquiv W).finrank_eq]
  exact Q1.Tools.Complexification.finrank_complexifySubmodule W


/-- **实数据/复谱结构界**。 -/
theorem real_structure_bound [FiniteDimensional ℝ F] {W : Submodule ℝ (F × F)}
    (hle : pi2 (K := ℝ) W ≤ pi1 (K := ℝ) W)
    (hω : 0 < Module.finrank ℝ ↥(pi1 (K := ℝ) W))
    (hspec : ∀ z : ℂ,
      Module.finrank ℂ ↥(piLam (K := ℂ) z (pairComplex W))
        = Module.finrank ℂ ↥(pi1 (K := ℂ) (pairComplex W))) :
    Module.finrank ℝ ↥(pi1 (K := ℝ) W) + 1 ≤ Module.finrank ℝ ↥W ∧
      Module.finrank ℝ ↥W ≤ 2 * Module.finrank ℝ ↥(pi1 (K := ℝ) W) := by
  haveI : FiniteDimensional ℂ (Complexification F) :=
    Module.Finite.of_restrictScalars_finite ℝ ℂ (Complexification F)
  have hleC : pi2 (K := ℂ) (pairComplex W) ≤ pi1 (K := ℂ) (pairComplex W) := by
    rw [pi2_pairComplex, pi1_pairComplex]
    exact complexifySubmodule_mono hle
  have hωC : 0 < Module.finrank ℂ ↥(pi1 (K := ℂ) (pairComplex W)) := by
    rw [pi1_pairComplex, Q1.Tools.Complexification.finrank_complexifySubmodule]
    exact hω
  have hb := structure_bound (K := ℂ) (F := Complexification F) hleC hωC hspec
  have hdim1 : Module.finrank ℂ ↥(pi1 (K := ℂ) (pairComplex W))
      = Module.finrank ℝ ↥(pi1 (K := ℝ) W) := by
    rw [pi1_pairComplex, Q1.Tools.Complexification.finrank_complexifySubmodule]
  have hdimW : Module.finrank ℂ ↥(pairComplex W) = Module.finrank ℝ ↥W :=
    finrank_pairComplex W
  constructor
  · calc Module.finrank ℝ ↥(pi1 (K := ℝ) W) + 1
        = Module.finrank ℂ ↥(pi1 (K := ℂ) (pairComplex W)) + 1 := by rw [hdim1]
      _ ≤ Module.finrank ℂ ↥(pairComplex W) := hb.1
      _ = Module.finrank ℝ ↥W := hdimW
  · calc Module.finrank ℝ ↥W
        = Module.finrank ℂ ↥(pairComplex W) := hdimW.symm
      _ ≤ 2 * Module.finrank ℂ ↥(pi1 (K := ℂ) (pairComplex W)) := hb.2
      _ = 2 * Module.finrank ℝ ↥(pi1 (K := ℝ) W) := by rw [hdim1]

end Q1.Section00_EquivalentReformulation.Subsection03_Projections.StructureBound
