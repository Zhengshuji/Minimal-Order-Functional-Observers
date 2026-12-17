import Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.R01_03_01_OtherModels.Main

/-!
`Q1/Section01_ProblemDefinition/Subsection03_OtherModelsAndReductions/R01_03_02_ModelRelationsAndReductions/Definitions.lean`

01.03.02 的归约定义层（语义归约）：实例映射、解映射、可接受解集非空性与像的相容性。
-/

namespace Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.ModelRelationsAndReductions

/-- 模型族之间的语义归约。 -/
structure ModelReduction {Iμ Iν : Type*} (Cμ : Iμ → Type*) (Cν : Iν → Type*)
    (Aμ : ∀ I, Set (Cμ I)) (Aν : ∀ J, Set (Cν J)) where
  toInst : Iμ → Iν
  toSol : ∀ I, Cν (toInst I) → Cμ I
  nonempty_iff : ∀ I, (Aν (toInst I)).Nonempty ↔ (Aμ I).Nonempty
  maps_acceptable : ∀ I, ∀ x, x ∈ Aν (toInst I) → toSol I x ∈ Aμ I

/-- 模型族之间的语义等价：两个方向都有归约。 -/
def ModelEquiv {Iμ Iν : Type*} (Cμ : Iμ → Type*) (Cν : Iν → Type*)
    (Aμ : ∀ I, Set (Cμ I)) (Aν : ∀ J, Set (Cν J)) : Prop :=
  Nonempty (ModelReduction Cμ Cν Aμ Aν) ∧
    Nonempty (ModelReduction Cν Cμ Aν Aμ)

/-- 当两个模型族的可接受解集逐实例相等且候选空间相同时，恒等归约给出归约。 -/
def modelReduction_of_accept_eq {I : Type*} {C : I → Type*}
    {Aμ Aν : ∀ I, Set (C I)} (h : ∀ I, Aν I = Aμ I) :
    ModelReduction C C Aμ Aν where
  toInst := id
  toSol := fun _ x => x
  nonempty_iff := by
    intro I
    change (Aν I).Nonempty ↔ (Aμ I).Nonempty
    rw [h I]
  maps_acceptable := by
    intro I x hx
    change x ∈ Aν I at hx
    have hx' : x ∈ Aμ I := by
      rwa [h I] at hx
    exact hx'

end Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.ModelRelationsAndReductions
