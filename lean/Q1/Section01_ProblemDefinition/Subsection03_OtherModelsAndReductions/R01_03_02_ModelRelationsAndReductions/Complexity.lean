import Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.R01_03_02_ModelRelationsAndReductions.Definitions
import Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.R01_03_02_ModelRelationsAndReductions.InstanceEncoding
import Q1.Tools.Complexity.PolynomialTime

/-!
`Q1/Section01_ProblemDefinition/Subsection03_OtherModelsAndReductions/R01_03_02_ModelRelationsAndReductions/Complexity.lean`

01.03.02 的复杂度层：把语义 `ModelReduction` 与实例/解映射的多项式时间
图灵机证书打包在一起。恢复函数使用“实例编码 + `ket` + 解编码”的打包编码。
-/

namespace Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.ModelRelationsAndReductions

open Computability
open Q1.Tools.Complexity

/-- 带多项式时间证书的模型归约。 -/
structure PolyModelReduction {Iμ Iν : Type} (Cμ : Iμ → Type) (Cν : Iν → Type)
    (Aμ : ∀ I, Set (Cμ I)) (Aν : ∀ J, Set (Cν J))
    (encIμ : Iμ → List Γ') (encIν : Iν → List Γ')
    (encCμ : ∀ I, Cμ I → List Γ') (encCν : ∀ J, Cν J → List Γ') where
  sem : ModelReduction Cμ Cν Aμ Aν
  instTM : TMPolyMap encIμ encIν sem.toInst
  solTM : TMPolyMap
    (packEncoding encIμ (fun I => encCν (sem.toInst I)))
    (packEncoding encIμ encCμ)
    (fun p : (Σ I : Iμ, Cν (sem.toInst I)) => ⟨p.1, sem.toSol p.1 p.2⟩)

/-- 有理 io → full-stack 的多项式时间归约。 -/
noncomputable def ratIoToFullStack_polyReduction {n p r0 : ℕ} :
    PolyModelReduction
      (fun _ : RatIOInstances n p r0 => RatCandidate n)
      (fun _ : RatFullStackInstances n p r0 => RatCandidate n)
      (fun I : RatIOInstances n p r0 => ratAcceptSet .io I.val)
      (fun J : RatFullStackInstances n p r0 => ratAcceptSet .full J.val)
      (fun I : RatIOInstances n p r0 => encodeRatIOData I.val)
      (fun J : RatFullStackInstances n p r0 => encodeRatFullData J.val)
      (fun _ => encodeRatCandidate) (fun _ => encodeRatCandidate) where
  sem := ratIoToFullStackReduction
  instTM := ratIoToFullStack_polyTime
  solTM := by
    change TMPolyMap
      (packEncoding (fun I : RatIOInstances n p r0 => encodeRatIOData I.val)
        (fun _ : RatIOInstances n p r0 => encodeRatCandidate))
      (packEncoding (fun I : RatIOInstances n p r0 => encodeRatIOData I.val)
        (fun _ : RatIOInstances n p r0 => encodeRatCandidate))
      (fun p : (Σ I : RatIOInstances n p r0, RatCandidate n) => p)
    exact tmPolyMap_id _

/-- 有理 full-stack → io 的多项式时间归约。 -/
noncomputable def ratFullStackToIO_polyReduction {n p r0 : ℕ} :
    PolyModelReduction
      (fun _ : RatFullStackInstances n p r0 => RatCandidate n)
      (fun _ : RatIOInstances n p r0 => RatCandidate n)
      (fun J : RatFullStackInstances n p r0 => ratAcceptSet .full J.val)
      (fun I : RatIOInstances n p r0 => ratAcceptSet .io I.val)
      (fun J : RatFullStackInstances n p r0 => encodeRatFullData J.val)
      (fun I : RatIOInstances n p r0 => encodeRatIOData I.val)
      (fun _ => encodeRatCandidate) (fun _ => encodeRatCandidate) where
  sem := ratFullStackToIOReduction
  instTM := ratFullStackToIO_polyTime
  solTM := by
    change TMPolyMap
      (packEncoding (fun J : RatFullStackInstances n p r0 => encodeRatFullData J.val)
        (fun _ : RatFullStackInstances n p r0 => encodeRatCandidate))
      (packEncoding (fun J : RatFullStackInstances n p r0 => encodeRatFullData J.val)
        (fun _ : RatFullStackInstances n p r0 => encodeRatCandidate))
      (fun p : (Σ J : RatFullStackInstances n p r0, RatCandidate n) => p)
    exact tmPolyMap_id _

/-- 有理层的 Claim 01.03.02.3 的复杂度等价：两个方向都有多项式时间归约。 -/
theorem rat_io_equiv_full_poly {n p r0 : ℕ} :
    Nonempty (PolyModelReduction
      (fun _ : RatIOInstances n p r0 => RatCandidate n)
      (fun _ : RatFullStackInstances n p r0 => RatCandidate n)
      (fun I : RatIOInstances n p r0 => ratAcceptSet .io I.val)
      (fun J : RatFullStackInstances n p r0 => ratAcceptSet .full J.val)
      (fun I : RatIOInstances n p r0 => encodeRatIOData I.val)
      (fun J : RatFullStackInstances n p r0 => encodeRatFullData J.val)
      (fun _ => encodeRatCandidate) (fun _ => encodeRatCandidate)) ∧
    Nonempty (PolyModelReduction
      (fun _ : RatFullStackInstances n p r0 => RatCandidate n)
      (fun _ : RatIOInstances n p r0 => RatCandidate n)
      (fun J : RatFullStackInstances n p r0 => ratAcceptSet .full J.val)
      (fun I : RatIOInstances n p r0 => ratAcceptSet .io I.val)
      (fun J : RatFullStackInstances n p r0 => encodeRatFullData J.val)
      (fun I : RatIOInstances n p r0 => encodeRatIOData I.val)
      (fun _ => encodeRatCandidate) (fun _ => encodeRatCandidate)) :=
  ⟨⟨ratIoToFullStack_polyReduction⟩, ⟨ratFullStackToIO_polyReduction⟩⟩

/-- 有理 full → slot 的多项式时间归约（实例与解映射均为恒等）。 -/
noncomputable def ratFullToSlot_polyReduction {n p r0 : ℕ} :
    PolyModelReduction
      (fun _ : RatFullInstances n p r0 => RatCandidate n)
      (fun _ : RatFullInstances n p r0 => RatCandidate n)
      (fun D : RatFullInstances n p r0 => ratAcceptSet .full D.val)
      (fun D : RatFullInstances n p r0 => ratAcceptSet .slot D.val)
      (fun D : RatFullInstances n p r0 => encodeRatIOData D.val)
      (fun D : RatFullInstances n p r0 => encodeRatIOData D.val)
      (fun _ => encodeRatCandidate) (fun _ => encodeRatCandidate) where
  sem := ratFullToSlotReduction
  instTM := by
    change TMPolyMap
      (fun D : RatFullInstances n p r0 => encodeRatIOData D.val)
      (fun D : RatFullInstances n p r0 => encodeRatIOData D.val)
      (fun D : RatFullInstances n p r0 => D)
    exact tmPolyMap_id _
  solTM := by
    change TMPolyMap
      (packEncoding (fun D : RatFullInstances n p r0 => encodeRatIOData D.val)
        (fun _ : RatFullInstances n p r0 => encodeRatCandidate))
      (packEncoding (fun D : RatFullInstances n p r0 => encodeRatIOData D.val)
        (fun _ : RatFullInstances n p r0 => encodeRatCandidate))
      (fun p : (Σ D : RatFullInstances n p r0, RatCandidate n) => p)
    exact tmPolyMap_id _

/-- 有理 slot → full 的多项式时间归约（实例与解映射均为恒等）。 -/
noncomputable def ratSlotToFull_polyReduction {n p r0 : ℕ} :
    PolyModelReduction
      (fun _ : RatFullInstances n p r0 => RatCandidate n)
      (fun _ : RatFullInstances n p r0 => RatCandidate n)
      (fun D : RatFullInstances n p r0 => ratAcceptSet .slot D.val)
      (fun D : RatFullInstances n p r0 => ratAcceptSet .full D.val)
      (fun D : RatFullInstances n p r0 => encodeRatIOData D.val)
      (fun D : RatFullInstances n p r0 => encodeRatIOData D.val)
      (fun _ => encodeRatCandidate) (fun _ => encodeRatCandidate) where
  sem := ratSlotToFullReduction
  instTM := by
    change TMPolyMap
      (fun D : RatFullInstances n p r0 => encodeRatIOData D.val)
      (fun D : RatFullInstances n p r0 => encodeRatIOData D.val)
      (fun D : RatFullInstances n p r0 => D)
    exact tmPolyMap_id _
  solTM := by
    change TMPolyMap
      (packEncoding (fun D : RatFullInstances n p r0 => encodeRatIOData D.val)
        (fun _ : RatFullInstances n p r0 => encodeRatCandidate))
      (packEncoding (fun D : RatFullInstances n p r0 => encodeRatIOData D.val)
        (fun _ : RatFullInstances n p r0 => encodeRatCandidate))
      (fun p : (Σ D : RatFullInstances n p r0, RatCandidate n) => p)
    exact tmPolyMap_id _

/-- 有理层的 Claim 01.03.02.4 的复杂度等价（两个方向均为恒等映射）。 -/
theorem rat_full_equiv_slot_poly {n p r0 : ℕ} :
    Nonempty (PolyModelReduction
      (fun _ : RatFullInstances n p r0 => RatCandidate n)
      (fun _ : RatFullInstances n p r0 => RatCandidate n)
      (fun D : RatFullInstances n p r0 => ratAcceptSet .full D.val)
      (fun D : RatFullInstances n p r0 => ratAcceptSet .slot D.val)
      (fun D : RatFullInstances n p r0 => encodeRatIOData D.val)
      (fun D : RatFullInstances n p r0 => encodeRatIOData D.val)
      (fun _ => encodeRatCandidate) (fun _ => encodeRatCandidate)) ∧
    Nonempty (PolyModelReduction
      (fun _ : RatFullInstances n p r0 => RatCandidate n)
      (fun _ : RatFullInstances n p r0 => RatCandidate n)
      (fun D : RatFullInstances n p r0 => ratAcceptSet .slot D.val)
      (fun D : RatFullInstances n p r0 => ratAcceptSet .full D.val)
      (fun D : RatFullInstances n p r0 => encodeRatIOData D.val)
      (fun D : RatFullInstances n p r0 => encodeRatIOData D.val)
      (fun _ => encodeRatCandidate) (fun _ => encodeRatCandidate)) :=
  ⟨⟨ratFullToSlot_polyReduction⟩, ⟨ratSlotToFull_polyReduction⟩⟩

/-- 有理仅需规定行 → `[L₀;C]` 像的多项式时间归约。 -/
noncomputable def ratOnlySlotToStack_polyReduction {n p r0 : ℕ} :
    PolyModelReduction
      (fun _ : RatOnlySlotInstances n p r0 => RatCandidate n)
      (fun _ : RatSlotStackInstances n p r0 => RatCandidate n)
      (fun I : RatOnlySlotInstances n p r0 => ratAcceptSet .io I.val)
      (fun J : RatSlotStackInstances n p r0 => ratAcceptSet .slot J.val)
      (fun I : RatOnlySlotInstances n p r0 => encodeRatIOData I.val)
      (fun J : RatSlotStackInstances n p r0 => encodeRatFullData J.val)
      (fun _ => encodeRatCandidate) (fun _ => encodeRatCandidate) where
  sem := ratOnlySlotToStackReduction
  instTM := ratOnlyToSlotStack_polyTime
  solTM := by
    change TMPolyMap
      (packEncoding (fun I : RatOnlySlotInstances n p r0 => encodeRatIOData I.val)
        (fun _ : RatOnlySlotInstances n p r0 => encodeRatCandidate))
      (packEncoding (fun I : RatOnlySlotInstances n p r0 => encodeRatIOData I.val)
        (fun _ : RatOnlySlotInstances n p r0 => encodeRatCandidate))
      (fun p : (Σ I : RatOnlySlotInstances n p r0, RatCandidate n) => p)
    exact tmPolyMap_id _

/-- 有理 `[L₀;C]` 像 → 仅需规定行的多项式时间归约。 -/
noncomputable def ratSlotStackToOnly_polyReduction {n p r0 : ℕ} :
    PolyModelReduction
      (fun _ : RatSlotStackInstances n p r0 => RatCandidate n)
      (fun _ : RatOnlySlotInstances n p r0 => RatCandidate n)
      (fun J : RatSlotStackInstances n p r0 => ratAcceptSet .slot J.val)
      (fun I : RatOnlySlotInstances n p r0 => ratAcceptSet .io I.val)
      (fun J : RatSlotStackInstances n p r0 => encodeRatFullData J.val)
      (fun I : RatOnlySlotInstances n p r0 => encodeRatIOData I.val)
      (fun _ => encodeRatCandidate) (fun _ => encodeRatCandidate) where
  sem := ratSlotStackToOnlyReduction
  instTM := ratSlotStackToOnly_polyTime
  solTM := by
    change TMPolyMap
      (packEncoding (fun J : RatSlotStackInstances n p r0 => encodeRatFullData J.val)
        (fun _ : RatSlotStackInstances n p r0 => encodeRatCandidate))
      (packEncoding (fun J : RatSlotStackInstances n p r0 => encodeRatFullData J.val)
        (fun _ : RatSlotStackInstances n p r0 => encodeRatCandidate))
      (fun p : (Σ J : RatSlotStackInstances n p r0, RatCandidate n) => p)
    exact tmPolyMap_id _

/-- 有理层的 Claim 01.03.02.5 的复杂度等价，使用实际的 `stackData` 实例映射。 -/
theorem rat_onlySlotNeeded_poly {n p r0 : ℕ} :
    Nonempty (PolyModelReduction
      (fun _ : RatOnlySlotInstances n p r0 => RatCandidate n)
      (fun _ : RatSlotStackInstances n p r0 => RatCandidate n)
      (fun I : RatOnlySlotInstances n p r0 => ratAcceptSet .io I.val)
      (fun J : RatSlotStackInstances n p r0 => ratAcceptSet .slot J.val)
      (fun I : RatOnlySlotInstances n p r0 => encodeRatIOData I.val)
      (fun J : RatSlotStackInstances n p r0 => encodeRatFullData J.val)
      (fun _ => encodeRatCandidate) (fun _ => encodeRatCandidate)) ∧
    Nonempty (PolyModelReduction
      (fun _ : RatSlotStackInstances n p r0 => RatCandidate n)
      (fun _ : RatOnlySlotInstances n p r0 => RatCandidate n)
      (fun J : RatSlotStackInstances n p r0 => ratAcceptSet .slot J.val)
      (fun I : RatOnlySlotInstances n p r0 => ratAcceptSet .io I.val)
      (fun J : RatSlotStackInstances n p r0 => encodeRatFullData J.val)
      (fun I : RatOnlySlotInstances n p r0 => encodeRatIOData I.val)
      (fun _ => encodeRatCandidate) (fun _ => encodeRatCandidate)) :=
  ⟨⟨ratOnlySlotToStack_polyReduction⟩, ⟨ratSlotStackToOnly_polyReduction⟩⟩

end Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.ModelRelationsAndReductions
