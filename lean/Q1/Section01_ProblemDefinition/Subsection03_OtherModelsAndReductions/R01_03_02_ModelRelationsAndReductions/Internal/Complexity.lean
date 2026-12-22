import Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.R01_03_02_ModelRelationsAndReductions.Definitions
import Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.R01_03_02_ModelRelationsAndReductions.Internal.InstanceEncoding
import Q1.Tools.Complexity.PolynomialTime

/-! 01.03.02 的复杂度辅助定义：带语义归约与 TM2 证书的 `PolyModelReduction` 实例；目标定理见 Proofs/Complexity。 -/

namespace Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.ModelRelationsAndReductions

open Matrix
open Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.SystemModel
open Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.InputEncoding
open Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.OtherModels
open Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.ProblemDecomposition
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion
open Q1.Tools.Complexity
open Computability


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

end Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.ModelRelationsAndReductions
