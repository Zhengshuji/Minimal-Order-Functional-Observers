import Q1.Observer.Reductions.UniformStatements
import Q1.Observer.Reductions.Internal.Complexity

namespace Q1.Observer.Reductions
open Q1.Tools.Complexity Computability

theorem uniformIoToFullStack : uniformIoToFullStack_statement := by
  let sem : ModelReduction Solutions Solutions acceptIO_io acceptFullStack_full :=
    { toInst := fun i => ⟨i.1, ratIoToFullStackReduction.toInst i.2⟩
      toSol := fun _ x => x
      nonempty_iff := fun i => ratIoToFullStackReduction.nonempty_iff i.2
      maps_acceptable := fun i => ratIoToFullStackReduction.maps_acceptable i.2 }
  refine ⟨⟨sem, ?_, ?_⟩⟩
  · refine liftWordPolyTime codeIO codeFullStack sem.toInst
      (dupPrefix Γ'.ket) copyPrefixPolyTime ?_
    intro i
    exact (encodeRatFullData_ratStackData_eq_dupPrefix i.2.val).symm
  · exact tmPolyMap_id (packEncoding codeIO (fun _ => encodeRatCandidate))

theorem uniformFullStackToIO : uniformFullStackToIO_statement := by
  let sem : ModelReduction Solutions Solutions acceptFullStack_full acceptIO_io :=
    { toInst := fun i => ⟨i.1, ratFullStackToIOReduction.toInst i.2⟩
      toSol := fun _ x => x
      nonempty_iff := fun i => ratFullStackToIOReduction.nonempty_iff i.2
      maps_acceptable := fun i => ratFullStackToIOReduction.maps_acceptable i.2 }
  refine ⟨⟨sem, ?_, ?_⟩⟩
  · refine liftWordPolyTime codeFullStack codeIO sem.toInst
      (dropPrefix Γ'.ket) dropPrefixPolyTime ?_
    intro i
    exact (encodeRatIOData_ratUnstackData_eq_dropPrefix i.2).symm
  · exact tmPolyMap_id (packEncoding codeFullStack (fun _ => encodeRatCandidate))

theorem uniformFullToSlot : uniformFullToSlot_statement := by
  let sem : ModelReduction Solutions Solutions acceptFull_full acceptFull_slot :=
    { toInst := fun i => ⟨i.1, ratFullToSlotReduction.toInst i.2⟩
      toSol := fun _ x => x
      nonempty_iff := fun i => ratFullToSlotReduction.nonempty_iff i.2
      maps_acceptable := fun i => ratFullToSlotReduction.maps_acceptable i.2 }
  refine ⟨⟨sem, ?_, ?_⟩⟩
  · exact tmPolyMap_id codeFull
  · exact tmPolyMap_id (packEncoding codeFull (fun _ => encodeRatCandidate))

theorem uniformSlotToFull : uniformSlotToFull_statement := by
  let sem : ModelReduction Solutions Solutions acceptFull_slot acceptFull_full :=
    { toInst := fun i => ⟨i.1, ratSlotToFullReduction.toInst i.2⟩
      toSol := fun _ x => x
      nonempty_iff := fun i => ratSlotToFullReduction.nonempty_iff i.2
      maps_acceptable := fun i => ratSlotToFullReduction.maps_acceptable i.2 }
  refine ⟨⟨sem, ?_, ?_⟩⟩
  · exact tmPolyMap_id codeFull
  · exact tmPolyMap_id (packEncoding codeFull (fun _ => encodeRatCandidate))

theorem uniformOnlySlotToStack : uniformOnlySlotToStack_statement := by
  let sem : ModelReduction Solutions Solutions acceptOnlySlot_io acceptSlotStack_slot :=
    { toInst := fun i => ⟨i.1, ratOnlySlotToStackReduction.toInst i.2⟩
      toSol := fun _ x => x
      nonempty_iff := fun i => ratOnlySlotToStackReduction.nonempty_iff i.2
      maps_acceptable := fun i => ratOnlySlotToStackReduction.maps_acceptable i.2 }
  refine ⟨⟨sem, ?_, ?_⟩⟩
  · refine liftWordPolyTime codeOnlySlot codeSlotStack sem.toInst
      (dupPrefix Γ'.ket) copyPrefixPolyTime ?_
    intro i
    exact (encodeRatFullData_ratStackData_eq_dupPrefix i.2.val).symm
  · exact tmPolyMap_id (packEncoding codeOnlySlot (fun _ => encodeRatCandidate))

theorem uniformSlotStackToOnly : uniformSlotStackToOnly_statement := by
  let sem : ModelReduction Solutions Solutions acceptSlotStack_slot acceptOnlySlot_io :=
    { toInst := fun i => ⟨i.1, ratSlotStackToOnlyReduction.toInst i.2⟩
      toSol := fun _ x => x
      nonempty_iff := fun i => ratSlotStackToOnlyReduction.nonempty_iff i.2
      maps_acceptable := fun i => ratSlotStackToOnlyReduction.maps_acceptable i.2 }
  refine ⟨⟨sem, ?_, ?_⟩⟩
  · refine liftWordPolyTime codeSlotStack codeOnlySlot sem.toInst
      (dropPrefix Γ'.ket) dropPrefixPolyTime ?_
    intro i
    exact (encodeRatIOData_ratUnstackData_eq_dropPrefix ⟨i.2.val, i.2.2.1, i.2.2.2.1⟩).symm
  · exact tmPolyMap_id (packEncoding codeSlotStack (fun _ => encodeRatCandidate))

end Q1.Observer.Reductions
