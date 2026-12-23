import Q1.Observer.Reductions.Definitions

namespace Q1.Observer.Reductions
open Q1.Complexity.Machine Computability

/-- 维度置于输入中。归约证书在整个依赖和上只选取一次。 -/
abbrev Dimensions := ℕ × ℕ × ℕ

abbrev Family (F : ℕ → ℕ → ℕ → Type) :=
  Σ d : Dimensions, F d.1 d.2.1 d.2.2

abbrev Solutions {F : ℕ → ℕ → ℕ → Type} (i : Family F) := RatCandidate i.1.1

abbrev acceptIO_io (i : Family RatIOInstances) : Set (Solutions i) :=
  ratAcceptSet .io i.2.val

abbrev codeIO (i : Family RatIOInstances) := encodeRatIOData i.2.val

abbrev acceptFullStack_full (i : Family RatFullStackInstances) : Set (Solutions i) :=
  ratAcceptSet .full i.2.val

abbrev codeFullStack (i : Family RatFullStackInstances) := encodeRatFullData i.2.val

abbrev acceptFull_full (i : Family RatFullInstances) : Set (Solutions i) :=
  ratAcceptSet .full i.2.val

abbrev codeFull (i : Family RatFullInstances) := encodeRatIOData i.2.val

abbrev acceptFull_slot (i : Family RatFullInstances) : Set (Solutions i) :=
  ratAcceptSet .slot i.2.val

abbrev acceptOnlySlot_io (i : Family RatOnlySlotInstances) : Set (Solutions i) :=
  ratAcceptSet .io i.2.val

abbrev codeOnlySlot (i : Family RatOnlySlotInstances) := encodeRatIOData i.2.val

abbrev acceptSlotStack_slot (i : Family RatSlotStackInstances) : Set (Solutions i) :=
  ratAcceptSet .slot i.2.val

abbrev codeSlotStack (i : Family RatSlotStackInstances) := encodeRatFullData i.2.val

abbrev uniformIoToFullStack_statement : Prop :=
  Nonempty (PolyModelReduction Solutions Solutions acceptIO_io acceptFullStack_full
    codeIO codeFullStack (fun _ => encodeRatCandidate) (fun _ => encodeRatCandidate))

abbrev uniformFullStackToIO_statement : Prop :=
  Nonempty (PolyModelReduction Solutions Solutions acceptFullStack_full acceptIO_io
    codeFullStack codeIO (fun _ => encodeRatCandidate) (fun _ => encodeRatCandidate))

abbrev uniformFullToSlot_statement : Prop :=
  Nonempty (PolyModelReduction Solutions Solutions acceptFull_full acceptFull_slot
    codeFull codeFull (fun _ => encodeRatCandidate) (fun _ => encodeRatCandidate))

abbrev uniformSlotToFull_statement : Prop :=
  Nonempty (PolyModelReduction Solutions Solutions acceptFull_slot acceptFull_full
    codeFull codeFull (fun _ => encodeRatCandidate) (fun _ => encodeRatCandidate))

abbrev uniformOnlySlotToStack_statement : Prop :=
  Nonempty (PolyModelReduction Solutions Solutions acceptOnlySlot_io acceptSlotStack_slot
    codeOnlySlot codeSlotStack (fun _ => encodeRatCandidate) (fun _ => encodeRatCandidate))

abbrev uniformSlotStackToOnly_statement : Prop :=
  Nonempty (PolyModelReduction Solutions Solutions acceptSlotStack_slot acceptOnlySlot_io
    codeSlotStack codeOnlySlot (fun _ => encodeRatCandidate) (fun _ => encodeRatCandidate))

end Q1.Observer.Reductions
