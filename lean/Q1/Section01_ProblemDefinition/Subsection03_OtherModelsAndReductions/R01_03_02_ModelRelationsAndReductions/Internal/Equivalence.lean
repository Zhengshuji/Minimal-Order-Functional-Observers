import Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.R01_03_02_ModelRelationsAndReductions.Definitions
import Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.R01_03_02_ModelRelationsAndReductions.Internal.Accept
import Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.R01_03_02_ModelRelationsAndReductions.Internal.Stack

/-! 01.03.02 的辅助定义与引理：实例映射、映射证书和语义归约构造；正文目标的证明见 Proofs/Equivalence。 -/

namespace Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.ModelRelationsAndReductions

open Matrix
open Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.SystemModel
open Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.InputEncoding
open Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.OtherModels
open Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.ProblemDecomposition
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion
open Q1.Tools.Complexity
open Computability


/-- 输出独立实例到其固定行块 `[L₀;C]` 的实例的映射。 -/
def ioToFullStack {n p r0 : ℕ} (I : IOInstances n p r0) :
    FullStackInstances n p r0 :=
  ⟨stackData I.val, I.2, by
    have h := unstackData_stackData I.val
    show stackData I.val = stackData (unstackData (stackData I.val))
    rw [h]⟩

/-- 固定行块 `[L₀;C]` 的实例删去 `C` 块，回到输出独立实例。 -/
def fullStackToIO {n p r0 : ℕ} (J : FullStackInstances n p r0) :
    IOInstances n p r0 :=
  ⟨unstackData J.val, J.2.1⟩

@[simp] theorem ioToFullStack_val {n p r0 : ℕ} (I : IOInstances n p r0) :
    (ioToFullStack I).val = stackData I.val := rfl

@[simp] theorem fullStackToIO_val {n p r0 : ℕ} (J : FullStackInstances n p r0) :
    (fullStackToIO J).val = unstackData J.val := rfl

/-- 把仅需规定行实例堆叠为 `[L₀;C]` 实例。 -/
def onlyToSlotStack {n p r0 : ℕ} (I : OnlySlotInstances n p r0) :
    SlotStackInstances n p r0 :=
  ⟨stackData I.val, I.2.1, (congrArg stackData (unstackData_stackData I.val)).symm,
    by rw [unstackData_stackData]; exact I.2.2.1,
    by rw [unstackData_stackData]; exact I.2.2.2⟩

/-- 从 `[L₀;C]` 像实例取回仅需规定行实例。 -/
def slotStackToOnly {n p r0 : ℕ} (J : SlotStackInstances n p r0) :
    OnlySlotInstances n p r0 :=
  ⟨unstackData J.val, by change J.val.C.rank = p; exact J.2.1, J.2.2.2.1, J.2.2.2.2⟩

@[simp] theorem onlyToSlotStack_val {n p r0 : ℕ} (I : OnlySlotInstances n p r0) :
    (onlyToSlotStack I).val = stackData I.val := rfl

@[simp] theorem slotStackToOnly_val {n p r0 : ℕ} (J : SlotStackInstances n p r0) :
    (slotStackToOnly J).val = unstackData J.val := rfl

/-- 仅需规定行模型到其 `[L₀;C]` 像实例的语义归约。 -/
def onlyToSlotStackReduction {n p r0 : ℕ} :
    ModelReduction
      (fun I : OnlySlotInstances n p r0 => Candidate I.val)
      (fun J : SlotStackInstances n p r0 => Candidate J.val)
      (fun I : OnlySlotInstances n p r0 => AcceptSet .io I.val)
      (fun J : SlotStackInstances n p r0 => AcceptSet .slot J.val) where
  toInst := onlyToSlotStack
  toSol := fun _ x => x
  nonempty_iff := by
    intro I
    have h := acceptSet_io_eq_slot_stack I.val I.2.1 I.2.2.1 I.2.2.2
    show (AcceptSet .slot (stackData I.val)).Nonempty ↔ (AcceptSet .io I.val).Nonempty
    rw [← h]
  maps_acceptable := by
    intro I x hx
    change x ∈ AcceptSet .slot (stackData I.val) at hx
    have h := acceptSet_io_eq_slot_stack I.val I.2.1 I.2.2.1 I.2.2.2
    rw [← h] at hx
    exact hx

/-- `[L₀;C]` 像实例到仅需规定行模型的语义归约。 -/
def slotStackToOnlyReduction {n p r0 : ℕ} :
    ModelReduction
      (fun J : SlotStackInstances n p r0 => Candidate J.val)
      (fun I : OnlySlotInstances n p r0 => Candidate I.val)
      (fun J : SlotStackInstances n p r0 => AcceptSet .slot J.val)
      (fun I : OnlySlotInstances n p r0 => AcceptSet .io I.val) where
  toInst := slotStackToOnly
  toSol := fun _ x => x
  nonempty_iff := by
    intro J
    have h := acceptSet_io_eq_slot_stack (unstackData J.val)
      (by change J.val.C.rank = p; exact J.2.1) J.2.2.2.1 J.2.2.2.2
    have hEq : AcceptSet .io (unstackData J.val) = AcceptSet .slot J.val := by
      rw [h]
      conv_rhs => rw [J.2.2.1]
    show (AcceptSet .io (unstackData J.val)).Nonempty ↔
      (AcceptSet .slot J.val).Nonempty
    rw [hEq]
  maps_acceptable := by
    intro J x hx
    have h := acceptSet_io_eq_slot_stack (unstackData J.val)
      (by change J.val.C.rank = p; exact J.2.1) J.2.2.2.1 J.2.2.2.2
    have hEq : AcceptSet .io (unstackData J.val) = AcceptSet .slot J.val := by
      rw [h]
      conv_rhs => rw [J.2.2.1]
    change x ∈ AcceptSet .io (unstackData J.val) at hx
    rw [hEq] at hx
    exact hx

end Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.ModelRelationsAndReductions
