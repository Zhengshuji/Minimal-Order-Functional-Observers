import Architect
import Q1.Observer.Reductions.UniformStatements
import Q1.Observer.Reductions.Internal.Complexity

namespace Q1.Observer.Reductions
open Q1.Complexity.Machine Computability

@[blueprint "uniform.stack"
  (title := /-- 01.03.02 §3.3 统一维度·IoToFullStack -/)
  (statement := /-- 在$\operatorname{rank}C=p$ 所限定的有理实例族上，从输出独立实例到固定块扩为 $[L_0;C]$ 的满秩像实例有一组统一的多项式时间归约证书，覆盖全部维度。 -/)
  (proof := /-- 在维度与实例的依赖和上逐纤维转移可接受性。实例编码使用同一台复制编码首块机器，解编码和自由块尺寸不变，恢复用统一恒等机器。 -/)
  (hasProof := true) (latexEnv := "proposition")]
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

@[blueprint "uniform.unstack"
  (title := /-- 01.03.02 §3.3 统一维度·FullStackToIO -/)
  (statement := /-- 在$\operatorname{rank}C=p$ 所限定的有理实例族上，从固定块扩为 $[L_0;C]$ 的满秩像实例到输出独立实例有一组统一的多项式时间归约证书，覆盖全部维度。 -/)
  (proof := /-- 在维度与实例的依赖和上逐纤维转移可接受性。实例编码使用同一台删除编码首块机器，解编码和自由块尺寸不变，恢复用统一恒等机器。 -/)
  (hasProof := true) (latexEnv := "proposition")]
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

@[blueprint "uniform.relax"
  (title := /-- 01.03.02 §3.4 统一维度·FullToSlot -/)
  (statement := /-- 在$\operatorname{rank}L_0=r_0$ 所限定的有理实例族上，从满秩实例到同数据的普通实例有一组统一的多项式时间归约证书，覆盖全部维度。 -/)
  (proof := /-- 在维度与实例的依赖和上逐纤维转移可接受性。实例编码使用同一台恒等机器，解编码和自由块尺寸不变，恢复用统一恒等机器。 -/)
  (hasProof := true) (latexEnv := "proposition")]
theorem uniformFullToSlot : uniformFullToSlot_statement := by
  let sem : ModelReduction Solutions Solutions acceptFull_full acceptFull_slot :=
    { toInst := fun i => ⟨i.1, ratFullToSlotReduction.toInst i.2⟩
      toSol := fun _ x => x
      nonempty_iff := fun i => ratFullToSlotReduction.nonempty_iff i.2
      maps_acceptable := fun i => ratFullToSlotReduction.maps_acceptable i.2 }
  refine ⟨⟨sem, ?_, ?_⟩⟩
  · exact tmPolyMap_id codeFull
  · exact tmPolyMap_id (packEncoding codeFull (fun _ => encodeRatCandidate))

@[blueprint "uniform.restore"
  (title := /-- 01.03.02 §3.4 统一维度·SlotToFull -/)
  (statement := /-- 在$\operatorname{rank}L_0=r_0$ 所限定的有理实例族上，从同数据的普通实例到满秩实例有一组统一的多项式时间归约证书，覆盖全部维度。 -/)
  (proof := /-- 在维度与实例的依赖和上逐纤维转移可接受性。实例编码使用同一台恒等机器，解编码和自由块尺寸不变，恢复用统一恒等机器。 -/)
  (hasProof := true) (latexEnv := "proposition")]
theorem uniformSlotToFull : uniformSlotToFull_statement := by
  let sem : ModelReduction Solutions Solutions acceptFull_slot acceptFull_full :=
    { toInst := fun i => ⟨i.1, ratSlotToFullReduction.toInst i.2⟩
      toSol := fun _ x => x
      nonempty_iff := fun i => ratSlotToFullReduction.nonempty_iff i.2
      maps_acceptable := fun i => ratSlotToFullReduction.maps_acceptable i.2 }
  refine ⟨⟨sem, ?_, ?_⟩⟩
  · exact tmPolyMap_id codeFull
  · exact tmPolyMap_id (packEncoding codeFull (fun _ => encodeRatCandidate))

@[blueprint "uniform.compose"
  (title := /-- 01.03.02 §3.5 统一维度·OnlySlotToStack -/)
  (statement := /-- 在$\operatorname{rank}C=p,\ \operatorname{rank}L_0=r_0,\ \operatorname{rank}[C;L_0]=p+r_0$ 所限定的有理实例族上，从输出独立实例到固定块扩为 $[L_0;C]$ 的普通像实例有一组统一的多项式时间归约证书，覆盖全部维度。 -/)
  (proof := /-- 在维度与实例的依赖和上逐纤维转移可接受性。实例编码使用同一台复制编码首块机器，解编码和自由块尺寸不变，恢复用统一恒等机器。 -/)
  (hasProof := true) (latexEnv := "proposition")]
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

@[blueprint "uniform.inverse"
  (title := /-- 01.03.02 §3.5 统一维度·SlotStackToOnly -/)
  (statement := /-- 在$\operatorname{rank}C=p,\ \operatorname{rank}L_0=r_0,\ \operatorname{rank}[C;L_0]=p+r_0$ 所限定的有理实例族上，从固定块扩为 $[L_0;C]$ 的普通像实例到输出独立实例有一组统一的多项式时间归约证书，覆盖全部维度。 -/)
  (proof := /-- 在维度与实例的依赖和上逐纤维转移可接受性。实例编码使用同一台删除编码首块机器，解编码和自由块尺寸不变，恢复用统一恒等机器。 -/)
  (hasProof := true) (latexEnv := "proposition")]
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
