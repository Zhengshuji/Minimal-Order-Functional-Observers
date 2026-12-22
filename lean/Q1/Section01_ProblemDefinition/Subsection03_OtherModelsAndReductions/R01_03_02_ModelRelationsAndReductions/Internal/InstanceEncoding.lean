import Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.R01_03_02_ModelRelationsAndReductions.Definitions
import Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.R01_03_02_ModelRelationsAndReductions.Internal.Encoding
import Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.R01_03_02_ModelRelationsAndReductions.Internal.RationalModel
import Q1.Tools.Complexity.PrefixMachine

/-! 01.03.02 的机器证书与编码单射/运行界：实例映射的 TM2 证书与打包编码单射。 -/

namespace Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.ModelRelationsAndReductions

open Matrix
open Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.SystemModel
open Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.InputEncoding
open Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.OtherModels
open Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.ProblemDecomposition
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion
open Q1.Tools.Complexity
open Computability


/-- 前向实例映射在编码层就是复制第一个前缀块。 -/
theorem encodeRatFullData_ratStackData_eq_dupPrefix {n p r0 : ℕ}
    (D : RatSystemData n p r0) :
    encodeRatFullData (ratStackData D) =
      dupPrefix Γ'.ket (encodeRatIOData D) := by
  rw [encodeRatFullData_ratStackData]
  unfold encodeRatIOData
  simp only [List.append_assoc, List.singleton_append]
  rw [dupPrefix_append_sep Γ'.ket (encodePrefix n p r0 D.C)
    (encodeTail D.A D.L0) (ket_not_mem_encodePrefix D.C)]
  simp [List.append_assoc]

/-- 反向实例映射在编码层就是从目标编码删除第一个前缀块。 -/
theorem encodeRatIOData_ratUnstackData_eq_dropPrefix {n p r0 : ℕ}
    (J : RatFullStackInstances n p r0) :
    encodeRatIOData (ratUnstackData J.val) =
      dropPrefix Γ'.ket (encodeRatFullData J.val) := by
  let u := encodePrefix n p r0 J.val.C
  let S := encodeRatIOData (ratUnstackData J.val)
  have h : encodeRatFullData J.val = u ++ Γ'.ket :: S := by
    rw [encodeRatFullData_eq_prefix_append_io J.val]
    simp [u, S, List.append_assoc]
  rw [h]
  exact (dropPrefix_append_sep Γ'.ket u S
    (ket_not_mem_encodePrefix J.val.C)).symm

/-- 有理前向实例映射的多项式时间图灵机证书。 -/
noncomputable def ratIoToFullStack_polyTime {n p r0 : ℕ} :
    Turing.TM2ComputableInPolyTime
      (fun I : RatIOInstances n p r0 => encodeRatIOData I.val)
      (fun J : RatFullStackInstances n p r0 => encodeRatFullData J.val)
      (ratIoToFullStack (n := n) (p := p) (r0 := r0)) := by
  refine liftWordPolyTime
    (fun I : RatIOInstances n p r0 => encodeRatIOData I.val)
    (fun J : RatFullStackInstances n p r0 => encodeRatFullData J.val)
    (ratIoToFullStack (n := n) (p := p) (r0 := r0))
    (dupPrefix Γ'.ket) copyPrefixPolyTime ?_
  intro I
  simpa [ratIoToFullStack, encodeRatFullData_ratStackData_eq_dupPrefix]

/-- 有理反向实例映射的多项式时间图灵机证书。 -/
noncomputable def ratFullStackToIO_polyTime {n p r0 : ℕ} :
    Turing.TM2ComputableInPolyTime
      (fun J : RatFullStackInstances n p r0 => encodeRatFullData J.val)
      (fun I : RatIOInstances n p r0 => encodeRatIOData I.val)
      (ratFullStackToIO (n := n) (p := p) (r0 := r0)) := by
  refine liftWordPolyTime
    (fun J : RatFullStackInstances n p r0 => encodeRatFullData J.val)
    (fun I : RatIOInstances n p r0 => encodeRatIOData I.val)
    (ratFullStackToIO (n := n) (p := p) (r0 := r0))
    (dropPrefix Γ'.ket) dropPrefixPolyTime ?_
  intro J
  simpa [ratFullStackToIO] using
    (encodeRatIOData_ratUnstackData_eq_dropPrefix J).symm

theorem decodeRatCandidate_encodeRatCandidate {n : ℕ} (x : RatCandidate n) :
    decodeRatCandidate n (encodeRatCandidate x) = (x, []) := by
  rcases x with ⟨r, M⟩
  simp only [decodeRatCandidate, encodeRatCandidate]
  rw [takeField_fieldNat r (encodeMatrixFields r n M)]
  rw [decodeNatBits_natBits r]
  simp [decodeMatrixFields_encodeMatrixFields_nil]

theorem encodeRatCandidate_injective {n : ℕ} :
    Function.Injective (@encodeRatCandidate n) := by
  intro x y h
  have h' := congrArg (decodeRatCandidate n) h
  simp only [decodeRatCandidate_encodeRatCandidate] at h'
  exact (Prod.mk.inj h').1

theorem encodeRatFullData_injective {n p r0 : ℕ} :
    Function.Injective
      (fun J : RatFullStackInstances n p r0 => encodeRatFullData J.val) := by
  intro J₁ J₂ h
  have h' := congrArg (dropPrefix Γ'.ket) h
  rw [← encodeRatIOData_ratUnstackData_eq_dropPrefix J₁] at h'
  rw [← encodeRatIOData_ratUnstackData_eq_dropPrefix J₂] at h'
  have hu := encodeRatIOData_injective h'
  apply Subtype.ext
  calc
    J₁.val = ratStackData (ratUnstackData J₁.val) := J₁.2.2
    _ = ratStackData (ratUnstackData J₂.val) := by rw [hu]
    _ = J₂.val := J₂.2.2.symm

theorem encodeRatFullData_ratSlotStack_injective {n p r0 : ℕ} :
    Function.Injective
      (fun J : RatSlotStackInstances n p r0 => encodeRatFullData J.val) := by
  intro J₁ J₂ h
  have h' := congrArg (dropPrefix Γ'.ket) h
  have h1 := encodeRatIOData_ratUnstackData_eq_dropPrefix
    (⟨J₁.val, J₁.2.1, J₁.2.2.1⟩ : RatFullStackInstances n p r0)
  have h2 := encodeRatIOData_ratUnstackData_eq_dropPrefix
    (⟨J₂.val, J₂.2.1, J₂.2.2.1⟩ : RatFullStackInstances n p r0)
  rw [← h1] at h'
  rw [← h2] at h'
  have hu := encodeRatIOData_injective h'
  apply Subtype.ext
  calc
    J₁.val = ratStackData (ratUnstackData J₁.val) := J₁.2.2.1
    _ = ratStackData (ratUnstackData J₂.val) := by rw [hu]
    _ = J₂.val := J₂.2.2.1.symm

/-- 以 `io` 实例编码打包恢复函数输入时，打包编码是单射。 -/
theorem packEncoding_injective_of_encodeRatIO {I : Type} {n p r0 : ℕ}
    (under : I → RatSystemData n p r0) (hunder : Function.Injective under)
    (I1 I2 : I) (x1 x2 : RatCandidate n)
    (h : packEncoding (fun i : I => encodeRatIOData (under i))
          (fun _ : I => encodeRatCandidate) ⟨I1, x1⟩ =
         packEncoding (fun i : I => encodeRatIOData (under i))
          (fun _ : I => encodeRatCandidate) ⟨I2, x2⟩) :
    I1 = I2 ∧ x1 = x2 := by
  have h' := congrArg (decodeRatIOData n p r0) h
  simp only [packEncoding, List.append_assoc] at h'
  rw [decodeRatIOData_encodeRatIOData_append (under I1)
    ([Γ'.ket] ++ encodeRatCandidate x1)] at h'
  rw [decodeRatIOData_encodeRatIOData_append (under I2)
    ([Γ'.ket] ++ encodeRatCandidate x2)] at h'
  have hv := (Prod.mk.inj h').1
  have hr := (Prod.mk.inj h').2
  have hx : encodeRatCandidate x1 = encodeRatCandidate x2 := by
    simpa using hr
  exact ⟨hunder hv, encodeRatCandidate_injective hx⟩

/-- 以 `full` 型实例编码打包恢复函数输入时，打包编码是单射。 -/
theorem packEncoding_injective_of_encodeRatFull {I : Type} {n p r0 : ℕ}
    (under : I → RatSystemData n p (r0 + p)) (hunder : Function.Injective under)
    (himage : ∀ i, under i = ratStackData (ratUnstackData (under i)))
    (I1 I2 : I) (x1 x2 : RatCandidate n)
    (h : packEncoding (fun i : I => encodeRatFullData (under i))
          (fun _ : I => encodeRatCandidate) ⟨I1, x1⟩ =
         packEncoding (fun i : I => encodeRatFullData (under i))
          (fun _ : I => encodeRatCandidate) ⟨I2, x2⟩) :
    I1 = I2 ∧ x1 = x2 := by
  have h' := congrArg (decodeRatFullDataRaw n p r0) h
  simp only [packEncoding, List.append_assoc] at h'
  rw [decodeRatFullDataRaw_encodeRatFullData_append (under I1) (himage I1)
    ([Γ'.ket] ++ encodeRatCandidate x1)] at h'
  rw [decodeRatFullDataRaw_encodeRatFullData_append (under I2) (himage I2)
    ([Γ'.ket] ++ encodeRatCandidate x2)] at h'
  have hv := (Prod.mk.inj h').1
  have hr := (Prod.mk.inj h').2
  have hx : encodeRatCandidate x1 = encodeRatCandidate x2 := by
    simpa using hr
  exact ⟨hunder hv, encodeRatCandidate_injective hx⟩

theorem ratIO_packEncoding_injective {n p r0 : ℕ}
    (I1 I2 : RatIOInstances n p r0) (x1 x2 : RatCandidate n)
    (h : packEncoding (fun I : RatIOInstances n p r0 => encodeRatIOData I.val)
          (fun _ : RatIOInstances n p r0 => encodeRatCandidate) ⟨I1, x1⟩ =
         packEncoding (fun I : RatIOInstances n p r0 => encodeRatIOData I.val)
          (fun _ : RatIOInstances n p r0 => encodeRatCandidate) ⟨I2, x2⟩) :
    I1 = I2 ∧ x1 = x2 :=
  packEncoding_injective_of_encodeRatIO (fun I : RatIOInstances n p r0 => I.val)
    (fun _ _ h => Subtype.ext h) I1 I2 x1 x2 h

theorem ratFullInstances_packEncoding_injective {n p r0 : ℕ}
    (I1 I2 : RatFullInstances n p r0) (x1 x2 : RatCandidate n)
    (h : packEncoding (fun I : RatFullInstances n p r0 => encodeRatIOData I.val)
          (fun _ : RatFullInstances n p r0 => encodeRatCandidate) ⟨I1, x1⟩ =
         packEncoding (fun I : RatFullInstances n p r0 => encodeRatIOData I.val)
          (fun _ : RatFullInstances n p r0 => encodeRatCandidate) ⟨I2, x2⟩) :
    I1 = I2 ∧ x1 = x2 :=
  packEncoding_injective_of_encodeRatIO (fun I : RatFullInstances n p r0 => I.val)
    (fun _ _ h => Subtype.ext h) I1 I2 x1 x2 h

theorem ratOnlySlot_packEncoding_injective {n p r0 : ℕ}
    (I1 I2 : RatOnlySlotInstances n p r0) (x1 x2 : RatCandidate n)
    (h : packEncoding (fun I : RatOnlySlotInstances n p r0 => encodeRatIOData I.val)
          (fun _ : RatOnlySlotInstances n p r0 => encodeRatCandidate) ⟨I1, x1⟩ =
         packEncoding (fun I : RatOnlySlotInstances n p r0 => encodeRatIOData I.val)
          (fun _ : RatOnlySlotInstances n p r0 => encodeRatCandidate) ⟨I2, x2⟩) :
    I1 = I2 ∧ x1 = x2 :=
  packEncoding_injective_of_encodeRatIO (fun I : RatOnlySlotInstances n p r0 => I.val)
    (fun _ _ h => Subtype.ext h) I1 I2 x1 x2 h

theorem ratFull_packEncoding_injective {n p r0 : ℕ}
    (I1 I2 : RatFullStackInstances n p r0) (x1 x2 : RatCandidate n)
    (h : packEncoding (fun I : RatFullStackInstances n p r0 => encodeRatFullData I.val)
          (fun _ : RatFullStackInstances n p r0 => encodeRatCandidate) ⟨I1, x1⟩ =
         packEncoding (fun I : RatFullStackInstances n p r0 => encodeRatFullData I.val)
          (fun _ : RatFullStackInstances n p r0 => encodeRatCandidate) ⟨I2, x2⟩) :
    I1 = I2 ∧ x1 = x2 :=
  packEncoding_injective_of_encodeRatFull
    (fun I : RatFullStackInstances n p r0 => I.val)
    (fun _ _ h => Subtype.ext h)
    (fun I => I.2.2) I1 I2 x1 x2 h

theorem ratSlotStack_packEncoding_injective {n p r0 : ℕ}
    (I1 I2 : RatSlotStackInstances n p r0) (x1 x2 : RatCandidate n)
    (h : packEncoding (fun I : RatSlotStackInstances n p r0 => encodeRatFullData I.val)
          (fun _ : RatSlotStackInstances n p r0 => encodeRatCandidate) ⟨I1, x1⟩ =
         packEncoding (fun I : RatSlotStackInstances n p r0 => encodeRatFullData I.val)
          (fun _ : RatSlotStackInstances n p r0 => encodeRatCandidate) ⟨I2, x2⟩) :
    I1 = I2 ∧ x1 = x2 :=
  packEncoding_injective_of_encodeRatFull
    (fun I : RatSlotStackInstances n p r0 => I.val)
    (fun _ _ h => Subtype.ext h)
    (fun I => I.2.2.1) I1 I2 x1 x2 h

/-- 有理仅需规定行 → `[L₀;C]` 像的多项式时间实例证书。 -/
noncomputable def ratOnlyToSlotStack_polyTime {n p r0 : ℕ} :
    Turing.TM2ComputableInPolyTime
      (fun I : RatOnlySlotInstances n p r0 => encodeRatIOData I.val)
      (fun J : RatSlotStackInstances n p r0 => encodeRatFullData J.val)
      (ratOnlyToSlotStack (n := n) (p := p) (r0 := r0)) := by
  refine liftWordPolyTime
    (fun I : RatOnlySlotInstances n p r0 => encodeRatIOData I.val)
    (fun J : RatSlotStackInstances n p r0 => encodeRatFullData J.val)
    (ratOnlyToSlotStack (n := n) (p := p) (r0 := r0))
    (dupPrefix Γ'.ket) copyPrefixPolyTime ?_
  intro I
  simpa [ratOnlyToSlotStack] using
    (encodeRatFullData_ratStackData_eq_dupPrefix I.val).symm

/-- 有理 `[L₀;C]` 像 → 仅需规定行的多项式时间实例证书。 -/
noncomputable def ratSlotStackToOnly_polyTime {n p r0 : ℕ} :
    Turing.TM2ComputableInPolyTime
      (fun J : RatSlotStackInstances n p r0 => encodeRatFullData J.val)
      (fun I : RatOnlySlotInstances n p r0 => encodeRatIOData I.val)
      (ratSlotStackToOnly (n := n) (p := p) (r0 := r0)) := by
  refine liftWordPolyTime
    (fun J : RatSlotStackInstances n p r0 => encodeRatFullData J.val)
    (fun I : RatOnlySlotInstances n p r0 => encodeRatIOData I.val)
    (ratSlotStackToOnly (n := n) (p := p) (r0 := r0))
    (dropPrefix Γ'.ket) dropPrefixPolyTime ?_
  intro J
  have h := encodeRatIOData_ratUnstackData_eq_dropPrefix
    (⟨J.val, J.2.1, J.2.2.1⟩ : RatFullStackInstances n p r0)
  simpa [ratSlotStackToOnly] using h.symm

/-- 前向实例映射的实际运行时间界（以 01.01.02 的输入总位长计）。 -/
noncomputable def ratIoToFullStack_runtime_bound {n p r0 : ℕ} (hn : 0 < n) (hp : p ≤ n)
    (hr0 : r0 ≤ n) (I : RatIOInstances n p r0) :
    Turing.TM2OutputsInTime copyMachine
      (encodeRatIOData I.val)
      (some (dupPrefix Γ'.ket (encodeRatIOData I.val)))
      (48 * I.val.inputBits + 15) := by
  have h := copyMachine_tmOutputsInTime (encodeRatIOData I.val)
  have hlen := length_encodeRatIOData_le (n := n) (p := p) (r0 := r0) hn hp hr0 I.val
  have hle : 3 * (encodeRatIOData I.val).length + 3 ≤
      48 * I.val.inputBits + 15 := by omega
  simpa [Turing.TM2OutputsInTime] using evalsToInTime_weaken h hle

/-- 反向实例映射的实际运行时间界（以 01.01.02 的输入总位长计）。 -/
noncomputable def ratFullStackToIO_runtime_bound {n p r0 : ℕ} (hn : 0 < n) (hp : p ≤ n)
    (hr0 : r0 ≤ n) (J : RatFullStackInstances n p r0) :
    Turing.TM2OutputsInTime dropMachine
      (encodeRatFullData J.val)
      (some (dropPrefix Γ'.ket (encodeRatFullData J.val)))
      (32 * J.val.inputBits + 10) := by
  have h := dropMachine_outputsInTime (encodeRatFullData J.val)
  have hlen := length_encodeRatFullData_le (n := n) (p := p) (r0 := r0) hn hp hr0 J.val
  have hle : (encodeRatFullData J.val).length + 1 ≤
      32 * J.val.inputBits + 10 := by omega
  simpa [Turing.TM2OutputsInTime] using evalsToInTime_weaken h hle

/-- 仅需规定行 → `[L₀;C]` 像实例映射的实际运行时间界。 -/
noncomputable def ratOnlyToSlotStack_runtime_bound {n p r0 : ℕ} (hn : 0 < n)
    (hp : p ≤ n) (hr0 : r0 ≤ n) (I : RatOnlySlotInstances n p r0) :
    Turing.TM2OutputsInTime copyMachine
      (encodeRatIOData I.val)
      (some (dupPrefix Γ'.ket (encodeRatIOData I.val)))
      (48 * I.val.inputBits + 15) := by
  have h := copyMachine_tmOutputsInTime (encodeRatIOData I.val)
  have hlen := length_encodeRatIOData_le (n := n) (p := p) (r0 := r0) hn hp hr0 I.val
  have hle : 3 * (encodeRatIOData I.val).length + 3 ≤
      48 * I.val.inputBits + 15 := by omega
  simpa [Turing.TM2OutputsInTime] using evalsToInTime_weaken h hle

/-- `[L₀;C]` 像 → 仅需规定行实例映射的实际运行时间界。 -/
noncomputable def ratSlotStackToOnly_runtime_bound {n p r0 : ℕ} (hn : 0 < n)
    (hp : p ≤ n) (hr0 : r0 ≤ n) (J : RatSlotStackInstances n p r0) :
    Turing.TM2OutputsInTime dropMachine
      (encodeRatFullData J.val)
      (some (dropPrefix Γ'.ket (encodeRatFullData J.val)))
      (32 * J.val.inputBits + 10) := by
  have h := dropMachine_outputsInTime (encodeRatFullData J.val)
  have hlen := length_encodeRatFullData_le (n := n) (p := p) (r0 := r0) hn hp hr0 J.val
  have hle : (encodeRatFullData J.val).length + 1 ≤
      32 * J.val.inputBits + 10 := by omega
  simpa [Turing.TM2OutputsInTime] using evalsToInTime_weaken h hle

theorem ratIoToFullStack_isTMPolyMap {n p r0 : ℕ} :
    IsTMPolyMap
      (fun I : RatIOInstances n p r0 => encodeRatIOData I.val)
      (fun J : RatFullStackInstances n p r0 => encodeRatFullData J.val)
      (ratIoToFullStack (n := n) (p := p) (r0 := r0)) :=
  ⟨ratIoToFullStack_polyTime⟩

theorem ratFullStackToIO_isTMPolyMap {n p r0 : ℕ} :
    IsTMPolyMap
      (fun J : RatFullStackInstances n p r0 => encodeRatFullData J.val)
      (fun I : RatIOInstances n p r0 => encodeRatIOData I.val)
      (ratFullStackToIO (n := n) (p := p) (r0 := r0)) :=
  ⟨ratFullStackToIO_polyTime⟩

end Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.ModelRelationsAndReductions
