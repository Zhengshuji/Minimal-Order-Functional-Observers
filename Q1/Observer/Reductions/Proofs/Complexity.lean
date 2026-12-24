import Architect
import Q1.Observer.Model.Main
import Q1.Complexity.InputEncoding.Main
import Q1.Observer.Optimization.Main
import Q1.Observer.Variants.Main
import Q1.Observer.Reductions.Statements
import Q1.Observer.Reductions.Internal.Complexity

/-! 01.03.02 的正文证明：固定维度有理层模型归约的多项式时间证书目标。

每个目标都是 `∀ n p r0, Nonempty (PolyModelReduction ...)`：每个固定维度各自存在语义归约与 TM2 证书；
跨所有维度的统一机器/多项式（成果文档 §5 G1）不在本文件中实现。 -/

namespace Q1.Observer.Reductions

open Matrix
open Q1.Observer.Model
open Q1.Complexity.InputEncoding
open Q1.Observer.Variants
open Q1.Observer.Optimization
open Q1.LinearAlgebra.RowCore
open Q1.Complexity.Machine
open Computability


/-- 有理层的 Claim 01.03.02.3 的复杂度等价：两个方向都有多项式时间归约。 -/
@[blueprint "rational.stack"
  (title := /-- 01.03.02 §3.3 有理输出独立双向 -/)
  (statement := /-- 对每组固定维度，在$\operatorname{rank}C=p$ 下，有理输出独立实例与有理固定块扩为 $[L_0;C]$ 的满秩像实例之间有双向多项式时间归约。 -/)
  (proof := /-- 把有理候选嵌入实数后验证可接受性。正反向实例变换分别用复制编码首块和删除编码首块机器，打包解恢复用恒等机器。 -/)
  (hasProof := true) (latexEnv := "proposition")]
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

-- 用原定理检查独立陈述的完整类型。
example : rat_io_equiv_full_poly_statement := @rat_io_equiv_full_poly

/-- 有理层的 Claim 01.03.02.4 的复杂度等价（两个方向均为恒等映射）。 -/
@[blueprint "rational.slot"
  (title := /-- 01.03.02 §3.4 有理满秩双向 -/)
  (statement := /-- 对每组固定维度，在$\operatorname{rank}L_0=r_0$ 下，有理满秩实例与有理同数据的普通实例之间有双向多项式时间归约。 -/)
  (proof := /-- 把有理候选嵌入实数后验证可接受性。正反向实例变换分别用恒等和恒等机器，打包解恢复用恒等机器。 -/)
  (hasProof := true) (latexEnv := "proposition")]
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

-- 用原定理检查独立陈述的完整类型。
example : rat_full_equiv_slot_poly_statement := @rat_full_equiv_slot_poly

/-- 有理层的 Claim 01.03.02.5 的复杂度等价，使用实际的 `stackData` 实例映射。 -/
@[blueprint "rational.compose"
  (title := /-- 01.03.02 §3.5 有理规定行双向 -/)
  (statement := /-- 对每组固定维度，在$\operatorname{rank}C=p,\ \operatorname{rank}L_0=r_0,\ \operatorname{rank}[C;L_0]=p+r_0$ 下，有理输出独立实例与有理固定块扩为 $[L_0;C]$ 的普通像实例之间有双向多项式时间归约。 -/)
  (proof := /-- 把有理候选嵌入实数后验证可接受性。正反向实例变换分别用复制编码首块和删除编码首块机器，打包解恢复用恒等机器。 -/)
  (hasProof := true) (latexEnv := "proposition")]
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

-- 用原定理检查独立陈述的完整类型。
example : rat_onlySlotNeeded_poly_statement := @rat_onlySlotNeeded_poly

end Q1.Observer.Reductions
