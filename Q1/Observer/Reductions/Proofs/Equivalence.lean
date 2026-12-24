import Architect
import Q1.Observer.Model.Main
import Q1.Complexity.InputEncoding.Main
import Q1.Observer.Optimization.Main
import Q1.Observer.Variants.Main
import Q1.Observer.Reductions.Statements
import Q1.Observer.Reductions.Internal.Equivalence

/-! 01.03.02 的正文证明：模型包含关系与三个模型等价目标。 -/

namespace Q1.Observer.Reductions

open Matrix
open Q1.Observer.Model
open Q1.Complexity.InputEncoding
open Q1.Observer.Variants
open Q1.Observer.Optimization
open Q1.LinearAlgebra.RowCore
open Q1.Complexity.Machine
open Computability


/-- Claim 01.03.02.1：模型包含关系。 -/
@[blueprint "reduction.inclusion"
  (title := /-- 01.03.02 §3.1 可行集包含 -/)
  (statement := /-- 每个总行数下，输出独立解集包含于满秩解集，后者包含于普通解集。 -/)
  (proof := /-- 堆叠秩达到输出秩与总行数之和迫使设计满行秩，再忘去附加秩条件。 -/)
  (hasProof := true) (latexEnv := "proposition")]
theorem feasibleSet_inclusion {n p r0 : ℕ} (D : SystemData n p r0) (q : ℕ) :
    ModelFIND .io D q ⊆ ModelFIND .full D q ∧
      ModelFIND .full D q ⊆ ModelFIND .slot D q := by
  -- 01.03.02.1：分别证明 io ⊆ full 与 full ⊆ slot。
  classical
  constructor
  · intro R hR
    -- io ⊆ full：由 rank[C;L] ≥ rank C + rank L 与 rank L ≤ q，结合 io 条件推出 rank L=q。
    rcases hR with ⟨hq, hio⟩
    rcases hio with ⟨hval, hrank⟩
    refine ⟨hq, hval, ?_⟩
    have hL : (Matrix.fromRows D.L0 R).rank ≤ r0 + (q - r0) := by
      have hcard : Fintype.card (Fin r0 ⊕ Fin (q - r0)) = q := by
        simp
        exact Nat.add_sub_of_le hq
      have hle := Matrix.rank_le_card_height (Matrix.fromRows D.L0 R)
      have hle' : (Matrix.fromRows D.L0 R).rank ≤ q := by
        simpa [hcard] using hle
      omega
    have hC : (Matrix.fromRows D.C (Matrix.fromRows D.L0 R)).rank ≤
        D.C.rank + (Matrix.fromRows D.L0 R).rank :=
      rank_fromRows_le D.C (Matrix.fromRows D.L0 R)
    have hge : r0 + (q - r0) ≤ (Matrix.fromRows D.L0 R).rank := by
      have := hrank
      omega
    have hLq : (Matrix.fromRows D.L0 R).rank = q := by
      have hq' : r0 + (q - r0) = q := Nat.add_sub_of_le hq
      omega
    -- `ModelValid .full`: rank of the total block equals `r0 + (q-r0)`.
    have hfullRank : (Matrix.fromRows D.L0 R).rank = r0 + (q - r0) := by
      rw [hLq]
      omega
    simpa [ModelValid] using hfullRank
  · intro R hR
    -- full ⊆ slot：直接去掉 rank L=q 条件。
    rcases hR with ⟨hq, hval, _⟩
    exact ⟨hq, hval⟩

-- 用原定理检查独立陈述的完整类型。
example : feasibleSet_inclusion_statement := @feasibleSet_inclusion

/-- Claim 01.03.02.3：输出独立模型与扩充行满秩模型的等价。 -/
@[blueprint "reduction.stack"
  (title := /-- 01.03.02 §3.3 输出独立与堆叠满秩 -/)
  (statement := /-- 在$\operatorname{rank}C=p$ 下，输出独立实例与固定块扩为 $[L_0;C]$ 的满秩像实例之间存在双向可接受解归约。 -/)
  (proof := /-- 新增输出行及其右乘像被 $[CA;C]$ 吸收，扩充满秩恰等价于输出独立。逆向只对堆叠像删行，两个方向保留自由块及其最小行数。 -/)
  (hasProof := true) (latexEnv := "proposition")]
theorem io_equiv_full {n p r0 : ℕ} :
    ModelEquiv
      (fun I : IOInstances n p r0 => Candidate I.val)
      (fun J : FullStackInstances n p r0 => Candidate J.val)
      (fun I : IOInstances n p r0 => AcceptSet .io I.val)
      (fun J : FullStackInstances n p r0 => AcceptSet .full J.val) := by
  -- 01.03.02.3：两个方向由 acceptSet_io_eq_full_stack 给出；
  -- 前向映射为 ioToFullStack，反向映射为 fullStackToIO。
  classical
  refine ⟨⟨?_⟩, ⟨?_⟩⟩
  · refine
      { toInst := ioToFullStack
        toSol := fun _ x => x
        nonempty_iff := ?_
        maps_acceptable := ?_ }
    · intro I
      have h := acceptSet_io_eq_full_stack I.val I.2
      show (AcceptSet .full (stackData I.val)).Nonempty ↔ (AcceptSet .io I.val).Nonempty
      rw [← h]
    · intro I x hx
      have h := acceptSet_io_eq_full_stack I.val I.2
      change x ∈ AcceptSet .full (stackData I.val) at hx
      rw [← h] at hx
      exact hx
  · refine
      { toInst := fullStackToIO
        toSol := fun _ x => x
        nonempty_iff := ?_
        maps_acceptable := ?_ }
    · intro J
      have h := acceptSet_io_eq_full_stack (unstackData J.val) J.2.1
      have hJ : AcceptSet .full J.val =
          AcceptSet .full (stackData (unstackData J.val)) := by
        conv_lhs => rw [J.2.2]
      show (AcceptSet .io (unstackData J.val)).Nonempty ↔ (AcceptSet .full J.val).Nonempty
      rw [hJ, h]
    · intro J x hx
      have h := acceptSet_io_eq_full_stack (unstackData J.val) J.2.1
      have hJ : AcceptSet .full J.val =
          AcceptSet .full (stackData (unstackData J.val)) := by
        conv_lhs => rw [J.2.2]
      change x ∈ AcceptSet .io (unstackData J.val) at hx
      rw [h] at hx
      rw [hJ]
      exact hx

-- 用原定理检查独立陈述的完整类型。
example : io_equiv_full_statement := @io_equiv_full

/-- Claim 01.03.02.4：行满秩模型与规定行模型的等价。 -/
@[blueprint "reduction.slot"
  (title := /-- 01.03.02 §3.4 满秩与规定行 -/)
  (statement := /-- 在$\operatorname{rank}L_0=r_0$ 下，满秩实例与同数据的普通实例之间存在双向可接受解归约。 -/)
  (proof := /-- 忘去满秩条件保留有效性。反向在最小行数处，若秩不足则可选行压缩，矛盾，两个方向保留自由块及其最小行数。 -/)
  (hasProof := true) (latexEnv := "proposition")]
theorem full_equiv_slot {n p r0 : ℕ} :
    ModelEquiv
      (fun I : FullInstances n p r0 => Candidate I.val)
      (fun I : FullInstances n p r0 => Candidate I.val)
      (fun I : FullInstances n p r0 => AcceptSet .full I.val)
      (fun I : FullInstances n p r0 => AcceptSet .slot I.val) := by
  -- 01.03.02.4：两个方向的可接受集相等性由 acceptSet_full_eq_slot 给出。
  classical
  have h1 : ∀ I : FullInstances n p r0,
      AcceptSet .slot I.val = AcceptSet .full I.val := by
    intro I
    exact (acceptSet_full_eq_slot I.val I.2).symm
  have h2 : ∀ I : FullInstances n p r0,
      AcceptSet .full I.val = AcceptSet .slot I.val := by
    intro I
    exact acceptSet_full_eq_slot I.val I.2
  exact ⟨⟨modelReduction_of_accept_eq h1⟩, ⟨modelReduction_of_accept_eq h2⟩⟩

-- 用原定理检查独立陈述的完整类型。
example : full_equiv_slot_statement := @full_equiv_slot

/-- Claim 01.03.02.5：仅需考虑固定行块为 `[L₀;C]` 的规定行模型。 -/
@[blueprint "reduction.compose"
  (title := /-- 01.03.02 §3.5 仅需规定行 -/)
  (statement := /-- 在$\operatorname{rank}C=p,\ \operatorname{rank}L_0=r_0,\ \operatorname{rank}[C;L_0]=p+r_0$ 下，输出独立实例与固定块扩为 $[L_0;C]$ 的普通像实例之间存在双向可接受解归约。 -/)
  (proof := /-- 先堆叠输出，联合秩假设确保新固定块满行秩，再在最小行数处消去满秩约束，两个方向保留自由块及其最小行数。 -/)
  (hasProof := true) (latexEnv := "theorem")]
theorem onlySlotNeeded {n p r0 : ℕ} :
    ModelEquiv
      (fun I : OnlySlotInstances n p r0 => Candidate I.val)
      (fun J : SlotStackInstances n p r0 => Candidate J.val)
      (fun I : OnlySlotInstances n p r0 => AcceptSet .io I.val)
      (fun J : SlotStackInstances n p r0 => AcceptSet .slot J.val) :=
  -- 01.03.02.5：直接引用 Internal/Equivalence 中预先构造的两个方向归约。
  ⟨⟨onlyToSlotStackReduction⟩, ⟨slotStackToOnlyReduction⟩⟩

-- 用原定理检查独立陈述的完整类型。
example : onlySlotNeeded_statement := @onlySlotNeeded

end Q1.Observer.Reductions
