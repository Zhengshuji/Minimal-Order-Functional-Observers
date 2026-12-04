# TODO_LEAN：06.03.04 原始阶数范围的 DEC、OPT、FIND

**当前状态**：已有 `truncateSlotMinimum`、`truncate_some_iff`、`truncate_minimum_spec`。可独立完成见证保留和有界正确性；位成本依赖 06.03.03，独立行约定依赖 06.03.02。

## 可检查的 Lean 目标

`Witness q` 是给定阶的见证类型，`good q w` 可实例化为原始秩条件。先做泛型截断接口。

~~~lean
import Q1.All

set_option autoImplicit false

open Q1.Section06_Kronecker.Subsection03_RowSlotComplexity.RowSlotComplexity060304

namespace TruncateDraft
def truncateWitness {Witness : ℕ → Type*} (n : ℕ)
    (result : Option (Sigma Witness)) : Option (Sigma Witness) :=
  result.bind (fun x => if x.1 ≤ n then some x else none)

-- 1. truncateWitness_some_iff
#check (fun {Witness : ℕ → Type*} (n : ℕ) (x y : Sigma Witness) =>
  truncateWitness n (some x) = some y ↔ x.1 ≤ n ∧ x = y)

-- 2. truncateWitness_order_commutes
#check (fun {Witness : ℕ → Type*} (n : ℕ) (s : Option (Sigma Witness)) =>
  (truncateWitness n s).map Sigma.fst = truncateSlotMinimum n (s.map Sigma.fst))

-- 3. truncateWitness_spec
#check (fun {Witness : ℕ → Type*} (P : ℕ → Prop) (good : ∀ q, Witness q → Prop)
    (n : ℕ) (s : Option (Sigma Witness))
    (_ : match s with
      | none => ∀ k, ¬ P k
      | some x => P x.1 ∧ good x.1 x.2 ∧ ∀ k, P k → x.1 ≤ k) =>
  match truncateWitness n s with
  | none => ∀ k ≤ n, ¬ P k
  | some x => x.1 ≤ n ∧ P x.1 ∧ good x.1 x.2 ∧ ∀ k ≤ n, P k → x.1 ≤ k)
end TruncateDraft
~~~

## 实施顺序

1. 目标 1 拆 `x.1≤n` 后用 `simp [truncateWitness, h]`。目标 2 先 `cases s` 再分支。可直接 `rw` 阶投影的交换等式，把 OPT 截断交给现有 `truncate_minimum_spec`。
2. 目标 3 从成功分支复用前两条，并沿用原见证附带的 `good`。失败分支用 `truncate_minimum_spec` 证明窗口内无解，或直接从最小性和 `x.1>n` 反证。
3. 原始行槽问题的见证实例化可令 `Witness q := Matrix (Fin (q-r₀)) (Fin n) ℚ`，把 `r₀≤q`、正确的行数及全部复频率秩条件放进 `good` 或返回子类型。独立行的阶谱可有空档，实例化时用 06.03.02 的区间筛选和所有可达维数。位账本只增加一次阶比较及返回现成见证的开销，前驱无界算法的位界须先闭合。

## 类型与验收

`Sigma Witness` 保证每个矩阵与自身阶绑定。用 `Option.some.inj` 比较整体见证，避免先对阶使用 `subst` 产生矩阵类型的强制转换。

~~~bash
cd lean
lake build Q1.Section06_Kronecker.Subsection03_RowSlotComplexity.R06_03_04_RowSlotComplexity.Main
~~~

对最终声明检查 `#print axioms`，预期只含标准公理的子集。正文和登记分别记录截断正确性与依赖无界算法的位复杂度。
