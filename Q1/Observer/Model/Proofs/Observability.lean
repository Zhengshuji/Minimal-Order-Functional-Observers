import Architect
import Q1.Observer.Existence.ObservableExtension
namespace Q1.Observer.Model

open Matrix
open Q1.LinearAlgebra.RowCore
variable {K : Type*} [Field K]

-- 在模型命名空间检查存在性模块的公开规格。
/-- 功能可观测时，存在一个可观测行空间等于 `O_C` 的可行设计，且总行数为
`r₀ + n₀ - rank L₀`。 -/
@[blueprint "observer.extension"
  (title := /-- 01.01.01 §3.7 指定空间的同一见证 -/)
  (statement := /-- 若 $n\ge1$ 且 $\operatorname{row}L_0\subseteq\mathcal O_C$，存在同一实自由块 $R$，恰有 $n_0-\operatorname{rank}L_0$ 行，使 $[L_0;R]$ 张成 $\mathcal O_C$ 且同时满足两条秩条件。 -/)
  (proof := /-- 在实域补齐缺少的基方向。复化后的空间 $V$ 对右乘 $A$ 封闭，故代数条件成立。对每个频率令 $N=V(\lambda I-A)+\operatorname{row}[CA;C]\subseteq V$。由 $uA=\lambda u-u(\lambda I-A)$ 知 $NA\subseteq N$。因 $N$ 包含输出行，得 $V\subseteq N$，故谱条件也成立。 -/)
  (hasProof := true) (latexEnv := "proposition")]
theorem exists_validRowBlock_of_functionalObservable {n p r0 : ℕ}
    (D : SystemData n p r0) (hn : 1 ≤ n) (hobs : functionalObservable D) :
    ∃ R : Matrix (Fin (observableDim D.A D.C - D.L0.rank)) (Fin n) ℝ,
      rowSpace (Matrix.fromRows D.L0 R) = observableRowSpace D.A D.C ∧
        rankConditionA D.C D.A (Matrix.fromRows D.L0 R) ∧
          rankConditionB D.C D.A (Matrix.fromRows D.L0 R) :=
  Q1.Observer.Existence.exists_validRowBlock_of_functionalObservable D hn hobs

-- 01.01.01.7 · 用原定理检查独立陈述的完整类型。
example : exists_validRowBlock_of_functionalObservable_statement := @exists_validRowBlock_of_functionalObservable

/-- 功能可观测时存在自由行数为 `n₀ - rank L₀` 的可行设计。 -/
@[blueprint "observer.free"
  (title := /-- 01.01.01 §3.7 自由行数 -/)
  (statement := /-- 若 $n\ge1$ 且功能可观测，则 $n_0-\operatorname{rank}L_0$ 个自由行可行。 -/)
  (proof := /-- 取可观测空间扩充见证，保留两条秩等式。 -/)
  (hasProof := true) (latexEnv := "proposition")]
theorem exists_feasibleFree_of_functionalObservable {n p r0 : ℕ}
    (D : SystemData n p r0) (hn : 1 ≤ n) (hobs : functionalObservable D) :
    FeasibleFree D (observableDim D.A D.C - D.L0.rank) :=
  Q1.Observer.Existence.exists_feasibleFree_of_functionalObservable D hn hobs

-- 01.01.01.7 · 用原定理检查独立陈述的完整类型。
example : exists_feasibleFree_of_functionalObservable_statement := @exists_feasibleFree_of_functionalObservable

/-- 功能可观测性的全局行数上界：存在行数为 `r₀ + n₀ - rank L₀` 的可行设计。 -/
@[blueprint "observer.total"
  (title := /-- 01.01.01 §3.7 总行数 -/)
  (statement := /-- 若 $n\ge1$ 且功能可观测，则总行数 $r_0+n_0-\operatorname{rank}L_0$ 可行。 -/)
  (proof := /-- 由子空间包含知固定块秩不超过 $n_0$，消去自然数截断后使用自由行见证。 -/)
  (hasProof := true) (latexEnv := "proposition")]
theorem exists_feasible_of_functionalObservable {n p r0 : ℕ}
    (D : SystemData n p r0) (hn : 1 ≤ n) (hobs : functionalObservable D) :
    Feasible D (r0 + observableDim D.A D.C - D.L0.rank) :=
  Q1.Observer.Existence.exists_feasible_of_functionalObservable D hn hobs

-- 01.01.01.7 · 用原定理检查独立陈述的完整类型。
example : exists_feasible_of_functionalObservable_statement := @exists_feasible_of_functionalObservable

/-- Claim 01.01.01.8：观测器阶不超过总行数。 -/
@[blueprint "order.bound"
  (title := /-- 01.01.01 §3.8 阶的上界 -/)
  (statement := /-- 任何 $q$ 行实矩阵的阶不超过 $q$。 -/)
  (proof := /-- 用矩阵秩的行数上界。 -/)
  (hasProof := true) (latexEnv := "proposition")]
theorem ord_le_rowCount {q n : ℕ} (L : Matrix (Fin q) (Fin n) ℝ) : ord L ≤ q := by
  rw [ord]
  simpa using Matrix.rank_le_card_height L

-- 01.01.01.8 · 用原定理检查独立陈述的完整类型。
example : ord_le_rowCount_statement := @ord_le_rowCount

/-- 阶等于行数当且仅当行满秩。 -/
@[blueprint "order.equality"
  (title := /-- 01.01.01 §3.8 等号条件 -/)
  (statement := /-- $q$ 行实矩阵的阶为 $q$ 当且仅当它满行秩。 -/)
  (proof := /-- 展开阶的定义。 -/)
  (hasProof := true) (latexEnv := "proposition")]
theorem ord_eq_rowCount_iff {q n : ℕ} (L : Matrix (Fin q) (Fin n) ℝ) :
    ord L = q ↔ L.rank = q := Iff.rfl

-- 01.01.01.8 · 用原定理检查独立陈述的完整类型。
example : ord_eq_rowCount_iff_statement := @ord_eq_rowCount_iff

end Q1.Observer.Model
