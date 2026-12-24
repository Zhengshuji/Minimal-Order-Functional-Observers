import Architect
import Q1.Observer.Model.Definitions

/-!
`Q1/Observer/RowSlots/Definitions.lean`

01.02.01 的定义层：规定行模型与有界/无界行槽模型族。
-/

/-!
## 数学记号对照

| 纸面 | Lean | 说明 |
|---|---|---|
| $q$ | `q : ℕ` | 总行数 |
| $(q^-,q^+)$ | `W.lo`, `W.hi`（`BoundedWindow r0`） | 满足 $r_0\le q^-\le q^+$ |
| 规定行模型 | `RowSlotModel D q` | 字段 `R` 与 `valid : ValidRowBlock D q R` |
| 行槽模型族 | `RowSlotFamily D` | 字段 `Q : Set ℕ` 与 `shape` |

约定：`RowSlotModel D q` 的 `valid` 包含 $r_0\le q$；当 $q<r_0$ 时存在自由行数计算截断为 0，但该设计类型为空。`Q` 只表示允许考察的行数，不保证存在可行设计；可行性由 `Nonempty (RowSlotModel D q)` 表示。
-/

namespace Q1.Observer.RowSlots

open Matrix
open Q1.Observer.Model

/-- 规定行模型的一个可行设计：自由行块与两条秩条件。 -/
@[blueprint "def.RowSlotModel"
  (uses := [ValidRowBlock])
  (title := /-- 01.02.01 §3.1 规定行模型 -/)
  (statement := /-- 在给定 $q$ 下记录自由块与其有效性证明。即使自然数减法截断，$q<r_0$ 时该类型也为空。 -/)
  (hasProof := false) (latexEnv := "definition")]
structure RowSlotModel {n p r0 : ℕ} (D : SystemData n p r0) (q : ℕ) where
  R : Matrix (Fin (q - r0)) (Fin n) ℝ
  valid : ValidRowBlock D q R

/-- 行槽模型族：参数集 `Q` 是一个行数区间或全体非负行数。 -/
@[blueprint "def.RowSlotFamily"
  (uses := [BoundedWindow])
  (title := /-- 01.02.01 §3.2 行槽族 -/)
  (statement := /-- 允许集 $Q$ 为有界窗口或 $[r_0,\infty)\cap\mathbb N$。允许考察的行数无需可行。 -/)
  (hasProof := false) (latexEnv := "definition")]
structure RowSlotFamily {n p r0 : ℕ} (D : SystemData n p r0) where
  Q : Set ℕ
  shape : (∃ W : BoundedWindow r0, Q = Set.Icc W.lo W.hi) ∨ Q = Set.Ici r0

end Q1.Observer.RowSlots
