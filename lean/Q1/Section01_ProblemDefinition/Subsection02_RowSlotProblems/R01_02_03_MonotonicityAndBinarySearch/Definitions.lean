import Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.R01_02_02_ProblemDecomposition.Main

/-!
## 数学记号对照

| 纸面 | Lean | 说明 |
|---|---|---|
| $\mathrm{DEC}(q)$ | `DEC D q` | 命题版可行性 |
| $q^-$, $q^+$ | `lo`, `hi : ℕ` | Lean 接口只取自然数窗口；整数窗口的转换未编码 |
| 窗口外无解 | `none` | 纸面 $+\infty$ |
| 二分一步 | `bisectStep` | 中点更新 |
| 二分过程 | `bisect`, `boundedSearch`, `boundedBinarySearch` | 燃料/调用次数记录 |
| 行槽 MINDEC 二分 | `binarySearchMINDEC` | 调用 `boundedBinarySearch` |
| 补零行 | `zeroPadRows` | 单调性证明用的自由行扩充 |

约定：Lean 中的窗口上下界是 `ℕ`；原文的整数窗口若含负下界，尚未在定义层转换。调用次数用 `Nat.clog 2 (hi-lo+1)+1` 记录。
-/

namespace Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.MonotonicityAndBinarySearch

open Matrix
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion
open Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.SystemModel
open Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.ProblemDecomposition

/-- 给自由行块补一行零行。 -/
def zeroPadRows {r n : ℕ} (R : Matrix (Fin r) (Fin n) ℝ) :
    Matrix (Fin (r + 1)) (Fin n) ℝ :=
  Matrix.of (fun i j => if h : (i : ℕ) < r then R ⟨i, h⟩ j else 0)

end Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.MonotonicityAndBinarySearch

namespace Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.MonotonicityAndBinarySearch

open Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.SystemModel
open Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.ProblemDecomposition

/-- 中点二分一步。 -/
def bisectStep (accept : ℕ → Bool) (lo hi : ℕ) : ℕ × ℕ :=
  let mid := (lo + hi) / 2
  if accept mid then (lo, mid) else (mid + 1, hi)

/-- 在闭区间内二分，记录内部查询次数。 -/
def bisect (accept : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, lo, _ => (lo, 0)
  | fuel + 1, lo, hi =>
    if lo < hi then
      let next := bisectStep accept lo hi
      let result := bisect accept fuel next.1 next.2
      (result.1, result.2 + 1)
    else (lo, 0)

/-- 先检查右端点，再在区间内二分。 -/
def boundedSearch (accept : ℕ → Bool) (fuel lo hi : ℕ) : Option ℕ × ℕ :=
  if hi < lo then (none, 0)
  else if accept hi then
    let result := bisect accept fuel lo hi
    (some result.1, result.2 + 1)
  else (none, 1)

/-- 燃料取区间长度的对数。 -/
def boundedBinarySearch (accept : ℕ → Bool) (lo hi : ℕ) : Option ℕ × ℕ :=
  boundedSearch accept (Nat.clog 2 (hi - lo + 1)) lo hi

/-- 对 `DEC` oracle 的窗口最小可行行数二分。 -/
def binarySearchMINDEC (accept : ℕ → Bool) (lo hi : ℕ) : Option ℕ × ℕ :=
  boundedBinarySearch accept lo hi

end Q1.Section01_ProblemDefinition.Subsection02_RowSlotProblems.MonotonicityAndBinarySearch
