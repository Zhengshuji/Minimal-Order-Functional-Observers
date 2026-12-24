import Architect
import Q1.Algorithm.BinarySearch.Definitions
import Q1.Observer.Optimization.Definitions

namespace Q1.Observer.Search
open Q1.Observer.Model Q1.Observer.Optimization
open Q1.Algorithm.BinarySearch

/-- 对 `DEC` oracle 的窗口最小可行行数二分。 -/
@[blueprint "def.binarySearchMINDEC"
  (title := /-- 01.02.04 §3.1 行数搜索 -/)
  (statement := /-- 以判定器为输入，返回窗口二分的可选行数与调用次数。 -/)
  (hasProof := false) (latexEnv := "definition")]
def binarySearchMINDEC (accept : ℕ → Bool) (lo hi : ℕ) : Option ℕ × ℕ :=
  boundedBinarySearch accept lo hi

/-- 先排除空区间。直接截断负上界会把空区间变成 [0,0]。 -/
@[blueprint "def.integerSearch"
  (title := /-- 01.02.04 §3.1 整数窗口 -/)
  (statement := /-- 输入整数窗口 $[a,b]$ 与行数判定器，要求 $a\ge r_0$ 且判定器正确。若 $b<a$ 或右端不可行则返回空。否则反复取中点，判定为真时将右端收至中点，为假时将左端移至中点的后继。两端重合时返回该行数。另记录判定次数。 -/)
  (hasProof := false) (latexEnv := "algorithm")]
def integerSearch (accept : ℕ → Bool) (a b : ℤ) : Option ℕ × ℕ :=
  if b < a then (none, 0) else binarySearchMINDEC accept a.toNat b.toNat


end Q1.Observer.Search
