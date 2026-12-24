import Architect
import Q1.Algorithm.BinarySearch.Internal.BinarySearch

namespace Q1.Algorithm.BinarySearch

@[blueprint "search.bisection"
  (title := /-- 01.02.04 §3.1 一般二分与调用界 -/)
  (statement := /-- 对单调布尔谓词与自然数窗口 $[a,b]$，二分无结果当且仅当窗内无真值，否则返回首个真值位置，调用次数至多 $1+\lceil\log_2(\max(b-a,0)+1)\rceil$。 -/)
  (proof := /-- 空窗直接结束，右端为假时由单调性排除整窗。否则保留含首个真值的半区，每步区间长度至多为原长一半向上取整。 -/)
  (hasProof := true) (latexEnv := "claim")]
theorem boundedBinarySearch_spec (accept : ℕ → Bool) (lo hi : ℕ)
    (hmono : ∀ {x y}, x ≤ y → accept x = true → accept y = true) :
    ((boundedBinarySearch accept lo hi).1 = none ↔
      ¬ ∃ x, lo ≤ x ∧ x ≤ hi ∧ accept x = true) ∧
    (∀ m, (boundedBinarySearch accept lo hi).1 = some m →
      lo ≤ m ∧ m ≤ hi ∧ accept m = true ∧
        ∀ x, lo ≤ x → x < m → accept x = false) ∧
    (boundedBinarySearch accept lo hi).2 ≤ Nat.clog 2 (hi - lo + 1) + 1 := by
  -- 4.1 调用次数：燃料取 Nat.clog 2 (hi - lo + 1)，Nat.le_pow_clog 说明该燃料足够；
  -- 一般单调谓词的二分规格和停止性见 Internal/BinarySearch.lean。
  exact boundedSearch_spec accept _ lo hi hmono
    (lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_pow_clog (by decide) _))

-- 01.02.04.1 · 用原定理检查独立陈述的完整类型。
example : boundedBinarySearch_spec_statement := @boundedBinarySearch_spec


end Q1.Algorithm.BinarySearch
