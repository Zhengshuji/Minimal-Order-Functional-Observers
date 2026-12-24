import Architect
import Mathlib

namespace Q1.Algorithm.BinarySearch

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
@[blueprint "def.boundedBinarySearch"
  (title := /-- 01.02.04 §3.1 有界二分 -/)
  (statement := /-- 空窗直接失败，否则先测试右端点，再用 $\lceil\log_2(b-a+1)\rceil$ 步预算二分，同时记录判定次数。 -/)
  (hasProof := false) (latexEnv := "definition")]
def boundedBinarySearch (accept : ℕ → Bool) (lo hi : ℕ) : Option ℕ × ℕ :=
  boundedSearch accept (Nat.clog 2 (hi - lo + 1)) lo hi


end Q1.Algorithm.BinarySearch
