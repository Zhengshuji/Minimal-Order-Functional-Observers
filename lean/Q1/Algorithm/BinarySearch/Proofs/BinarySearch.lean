import Architect
import Q1.Observer.Optimization.Main
import Q1.Algorithm.BinarySearch.Internal.BinarySearch
import Q1.Algorithm.BinarySearch.Proofs.Monotonicity

namespace Q1.Algorithm.BinarySearch

open Q1.Observer.Model
open Q1.Observer.Optimization

@[blueprint "search.bisection"
  (title := /-- 01.02.03 §3.5 一般二分与调用界 -/)
  (statement := /-- 对单调布尔谓词与自然数窗口 $[a,b]$，二分无结果当且仅当窗内无真值，否则返回首个真值位置，调用次数至多 $1+\lceil\log_2(\max(b-a,0)+1)\rceil$。 -/)
  (proof := /-- 空窗直接结束，右端为假时由单调性排除整窗。否则保留含首个真值的半区，每步区间长度至多为原长一半向上取整。 -/)
  (hasProof := true) (latexEnv := "theorem")]
theorem boundedBinarySearch_spec (accept : ℕ → Bool) (lo hi : ℕ)
    (hmono : ∀ {x y}, x ≤ y → accept x = true → accept y = true) :
    ((boundedBinarySearch accept lo hi).1 = none ↔
      ¬ ∃ x, lo ≤ x ∧ x ≤ hi ∧ accept x = true) ∧
    (∀ m, (boundedBinarySearch accept lo hi).1 = some m →
      lo ≤ m ∧ m ≤ hi ∧ accept m = true ∧
        ∀ x, lo ≤ x → x < m → accept x = false) ∧
    (boundedBinarySearch accept lo hi).2 ≤ Nat.clog 2 (hi - lo + 1) + 1 := by
  -- 4.5 调用次数：燃料取 Nat.clog 2 (hi - lo + 1)，Nat.le_pow_clog 说明该燃料足够；
  -- 一般单调谓词的二分规格和停止性见 Internal/BinarySearch.lean。
  exact boundedSearch_spec accept _ lo hi hmono
    (lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_pow_clog (by decide) _))

-- 01.02.03.5 · 用原定理检查独立陈述的完整类型。
example : boundedBinarySearch_spec_statement := @boundedBinarySearch_spec

/-- Claim 01.02.03.5：窗口二分返回窗口内最小可行行数或失败，并给出调用次数界。 -/
@[blueprint "search.oracle"
  (title := /-- 01.02.03 §3.5 规定行判定器 -/)
  (statement := /-- 若 $r_0\le a$ 且判定器恰判定可行性，则自然数窗口 $[a,b]$ 内返回最小可行行数，无解恰返回空，调用次数至多 $1+\lceil\log_2(\max(b-a,0)+1)\rceil$。 -/)
  (proof := /-- 可行性蕴含行数下界，补零给出单调性。代入一般二分规格。 -/)
  (hasProof := true) (latexEnv := "theorem")]
theorem binarySearchMINDEC_spec {n p r0 : ℕ} (D : SystemData n p r0)
    (accept : ℕ → Bool) {lo hi : ℕ} (hlo : r0 ≤ lo)
    (haccept : ∀ q, accept q = true ↔ DEC D q) :
    ((binarySearchMINDEC accept lo hi).1 = none ↔
      ¬ ∃ q, lo ≤ q ∧ q ≤ hi ∧ DEC D q) ∧
    (∀ m, (binarySearchMINDEC accept lo hi).1 = some m →
      lo ≤ m ∧ m ≤ hi ∧ DEC D m ∧
        ∀ q, lo ≤ q → q < m → ¬ DEC D q) ∧
    (binarySearchMINDEC accept lo hi).2 ≤ Nat.clog 2 (hi - lo + 1) + 1 := by
  -- 4.5 可靠性与完备性：先用 01.02.03.3 的饱和性把 accept 化为单调谓词。
  have hmono : ∀ {x y}, x ≤ y → accept x = true → accept y = true := by
    intro x y hxy hx
    have hx' : DEC D x := (haccept x).mp hx
    have hxr : r0 ≤ x := hx'.1
    exact (haccept y).mpr (DEC_saturation D hxr hx' (by omega))
  -- 4.5：调用一般单调谓词的二分搜索规格。
  have hspec := boundedBinarySearch_spec accept lo hi hmono
  -- 4.5：分别核对无解分支、成功分支的最小性和调用次数界。
  refine ⟨?_, ?_, hspec.2.2⟩
  -- 4.5 无解分支：none 当且仅当窗口内没有 DEC 可行行数。
  · rw [binarySearchMINDEC]
    rw [hspec.1]
    constructor
    · intro h; rintro ⟨q, hqlo, hqhi, hq⟩
      exact h ⟨q, hqlo, hqhi, (haccept q).mpr hq⟩
    · intro h; intro hx
      obtain ⟨q, hqlo, hqhi, hq⟩ := hx
      exact h ⟨q, hqlo, hqhi, (haccept q).mp hq⟩
  -- 4.5 成功分支：返回 m 在窗口内、DEC m 为真，且窗口内更小的行数均不可行。
  · intro m hm
    have hm' := hspec.2.1 m (by simpa [binarySearchMINDEC] using hm)
    refine ⟨hm'.1, hm'.2.1, (haccept m).mp hm'.2.2.1, ?_⟩
    intro q hqlo hqm hq
    have hfalse : accept q = false := hm'.2.2.2 q hqlo hqm
    have htrue : accept q = true := (haccept q).mpr hq
    rw [htrue] at hfalse
    exact Bool.noConfusion hfalse

-- 01.02.03.5 · 用原定理检查独立陈述的完整类型。
example : binarySearchMINDEC_spec_statement := @binarySearchMINDEC_spec

end Q1.Algorithm.BinarySearch
