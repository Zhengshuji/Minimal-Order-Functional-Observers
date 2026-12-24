import Architect
import Q1.Observer.Search.Statements
import Q1.Observer.Search.Monotonicity.Main
import Q1.Algorithm.BinarySearch.Main

namespace Q1.Observer.Search
open Q1.Observer.Model Q1.Observer.Optimization
open Q1.Algorithm.BinarySearch

@[blueprint "search.oracle"
  (title := /-- 01.02.04 §3.1 规定行判定器 -/)
  (statement := /-- 若 $r_0\le a$ 且判定器恰判定可行性，则自然数窗口 $[a,b]$ 内返回最小可行行数，无解恰返回空，调用次数至多 $1+\lceil\log_2(\max(b-a,0)+1)\rceil$。 -/)
  (proof := /-- 可行性蕴含行数下界，补零给出单调性。代入一般二分规格。 -/)
  (hasProof := true) (latexEnv := "proposition")]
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

-- 01.02.04.1 · 用原定理检查独立陈述的完整类型。
example : binarySearchMINDEC_spec_statement := @binarySearchMINDEC_spec

@[blueprint "search.integer"
  (title := /-- 01.02.04 §3.1 整数窗口与调用界 -/)
  (statement := /-- 对整数 $r_0\le a$、任意整数 $b$ 和正确判定器，返回窗内最小可行自然数，空解集恰返回空，调用至多 $1+\operatorname{clog}_2(\max(b-a+1,0))$ 次，约定零的上取整对数为零。 -/)
  (proof := /-- 先排除倒置窗口，其余情形两个端点非负，转换为自然数保持次序和区间长度。 -/)
  (hasProof := true) (latexEnv := "proposition")]
theorem integerSearch_correct : integerSearch_correct_statement := by
  intro n p r0 D accept a b ha hdec
  dsimp only
  unfold integerSearch
  split
  · refine ⟨iff_of_true rfl ?_, ?_, Nat.zero_le _⟩
    · rintro ⟨q, h₁, h₂, _⟩
      omega
    · intro m hm
      cases hm
  · have h := binarySearchMINDEC_spec D accept (lo := a.toNat) (hi := b.toNat)
      (by omega) hdec
    have hlen : (b - a + 1).toNat = b.toNat - a.toNat + 1 := by omega
    have left (q : ℕ) : a ≤ (q : ℤ) ↔ a.toNat ≤ q := by omega
    have right (q : ℕ) : (q : ℤ) ≤ b ↔ q ≤ b.toNat := by omega
    simpa only [left, right, hlen] using h


end Q1.Observer.Search
