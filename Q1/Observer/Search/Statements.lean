import Q1.Observer.Search.Definitions
import Q1.Algorithm.BinarySearch.Statements

namespace Q1.Observer.Search
open Q1.Observer.Model Q1.Observer.Optimization
open Q1.Algorithm.BinarySearch

/--
01.02.04.1 规定行模型上 MINDEC 的二分搜索规格。

纸面：在窗口内用 $\mathrm{DEC}$ 二分求最小可行行数；无解输出 $+\infty$。
形式化约定：`accept q = true ↔ DEC D q`，`hlo : r0 ≤ lo`；`lo hi : ℕ` 为自然数窗口；`none` 表示窗口内无可行行数。Lean 不显式处理 $q^-<0$ 的整数转换。
覆盖：窗口判定、最小值与调用次数界；窗口外的全局最小性需结合上射线/饱和性。
-/
abbrev binarySearchMINDEC_spec_statement : Prop :=
  ∀ {n p r0 : ℕ} (D : SystemData n p r0)
    (accept : ℕ → Bool) {lo hi : ℕ} (hlo : r0 ≤ lo)
    (haccept : ∀ q, accept q = true ↔ DEC D q),
    ((binarySearchMINDEC accept lo hi).1 = none ↔
      ¬ ∃ q, lo ≤ q ∧ q ≤ hi ∧ DEC D q) ∧
    (∀ m, (binarySearchMINDEC accept lo hi).1 = some m →
      lo ≤ m ∧ m ≤ hi ∧ DEC D m ∧
        ∀ q, lo ≤ q → q < m → ¬ DEC D q) ∧
    (binarySearchMINDEC accept lo hi).2 ≤ Nat.clog 2 (hi - lo + 1) + 1

abbrev integerSearch_correct_statement : Prop :=
  ∀ {n p r0 : ℕ} (D : SystemData n p r0) (accept : ℕ → Bool)
    (a b : ℤ), (r0 : ℤ) ≤ a → (∀ q, accept q = true ↔ DEC D q) →
    let out := integerSearch accept a b
    (out.1 = none ↔ ¬ ∃ q : ℕ, a ≤ (q : ℤ) ∧ (q : ℤ) ≤ b ∧ DEC D q) ∧
    (∀ m, out.1 = some m → a ≤ (m : ℤ) ∧ (m : ℤ) ≤ b ∧ DEC D m ∧
      ∀ q : ℕ, a ≤ (q : ℤ) → q < m → ¬ DEC D q) ∧
    out.2 ≤ Nat.clog 2 (b - a + 1).toNat + 1


end Q1.Observer.Search
