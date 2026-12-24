import Q1.Algorithm.BinarySearch.Definitions

namespace Q1.Algorithm.BinarySearch

/--
01.02.04.1 一般单调布尔谓词在自然数窗口上的二分搜索规格。

纸面：给定 $q\ge r_0$ 上向上封闭的 $\mathrm{DEC}$ 与窗口 $[q^-,q^+]$，返回窗口内最小可行行数或 $+\infty$。
形式化约定：Lean 用任意 `accept : ℕ → Bool` 与自然数窗口 `lo hi` 表述；不要求 $lo\ge r_0$，也没有把整数 $q^-$、$q^+$ 转换为自然数。`none` 表示窗口无解（纸面 $+\infty$）。
覆盖：单调谓词情形的完整性、最小性与调用次数界；不含整数窗口与负下界处理。
-/
abbrev boundedBinarySearch_spec_statement : Prop :=
  ∀ (accept : ℕ → Bool) (lo hi : ℕ)
    (hmono : ∀ {x y}, x ≤ y → accept x = true → accept y = true),
    ((boundedBinarySearch accept lo hi).1 = none ↔
      ¬ ∃ x, lo ≤ x ∧ x ≤ hi ∧ accept x = true) ∧
    (∀ m, (boundedBinarySearch accept lo hi).1 = some m →
      lo ≤ m ∧ m ≤ hi ∧ accept m = true ∧
        ∀ x, lo ≤ x → x < m → accept x = false) ∧
    (boundedBinarySearch accept lo hi).2 ≤ Nat.clog 2 (hi - lo + 1) + 1


end Q1.Algorithm.BinarySearch
