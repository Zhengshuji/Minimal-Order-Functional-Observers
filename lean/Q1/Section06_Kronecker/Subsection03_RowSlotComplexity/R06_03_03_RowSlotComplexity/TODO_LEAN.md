# TODO_LEAN：06.03.03 行槽算法的位复杂度

**当前状态**：`bitBudget` 和 `budget_add` 只验证自然数账本的加法。实际有理算法的表示、成本与跨轮高度需要实例化。

## 可检查的中间目标

这里先固定纯成本代数。每个成本参数须由一个具体过程的位成本证明给出。

~~~lean
import Q1.All

set_option autoImplicit false
open Q1.Section06_Kronecker.Subsection03_RowSlotComplexity.RowSlotComplexity060303

namespace BitAccountDraft
-- 1. sum_calls_le
#check (fun (cost : List ℕ) (B : ℕ) (_ : ∀ c ∈ cost, c ≤ B) =>
  cost.sum ≤ cost.length * B)

-- 2. bitBudget_mono_input
#check (fun (c n h n' h' : ℕ) (_ : n ≤ n') (_ : h ≤ h') =>
  bitBudget c n h ≤ bitBudget c n' h')

-- 3. compose_with_output_budget
#check (fun (prep solve lift emit c₁ c₂ c₃ c₄ n h : ℕ)
    (_ : prep ≤ bitBudget c₁ n h) (_ : solve ≤ bitBudget c₂ n h)
    (_ : lift ≤ bitBudget c₃ n h) (_ : emit ≤ bitBudget c₄ n h) =>
  prep + solve + lift + emit ≤ bitBudget (c₁ + c₂ + c₃ + c₄) n h)
end BitAccountDraft
~~~

## 实施顺序

1. 目标 1 对 `cost` 用 `List` 归纳，拆表头和尾表的上界，以 `Nat.succ_mul` 再用 `omega`。目标 2 用 `Nat.pow_le_pow_left` 与乘法单调性。目标 3 重复 `R06_03_03_RowSlotComplexity.Main.budget_add`，逐项用 `Nat.add_le_add`。
2. 用 Section 02 的 `R02_04_01_RationalBasis.BitLen`、`InputLen` 对齐输入和输出有理矩阵的表示。先对固定型判定（引理 73A）独立记录原矩阵、参考子式、平方自由因子与加边子式的高度。原始查询矩阵可重算时，用原始高度支配每次查询，避免逐轮把上轮输出高度重复代入。
3. 异常频率节点的账本要区分根因子真分裂和主元升级。真分裂用各叶因子的次数和守恒；升级用每条分支的秩上界。分别给出子式、gcd、因式处理和重启的调用次数与单次成本。
4. 接 06.02.03 的 DP 与回溯、06.03.01 的行槽公式、06.03.02 的矩阵提升。FIND 最后单独证明输出高度和编码长度，再接目标 3。若现阶段单项只得到定性多项式界，明确保留其指数和常数参数。使用固定指数 `17` 的账本需每个子程序有同一基线的数值估计。

## 类型和验收

位成本用 `ℕ`，矩阵维数、每项最大系数位长、总输入长度是三个不同的量。下界或最大值的转换放在子程序组合之前。

~~~bash
cd lean
lake build Q1.Section06_Kronecker.Subsection03_RowSlotComplexity.R06_03_03_RowSlotComplexity.Main
~~~

分别运行账本引理和最终成本定理的 `#print axioms`。验收记录各子程序的正确性、调用次数、高度和输出长度所依赖的声明。
