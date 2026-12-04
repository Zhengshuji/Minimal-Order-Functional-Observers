# TODO_LEAN：06.01.01 Kronecker 右块定位

**当前状态**：已验证输出注入在压缩核上的不变性，以及已知原像等式时的核包含。优先接共享行对映射和原像、维数账本。右块定位最终仍依赖纸面 §3.1 的 KCF 和可观测链证明。

## 可检查的中间目标

每条 `#check` 末尾为待证命题。第 4 条单独检查可观测链计数，链分解及其与右指标的对应仍需来源证明。

~~~lean
import Q1.All

set_option autoImplicit false
open Matrix Module
open Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion
open Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.AttainablePairs

namespace RightBlockDraft
variable {K : Type*} [Field K] {n k : ℕ}
variable (N : Matrix (Fin n) (Fin k) K) (A : Matrix (Fin n) (Fin n) K)
local notation "M" => rowPairMatrix N A

-- 1. range_rowPair
#check (LinearMap.range ((Matrix.vecMulLinear M)) = rowSpace M)

-- 2. comap_map_observable  (核包含必须另证)
#check (fun (O : Submodule K (Fin n → K)) (_ : LinearMap.ker (Matrix.vecMulLinear M) ≤ O) =>
  (O.map (Matrix.vecMulLinear M)).comap (Matrix.vecMulLinear M) = O)

-- 3. finrank_map_observable
#check (fun (O : Submodule K (Fin n → K)) (_ : LinearMap.ker (Matrix.vecMulLinear M) ≤ O) =>
  finrank K ↥(O.map (Matrix.vecMulLinear M)) + finrank K ↥(LinearMap.ker (Matrix.vecMulLinear M)) = finrank K ↥O)

def chainRank (ν : List ℕ) (i : ℕ) : ℕ := (ν.map (fun l => min i l)).sum
def chainIncrement (ν : List ℕ) (i : ℕ) : ℕ := chainRank ν i - chainRank ν (i - 1)

-- 4. chain_increment_difference
#check (fun (ν : List ℕ) (a : ℕ) =>
  chainIncrement ν (a + 2) - chainIncrement ν (a + 3) = (ν.filter (· = a + 2)).length)
end RightBlockDraft
~~~

## 实施顺序

1. `rowPairMatrix` 从 `R00_02_01_AttainablePairs.MatrixBridge` 引入。用 `Q1.Tools.RowSpace.range_eq_rowSpace` 和 `Matrix.vecMulLinear_apply`。等式左边用 `Fin k ⊕ Fin k`；需要投影时再经 `LinearEquiv.sumArrowLequivProdArrow` 拆成两块。
2. 原像正向从 `Submodule.mem_map` 取 `y∈O` 且 `ρ y=ρ x`，再用 `x-y∈ker ρ≤O`，以 `O.add_mem` 收束。逆向直接选 `x`。给定此等式也可用本文件的 `kernel_le_of_preimage`。
3. 对限制映射 `ρ.comp O.subtype` 用 `LinearMap.finrank_range_add_finrank_ker`。值域用 `LinearMap.range_comp`，核用 `LinearMap.ker_comp` 和 `Submodule.comapSubtypeEquivOfLe`，代入第 2 步所需的核包含。
4. 对第 4 个目标先证正索引处的 `chainIncrement ν i = (ν.filter (i ≤ ·)).length`，按 `List` 归纳。由于 `Nat.sub` 截断，在用 `omega` 前记录 `chainRank ν (i-1) ≤ chainRank ν i`。接着按链长与 `a+2` 比较。形式化右指标时再接纸面 G3 的可观测链对应，单独证明不存在指标零的右块。
5. KCF 接口要给出域、左右基变换、源与目标的同一块分解。定位用限制铅笔在全复频率满射排除非右块，连同可观测像本身可行以及反向包含，最后得到最大空间。当前已证的输出注入等式可用于状态坐标化，KCF 与截断核坐标恢复的桥仍需建立。

~~~bash
cd lean
lake build Q1.Section06_Kronecker.Subsection01_GeometricReduction.R06_01_01_GeometricReduction.Main
~~~

先对前三个线性接口检查标准公理。若以显式块数据作为前提，最终声明和成果登记均保留该条件。
