# TODO_LEAN：06.01.01 Kronecker 右块定位

**当前状态**：有限观测滤过、公共核的行空间零化子、可观测压缩像的可行性与最大性、原像与维数公式以及固定行必要筛选已验证。

**待接**：从 KCF 的严格等价证明该最大像对应右块之和，并把可观测链与右最小指标、可计算的标准块坐标接合。

本轮声明为 `observable_shift_sup`、`observablePair_feasible`、`ker_rowCompression_eq_rowSpace`、`eq_bot_of_all_shift_images`、`le_of_all_compressed_shift_images`、`observablePair_maximal`、`matrixObservable_contains_compression_kernel`、`matrixObservablePairs_feasible`、`le_matrixObservablePairs_of_spectral`、`observableStage_finrank_eq`、`matrixObservablePairs_preimage`、`matrixObservable_eq_finite_rowSpan`、`matrixObservablePairs_finrank_add_ker`、`prescribedPair_le_matrixObservablePairs`。

## 可检查的中间目标

目标 1–4 已实现并验证；`chainIncrement_eq_count`、块重数公式 `blockCount_eq_increment_diff` 与共轭分拆恒等式 `sum_min_filter_card`（`r_K = Σ_i min(K, ν_i)`）已在 `ChainIncrement.lean` 中形式化。链分解与右指标、KCF 的对应仍未完成；右块候选链 `rightKernelChain`（`K_0=0`、`K_{n+1}=A^{-1}(B K_n)`）及其单调性已在 `RightBlockChain.lean` 中形式化，稳定性 `rightKernelChain_eq_of_stable` 与像恒等式 `rightKernelChain_map_succ` 也已形式化；稳定极限 `rightKernelLimit`（`⨆ K_n`）及其与稳定步相等也已形式化；可达子空间 `reachable` 及其最小不变性已形式化；PBH 硬方向 `exists_range_ne_top_of_reachable_ne_top` 已形式化（可达 ≠ ⊤ ⇒ 存在 μ 使 `range(μI−C) ⊔ range D ≠ ⊤`）；截面 `secA`、核分解 `kernelPart`、`C=B∘S`、`D=B|_ker A` 与分解恒等式 `B_eq_D_add_C` 已形式化；迭代可达 `reachableIter`（`R_0=⊥`、`R_{n+1}=im D ⊔ C(R_n)`）及其与 `reachable` 的相等已形式化；`A K_{n+1} = B K_n` 已形式化（`map_A_chain_succ`）；`B K_n = im D ⊔ C(A K_n)`（`map_B_chain_eq`，`n≥1`）已形式化；常秩 ⇒ `reachable = ⊤` 已形式化（`reachable_eq_top_of_forall_range`）；**主定理、实例化、`ρ^{-1}`、κ、`b+a_Σ≤n` 与块重数（链侧）均已形式化**；`L_a` 模型链 `modelChain` 及其单调性/端点/非平凡性（`modelChain_ne_bot`、`modelChain_eq_bot_iff`）已形式化。剩余：模型链与 `rightKernelChain` 的相等（`Fin` 索引的 `i.castSucc`/`i.succ` 对齐仍在处理）、维数公式 `dim K_j = min(j,a+1)`，以及标准块坐标的有理商基（后者属 06.01.02）。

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
