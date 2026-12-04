# TODO_LEAN：06.02.01 固定分裂型的选列判据

**当前状态**：有限子空间族的 `rado_iff` 已验证。待接点是具体评价像、最大紧集抽取，以及一次选定列参数后对全频率生效的证明。

## 可检查的 Lean 目标

`S` 表示一列允许的参数空间，`V` 表示该列在频率点的值所在空间。代码的 `#check` 末尾是待证命题。

~~~lean
import Q1.All

set_option autoImplicit false

open Module
open Q1.Section06_Kronecker.Subsection02_Combinatorics.ColumnSelection

namespace ColumnDraft
variable {K X ι S V : Type*} [Field K] [Fintype ι] [DecidableEq ι]
  [AddCommGroup S] [Module K S] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]
variable (ev : X → ι → S →ₗ[K] V) (x : X)

-- 1. exists_coeff_at_point_iff_hall
#check ((∃ c : ι → S, LinearIndependent K (fun i => ev x i (c i))) ↔
  ∀ J : Finset ι, J.card ≤ finrank K ↥(J.sup (fun i => (ev x i).range)))

-- 2. exists_greatest_tight
#check (fun (E : ι → Submodule K V)
    (_ : ∀ J : Finset ι, J.card ≤ finrank K ↥(J.sup E)) =>
  ∃ B : Finset ι, finrank K ↥(B.sup E) = B.card ∧
    ∀ J : Finset ι, finrank K ↥(J.sup E) = J.card → J ⊆ B)

-- 3. global_independence_implies_pointwise_hall
#check (fun (_ : ∃ c : ι → S, ∀ z : X,
    LinearIndependent K (fun i => ev z i (c i))) =>
  ∀ z : X, ∀ J : Finset ι,
    J.card ≤ finrank K ↥(J.sup (fun i => (ev z i).range)))

-- 4. global_of_bad_locus_polynomial  (P 的构造另证)
#check (fun {m : ℕ} (decode : (Fin m → K) → ι → S)
    (P : MvPolynomial (Fin m) K) (_ : ∃ t, MvPolynomial.eval t P ≠ 0)
    (_ : ∀ t z, ¬ LinearIndependent K (fun i => ev z i (decode t i)) →
      MvPolynomial.eval t P = 0) =>
  ∃ c : ι → S, ∀ z : X, LinearIndependent K (fun i => ev z i (c i)))
end ColumnDraft
~~~

## 实施顺序

1. 目标 1 使用 `R06_02_01_ColumnSelection.PinnedRado.rado_iff`，取子空间为 `LinearMap.range (ev x i)`。用 `LinearMap.mem_range`、`choose` 把独立代表拉回系数空间。目标 3 随即由每个点套用目标 1。
2. 目标 2 先在 `Finset.univ.powerset` 过滤所有紧集。空集是紧的，`PinnedTightSets.tight_union` 保持紧性。归纳对过滤后的有限族取并，每个紧集都包含在所得并内。建议先证明“有限族全紧则其并紧”，再取全族。
3. 06.01.02 提供具体评价映射后再接合逐点条件。对最大紧集的商空间复用 `hall_sup_of_tight`。对每个非空支撑使用实际的维数余量和异常主元分支构造坏集消失多项式。这里需先完成 §3.1 的闭包论证。目标 4 把这份欠缺作为显式假设，证明只需取 `P` 不消失的参数并反证。正式有理见证需保证所有因子在同一参数空间，并给出可用的有理点避免结论。

## 类型和验收

- 逐点定理用 `∀ z, ∃ c`。全局目标要求 `∃ c, ∀ z`。满秩在所有频率与无穷远处的检查必须沿用同一系数。
- 若每列参数空间不同，把共同的 `S` 换成 `S i`，参数为依赖函数 `∀ i, S i`。先通过目标 1 的逐点引理，避免在全局证明里第一次引入依赖索引。

~~~bash
cd lean
lake build Q1.Section06_Kronecker.Subsection02_Combinatorics.R06_02_01_ColumnSelection.Main
~~~

逐点、最大紧集和最终全局声明分别检查 `#print axioms`。全局结果在 06.01.02 和闭包证明接入后再登记。
