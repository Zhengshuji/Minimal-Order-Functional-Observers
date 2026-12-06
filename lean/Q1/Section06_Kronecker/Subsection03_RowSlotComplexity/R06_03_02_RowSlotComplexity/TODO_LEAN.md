# TODO_LEAN：06.03.02 三种阶数约定

**当前状态**：固定独立行的补基、输出独立空间区间、三种约定的矩阵充要性，以及给定准确可达维数表时的原始 q≤n 截断已验证。

**待接**：把原始实例代入有理压缩数据，并由 06.01.02、06.02.01 证明 DP 可达表的 hDims 前提。

## 已由现有声明覆盖的目标

- 目标 1 `exists_fromRows_basis_of_le` 已在 `Main.lean`。
- 目标 2 `slot_matrix_iff` 已由 `sandwich_criterion` 推出并加入 `Main.lean`。
- 目标 3 `output_independent_subspace_iff` 已在 `Main.lean`。
- 仍待：原始实例的 hDims 前提。卡点：需要把 06.01.02 的核丛约化与 06.02.01 的实际标架接入 DP 表，当前 Lean 只有抽象 `W` 与 `dimensions` 接口，尚无“DP 可达维数 = 实际可行维数”的桥。

## 可检查的 Lean 目标

`r` 是自由行数，`r₀+r` 是总行数。下面的局部谓词是拟采用的接口。每条 `#check` 末尾是实施接口。

~~~lean
import Q1.All

set_option autoImplicit false

open Module
open Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion
open Q1.Section06_Kronecker.Subsection03_RowSlotComplexity.RowSlotComplexity060302

namespace RowSlotDraft
variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
variable {r₀ r n p : ℕ}
variable (L₀ : Matrix (Fin r₀) (Fin n) K) (Cy : Matrix (Fin p) (Fin n) K)
variable (ρ : (Fin n → K) →ₗ[K] E) (W : Submodule K E)

def rankGuard (model : OrderConvention) (R : Matrix (Fin r) (Fin n) K) : Prop :=
  let L := Matrix.fromRows L₀ R
  match model with
  | .slot => True
  | .independentRows => L.rank = r₀ + r
  | .independentOutputs => (Matrix.fromRows Cy L).rank = p + (r₀ + r)

local notation "A₀" => rowSpace L₀
local notation "Y" => rowSpace Cy
local notation "κ" => finrank K (LinearMap.ker ρ)

-- 1. exists_fromRows_basis_of_le
#check (fun (X : Submodule K (Fin n → K)) (_ : A₀ ≤ X)
    (_ : L₀.rank = r₀) (_ : finrank K ↥X = r₀ + r) =>
  ∃ R : Matrix (Fin r) (Fin n) K, rowSpace (Matrix.fromRows L₀ R) = X ∧
    (Matrix.fromRows L₀ R).rank = r₀ + r)

-- 2. slot_matrix_iff  (也覆盖规定行有依赖的情况)
#check (fun (_ : Submodule.map ρ A₀ ≤ W) (_ : W ≤ LinearMap.range ρ) =>
  (∃ R : Matrix (Fin r) (Fin n) K, (rowSpace (Matrix.fromRows L₀ R)).map ρ = W) ↔
    finrank K ↥W - finrank K ↥(Submodule.map ρ A₀) ≤ r)

-- 3. output_independent_subspace_iff  (已通过固定输出守卫后的空间版)
#check (fun (_ : Y ≤ LinearMap.ker ρ) (_ : A₀ ⊓ Y = ⊥)
    (_ : Submodule.map ρ A₀ ≤ W) (_ : W ≤ LinearMap.range ρ) =>
  (∃ X : Submodule K (Fin n → K), A₀ ≤ X ∧ X.map ρ = W ∧
      X ⊓ Y = ⊥ ∧ finrank K ↥X = r₀ + r) ↔
    finrank K ↥A₀ + (finrank K ↥W - finrank K ↥(Submodule.map ρ A₀)) ≤ r₀ + r ∧
      (r₀ + r) + finrank K ↥Y ≤ finrank K ↥W + κ)

-- 4. accepts_iff_has_matrix  (三种阶数约定的共同入口)
#check (fun (model : OrderConvention) (_ : Y ≤ LinearMap.ker ρ)
    (_ : Submodule.map ρ A₀ ≤ W) (_ : W ≤ LinearMap.range ρ) =>
  acceptsDimension model (L₀.rank = r₀) ((Matrix.fromRows Cy L₀).rank = p + r₀)
    r₀ (finrank K ↥(Submodule.map ρ A₀)) (finrank K ↥W) κ p (r₀ + r) ↔
  ∃ R : Matrix (Fin r) (Fin n) K, (rowSpace (Matrix.fromRows L₀ R)).map ρ = W ∧
    rankGuard L₀ Cy model R)
end RowSlotDraft
~~~

## 实施顺序

1. **保留规定行并补基**。在 `X` 中提升原有行到子类型。由 `Matrix.rank_eq_finrank_span_row` 和满行秩证明它们线性无关。对 `Basis` 延拓，用剩余索引与 `Fin r` 建等价，依次取补基向量。验收时同时保留行空间等式和秩等式。另一条实现路线先取 `X/A₀` 的有限基并逐行提升，再用原规定行独立性证明拼接独立。
2. **行槽分支**。设 `W₀=Submodule.map ρ A₀`。从真实 `R` 用 `rowSpace_fromRows` 把像写成固定像与自由像的上确界，用维数上界推出 `dim W-dim W₀≤r`。逆向选商基，并从 `W≤range ρ` 逐行取原像，剩余槽补零。这里规定行可相关，原有 `slot_min_formula` 以 `dim A₀` 为起点，实例化时要把多出的固定槽计回 `r₀`。
3. **行满秩分支**。`R06_03_02_RowSlotComplexity.Main.rank_fromRows_lt_of_rank_lt` 排除规定行秩不足。秩足时用 `exists_independent_lift_iff ρ A₀ W`，再调用第 1 步。转回维数用 `rank_eq_finrank_rowSpace`。
4. **输出独立分支**。先从固定守卫得到 `rank Cy=p`、`rank L₀=r₀`、`A₀ ⊓ Y=⊥`，用 `rank_fromRows_le`、`rank_le_card_height` 和 `Submodule.finrank_sup_add_finrank_inf_eq`。对 `A₀ ⊔ Y` 调 `exists_independent_lift_iff`，像仍是固定像，目标维数为 `q + finrank K ↥Y`。再用 `pinned_lift_iff A₀ Y X'` 取得含 `A₀` 的 `q` 维补空间。由 `X ⊔ Y=X'` 和维数公式推出 `X ⊓ Y=⊥`。反向先取 `X ⊔ Y`，用相同维数公式和提升上界。必要性从最终拼接独立限制到固定输出行和固定观测器行，可先做一次行重排，将 `[Cy; L₀]` 摆到前缀后复用固定秩不足引理。
5. **DP 接合**。先对每个给定 `W` 验证第 4 个目标。把来自 06.03.01 的可达维数精确实例化后，再对所有 `w` 取存在量词。行满秩与输出独立需要整个可达维数集合。原始 `q≤n` 作为矩阵桥外层的独立条件。

## 类型与验收

- `Y` 在本文件表示输出行空间，`Cy` 是输出矩阵。夹逼证明中的原像记为 `W.comap ρ`。在转回 `p+q` 前先证明 `dim Y=p`。
- `Matrix.fromRows` 产生 `Sum` 行索引。按 `Fintype.card_sum` 化简，或用 `finSumFinEquiv` 重排。保留 `r₀+(w-s₀)≤q`，让 `s₀≤w` 显式进入 `omega`。
- 依赖模块为本目录的 `PinnedLift` 和 `R06_03_01_RowSlotOrder.SlotMinimum`。后者的抽象维数证明可用，DP 的具体几何接合单独验收。

~~~bash
cd lean
lake build Q1.Section06_Kronecker.Subsection03_RowSlotComplexity.R06_03_02_RowSlotComplexity.Main
~~~

对 `accepts_iff_has_matrix` 和输出独立空间引理运行 `#print axioms`，预期只依赖三条标准公理的子集。单独对 `r=0` 及规定行秩不足路径做陈述检查。
