# TODO_LEAN：04.02.01 谱下界

**当前状态**：实空间全复频率的谱界、复数据见证版及自由行数上界已证明。复数据可直接复用 `spectral_extension_lower_bound_complex` 与 `spectral_lower_bound_of_DEC_witness_complex`。待完成的是矩阵复谱桥、相对维数桥和最小阶实例化。

## 接口与精确目标

下面代码可在临时文件中用当前工具链检查。每个 `#check` 的函数体是拟证命题，参数是它的 binder。目标名称写在注释里。

~~~lean
import Q1.All

set_option autoImplicit false

open Module
open Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion
open Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.AttainablePairs
open Q1.Section00_EquivalentReformulation.Subsection03_Projections.RowSpaceForm
open Q1.Section00_EquivalentReformulation.Subsection03_Projections.StructureBound
open Q1.Section04_MinimalOrder.Subsection01_MinimalOrderTheorem.MinimalOrder
open Q1.Section04_MinimalOrder.Subsection02_SpectralBounds.SpectralBounds040201
open Q1.Section03_ParametricComplexity.Subsection02_FixedOrder.PivotChart

section
variable {p r₀ r n k : ℕ}
variable (C : Matrix (Fin p) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
variable (L₀ : Matrix (Fin r₀) (Fin n) ℝ) (R : Matrix (Fin r) (Fin n) ℝ)
variable (N : Matrix (Fin n) (Fin k) ℝ)

local notation "L" => Matrix.fromRows L₀ R
local notation "W₀" => pairRowSpace (L₀ * N) (L₀ * A * N)
local notation "W" => pairRowSpace (L * N) (L * A * N)
noncomputable def lowerBound040201 (S : Submodule ℝ ((Fin k → ℝ) × (Fin k → ℝ))) : ℕ :=
  finrank ℝ ↥(pi1 S ⊔ pi2 S) + 1 - finrank ℝ ↥S

def realSpectral040201 {ι : Type*} [Fintype ι] (H HA : Matrix ι (Fin k) ℝ) : Prop :=
  ∀ z : ℂ, (z • H.map (algebraMap ℝ ℂ) - HA.map (algebraMap ℝ ℂ)).rank = H.rank

-- 1. relativeDim_pair_eq_matrix
#check (relativeDim W W₀ =
    relativeDim (rowSpace (L * rowPairMatrix N A)) (rowSpace (L₀ * rowPairMatrix N A)))

-- 2. fullSpectrum_pairBridge
#check (fun (_ : realSpectral040201 (L * N) (L * A * N)) =>
  ∀ z : ℂ, finrank ℂ ↥(piLam (K := ℂ) z (pairComplex W)) =
    finrank ℂ ↥(pi1 (K := ℂ) (pairComplex W)))

-- 3. spectral_lower_bound_of_real_witness
#check (fun (_ : W₀ ≠ ⊥) (_ : pi2 W ≤ pi1 W)
    (_ : realSpectral040201 (L * N) (L * A * N)) => lowerBound040201 W₀ ≤ r)

-- 4. spectral_lower_bound_at_minimum
#check (fun (h : ∃ t, DEC C A L₀ t) (_ : W₀ ≠ ⊥)
    (_ : ∃ Rmin : Matrix (Fin (minFreeRows C A L₀ h)) (Fin n) ℝ,
      let M := Matrix.fromRows L₀ Rmin
      let V := pairRowSpace (M * N) (M * A * N)
      pi2 V ≤ pi1 V ∧ realSpectral040201 (M * N) (M * A * N)) =>
    r₀ + lowerBound040201 W₀ ≤ qMin C A L₀ h)
end
~~~

## 证明顺序与可复用声明

1. **相对维数桥（已完成）**。`relativeDim_pair_eq_matrix` 已用 `finrank_rowSpace_mul_rowPairMatrix` 与 `Matrix.mul_assoc` 证明。
2. **矩阵复谱桥（已完成）**。`fullSpectrum_pairBridge` / `_fromRows` 已用 `complexPairPi`、`map_pairComplex_eq_pairRowSpace`、`pi1/piLam_pairComplex_bridge` 与 `rank_map_ofReal_general` 完成。原描述保留如下供追溯：在 `R00_03_01_RowSpaceForm.ProjectionComplex` 用 `rowPairComplexEquiv` 和 `map_complexifySubmodule_pairRowSpace` 把复化与逐项 cast 的行对空间接起来。在 `R00_03_02_StructureBound.RealComplex` 用 `pairComplex` 的定义把前者通过乘积重排。先证两个线性映射与 `π₁`、`πλ` 交换，再用 `LinearEquiv.finrank_map_eq`。矩阵端用 `R00_03_01_RowSpaceForm.Auxiliary` 的 `pi1_pairRowSpace`、`piLam_pairRowSpace`，再用 `Q1.Tools.RowSpace` 的 `rank_eq_finrank_rowSpace`。现有 `fullSpectrum` 的行索引固定为 `Fin q`。本草图先保留 `Sum` 行索引，接它时先重排两块矩阵。若只需最小阶实例，可先把桥的结论保留为具名 `hspec`。
3. **固定阶下界（已完成）**。`spectral_lower_bound_of_witness_hspec` 与无假设版 `spectral_lower_bound_of_real_witness` 已把 `lowerBound040201 W₀` 收到 `r`。
4. **最小阶（实见证版已完成）**。`qMin_lower_bound_of_real_witness` 已从最小自由行见证的 `hle` 与 `realSpectral040201` 推出 `r₀ + lowerBound W₀ ≤ qMin`。剩余：从实 `DEC` 的 `DEC_qMin` 见证得到全复频率 `realSpectral040201`（实 `DEC` 只给实频率，需要复域 `DEC` 接口）。

## 类型和边界

- 保留 `W₀ ≠ ⊥`。已有 `fixedRows_pairRowSpace_ne_bot` 只接受 `L₀ * N ≠ 0`，它是便利充分条件。若调用方已经给出 `W₀ ≠ ⊥`，直接传入。
- 泛型复空间的 `section` 沿用当前 `Main.lean` 的 `local instance (priority := 10000) instProdModule : Module ℂ (F × F) := Prod.instModule`。在定义之前固定该实例，避免 `pi1` 与 `pairRowSpace` 的子空间类型走不同的实例路径。
- 排查相对维数时都写清 `L * A * N` 和 `L * (A * N)` 的换算。自然数减法统一保留 `a + 1 - s₀`。

## 验收

~~~bash
cd lean
lake build Q1.Section04_MinimalOrder.Subsection02_SpectralBounds.R04_02_01_SpectralBounds.Main
~~~

对新声明运行 `#print axioms`，预期只出现 `propext`、`Classical.choice`、`Quot.sound` 的子集。核对正文 §3.2 的实见证及频率量词后更新成果登记。
