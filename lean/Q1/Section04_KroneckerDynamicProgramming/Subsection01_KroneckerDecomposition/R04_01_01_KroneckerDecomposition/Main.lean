import Q1.Tools.LinearAlgebra.Subsection02_Subspaces.AttainablePairs.MatrixBridge
import Q1.Section04_KroneckerDynamicProgramming.Subsection01_KroneckerDecomposition.R04_01_01_KroneckerDecomposition.PinnedChains
import Mathlib
import Q1.Section04_KroneckerDynamicProgramming.Subsection01_KroneckerDecomposition.R04_01_01_KroneckerDecomposition.ChainIncrement
import Q1.Section04_KroneckerDynamicProgramming.Subsection01_KroneckerDecomposition.R04_01_01_KroneckerDecomposition.RightBlockChain
import Q1.Section04_KroneckerDynamicProgramming.Subsection01_KroneckerDecomposition.R04_01_01_KroneckerDecomposition.Reachable
import Q1.Section04_KroneckerDynamicProgramming.Subsection01_KroneckerDecomposition.R04_01_01_KroneckerDecomposition.SectionBridge
import Q1.Section04_KroneckerDynamicProgramming.Subsection01_KroneckerDecomposition.R04_01_01_KroneckerDecomposition.RightBlockModel
import Q1.Section04_KroneckerDynamicProgramming.Subsection01_KroneckerDecomposition.R04_01_01_KroneckerDecomposition.RightBlockProjection
import Q1.Section04_KroneckerDynamicProgramming.Subsection01_KroneckerDecomposition.R04_01_01_KroneckerDecomposition.BlockSummary

/-! 06.01.01 的证明起点。剩余步骤见同目录 TODO_LEAN.md。 -/

namespace Q1.Section04_KroneckerDynamicProgramming.Subsection01_KroneckerDecomposition.KroneckerDecomposition

theorem kernel_le_of_preimage {K E V : Type*} [Field K] [AddCommGroup E]
    [Module K E] [AddCommGroup V] [Module K V] (ρ : E →ₗ[K] V)
    (O : Submodule K E) (W : Submodule K V) (h : W.comap ρ = O) :
    LinearMap.ker ρ ≤ O := by
  rw [← h]
  intro x hx
  change ρ x ∈ W
  rw [LinearMap.mem_ker.mp hx]
  exact W.zero_mem

/-- 输出注入在 C 的零化子上保持压缩作用。 -/
theorem outputInjection_mul_annihilator {K : Type*} [Field K] {n p k : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin p) (Fin n) K)
    (J : Matrix (Fin n) (Fin p) K) (N : Matrix (Fin n) (Fin k) K)
    (hC : C * N = 0) : (A + J * C) * N = A * N := by
  rw [Matrix.add_mul, Matrix.mul_assoc J C N, hC, Matrix.mul_zero, add_zero]

/-- 对 C 已消失的列，第二层观测方程在输出注入前后等价。 -/
theorem outputInjection_annihilator_iff {K : Type*} [Field K] {n p k : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin p) (Fin n) K)
    (J : Matrix (Fin n) (Fin p) K) (N : Matrix (Fin n) (Fin k) K)
    (hC : C * N = 0) :
    (C * (A + J * C)) * N = 0 ↔ (C * A) * N = 0 := by
  rw [Matrix.mul_assoc, outputInjection_mul_annihilator A C J N hC, Matrix.mul_assoc]

open Module

/-- The image of the observable space recovers it under inverse image
as soon as the row-pair kernel is known to lie in it. -/
theorem comap_map_observable {K E V : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup V] [Module K V] (ρ : E →ₗ[K] V) (O : Submodule K E)
    (hker : LinearMap.ker ρ ≤ O) : (O.map ρ).comap ρ = O := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y, hy, he⟩ := Submodule.mem_map.mp hx
    have hz : x - y ∈ LinearMap.ker ρ := by
      rw [LinearMap.mem_ker, map_sub, he, sub_self]
    simpa using O.add_mem (hker hz) hy
  · intro x hx
    exact Submodule.mem_map.mpr ⟨x, hx, rfl⟩

/-- Rank–nullity for the restriction to the observable row space. -/
theorem finrank_map_observable {K E V : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup V] [Module K V] [FiniteDimensional K E]
    (ρ : E →ₗ[K] V) (O : Submodule K E) (hker : LinearMap.ker ρ ≤ O) :
    finrank K ↥(O.map ρ) + finrank K ↥(LinearMap.ker ρ) = finrank K ↥O := by
  have h := LinearMap.finrank_range_add_finrank_ker (ρ.comp O.subtype)
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp,
    (Submodule.comapSubtypeEquivOfLe hker).finrank_eq] at h
  exact h

/-- Rank of the length-`i` observable filtration for prescribed chain lengths. -/
def chainRank (ν : List ℕ) (i : ℕ) : ℕ := (ν.map (fun l => min i l)).sum

def chainIncrement (ν : List ℕ) (i : ℕ) : ℕ := chainRank ν i - chainRank ν (i - 1)

theorem chainRank_mono (ν : List ℕ) : Monotone (chainRank ν) := by
  intro i j hij
  induction ν with
  | nil => simp [chainRank]
  | cons l ν ih =>
    exact Nat.add_le_add (min_le_min hij le_rfl) ih

/-- A positive-step rank increment counts chains long enough to reach it. -/
theorem chainIncrement_eq_count (ν : List ℕ) {i : ℕ} (hi : 0 < i) :
    chainIncrement ν i = (ν.filter (fun l => i ≤ l)).length := by
  induction ν with
  | nil => simp [chainIncrement, chainRank]
  | cons l ν ih =>
    have hm := chainRank_mono ν (Nat.sub_le i 1)
    change chainRank ν i - chainRank ν (i - 1) = _ at ih
    by_cases h : i ≤ l
    · have hm₁ : i - 1 ≤ l := (Nat.sub_le i 1).trans h
      simp only [chainIncrement, chainRank, List.map_cons, List.sum_cons, min_eq_left h,
        min_eq_left hm₁, List.filter_cons, decide_eq_true h, if_pos, List.length_cons]
      change i + chainRank ν i - ((i - 1) + chainRank ν (i - 1)) =
        (ν.filter (fun l => i ≤ l)).length + 1
      omega
    · have hm₁ : l ≤ i - 1 := by omega
      have hm₂ : l ≤ i := by omega
      simp only [chainIncrement, chainRank, List.map_cons, List.sum_cons, min_eq_right hm₁,
        min_eq_right hm₂, List.filter_cons, decide_eq_false_iff_not.mpr h, if_false]
      change l + chainRank ν i - (l + chainRank ν (i - 1)) =
        (ν.filter (fun l => i ≤ l)).length
      omega

theorem chainIncrement_difference (ν : List ℕ) (a : ℕ) :
    chainIncrement ν (a + 2) - chainIncrement ν (a + 3) =
      (ν.filter (fun l => l = a + 2)).length := by
  rw [chainIncrement_eq_count ν (by omega : 0 < a + 2),
    chainIncrement_eq_count ν (by omega : 0 < a + 3)]
  have hmono (xs : List ℕ) : (xs.filter (fun l => a + 3 ≤ l)).length ≤
      (xs.filter (fun l => a + 2 ≤ l)).length := by
    induction xs with
    | nil => simp
    | cons l ls ih =>
      by_cases h : a + 3 ≤ l
      · have h' : a + 2 ≤ l := by omega
        simpa [h, h'] using Nat.succ_le_succ ih
      · by_cases h' : a + 2 ≤ l
        · simp [h, h']; omega
        · simpa [h, h'] using ih
  induction ν with
  | nil => simp
  | cons l ν ih =>
    have hlen := hmono ν
    by_cases he : l = a + 2
    · have h₁ : a + 2 ≤ l := by omega
      have h₂ : ¬ a + 3 ≤ l := by omega
      simp [he, h₁, h₂] at *
      omega
    · by_cases h₂ : a + 3 ≤ l
      · have h₁ : a + 2 ≤ l := by omega
        simp [he, h₁, h₂] at *
        omega
      · have h₁ : ¬ a + 2 ≤ l := by omega
        simpa [he, h₁, h₂] using ih

open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion
open Q1.Tools.LinearAlgebra.Subsection02_Subspaces.AttainablePairs

/-- The row-pair map used by the geometry and matrix realizability statements
has exactly the attainable row space as its range. -/
theorem range_rowPair {K : Type*} [Field K] {n k : ℕ}
    (N : Matrix (Fin n) (Fin k) K) (A : Matrix (Fin n) (Fin n) K) :
    (Matrix.vecMulLinear (rowPairMatrix N A)).range = rowSpace (rowPairMatrix N A) :=
  range_eq_rowSpace _

/-- Output rows vanish under the row-pair map, as required by the output
independent lifting convention. -/
theorem outputRowSpace_le_ker_rowPair {K : Type*} [Field K] {p n k : ℕ}
    (Cy : Matrix (Fin p) (Fin n) K) (N : Matrix (Fin n) (Fin k) K)
    (A : Matrix (Fin n) (Fin n) K) (hN : Cy * N = 0) (hAN : Cy * (A * N) = 0) :
    rowSpace Cy ≤ (Matrix.vecMulLinear (rowPairMatrix N A)).ker := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  change Matrix.vecMul (Cy i) (rowPairMatrix N A) = 0
  funext j
  rcases j with j | j
  · exact congrFun (congrFun hN i) j
  · exact congrFun (congrFun hAN i) j

/-- The common kernel dimension `κ` of a row-pair map. -/
noncomputable def kappa {K E F : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] (ρ : E →ₗ[K] F) : ℕ :=
  finrank K ρ.ker

/-- In finite dimension, `κ` is the source dimension minus the image dimension. -/
theorem kappa_eq_finrank_sub {K E F : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] [FiniteDimensional K E] (ρ : E →ₗ[K] F) :
    kappa ρ = finrank K E - finrank K ρ.range := by
  unfold kappa
  have h := LinearMap.finrank_range_add_finrank_ker ρ
  omega

end Q1.Section04_KroneckerDynamicProgramming.Subsection01_KroneckerDecomposition.KroneckerDecomposition
