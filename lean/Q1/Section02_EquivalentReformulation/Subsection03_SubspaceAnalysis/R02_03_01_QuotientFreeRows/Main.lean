import Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.R00_02_02_Sandwich.Main
import Q1.Section00_EquivalentReformulation.Subsection03_Projections.R00_03_01_RowSpaceForm.Main
import Q1.Section00_EquivalentReformulation.Subsection01_Compression.R00_01_02_CompressionCriterion.Main
import Q1.Tools.RealComplexRank
import Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.R01_01_01_SystemModel.Main
import Q1.Section02_EquivalentReformulation.Subsection01_Equivalence.R02_01_02_SubspaceRepresentation.Main
import Q1.Section02_EquivalentReformulation.Tools.PairBridge

/-!
02.03.01（商空间与自由行实现）的 Section 02 接口。

设 `L = [L₀; R]`，`ρ(u) = u M_pair`，`W = ρ(row L) = pairRowSpace (L*N) (L*A*N)`。
本文件给出：

* `fixedRowPairSpace`：初始子空间 `W₀ = row(ρ(L₀))`；
* `targetPairSpace`：目标子空间 `T_pair = row M_pair`；
* `sandwich`：对任意 `R` 有 `W₀ ≤ W ≤ T_pair`，且 `dim W ≤ dim W₀ + r`；
* `sandwich_converse`：夹逼区间内 `dim W ≤ dim W₀ + r` 的任意 `W` 都可由 `r` 行实现；
* `relativeDimension`：相对维数 `t(W) = dim W - dim W₀`，并给出商空间形式；
* `SubspaceRealization`、`FeasibleSubspace`：可实现性与可行性；
* `minFreeRows` 与 `minRelativeDim`：最小自由行数（Section 01 的 `qMin`）与
  可行子空间的最小相对维数；
* `minFreeRows_eq_minRelativeDim`：二者相等（含无可行设计时同为 `⊤`）。

本文件只做接口与证明，不修改旧文件。
-/

namespace Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.QuotientFreeRows

open Module LinearMap Matrix
open Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion
open Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.AttainablePairs
open Q1.Section00_EquivalentReformulation.Subsection03_Projections.RowSpaceForm
open Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.SystemModel
open Q1.Section02_EquivalentReformulation.Tools.PairBridge

variable {K : Type*} [Field K]

/-- `compressedPairSpace` 的本地别名（指向 02.01.02 的正式定义）。 -/
abbrev compressedPairSpace {q n k : Type*} [Fintype q] [Fintype n] [Fintype k]
    (L : Matrix q n K) (N : Matrix n k K) (A : Matrix n n K) :
    Submodule K ((k → K) × (k → K)) :=
  Q1.Section02_EquivalentReformulation.Subsection01_Equivalence.SubspaceRepresentation.compressedPairSpace
    (K := K) L N A

/-- 初始子空间 `W₀ = row(ρ(L₀))`，用乘积坐标写成 `pairRowSpace (L₀*N) (L₀*A*N)`。 -/
def fixedRowPairSpace {r0 n k : ℕ} (L0 : Matrix (Fin r0) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K) (A : Matrix (Fin n) (Fin n) K) :
    Submodule K ((Fin k → K) × (Fin k → K)) :=
  pairRowSpace (L0 * N) ((L0 * A) * N)

/-- 目标子空间 `T_pair = row M_pair`，用乘积坐标写成 `pairRowSpace N (A*N)`。 -/
def targetPairSpace {n k : ℕ} (N : Matrix (Fin n) (Fin k) K)
    (A : Matrix (Fin n) (Fin n) K) :
    Submodule K ((Fin k → K) × (Fin k → K)) :=
  pairRowSpace N (A * N)

/-- 行对映射 `ρ` 的乘积坐标形式：`u ↦ (uN, uAN)`。 -/
def pairRowMapProd {n k : ℕ} (N : Matrix (Fin n) (Fin k) K)
    (A : Matrix (Fin n) (Fin n) K) :
    (Fin n → K) →ₗ[K] ((Fin k → K) × (Fin k → K)) :=
  (rowMul N).prod (rowMul (A * N))

@[simp] theorem pairRowMapProd_apply {n k : ℕ} (N : Matrix (Fin n) (Fin k) K)
    (A : Matrix (Fin n) (Fin n) K) (u : Fin n → K) :
    pairRowMapProd N A u = (rowMul N u, rowMul (A * N) u) :=
  rfl

/-- 可实现性：存在恰有 `r` 行的 `R` 使 `ρ(row L) = W`。 -/
def SubspaceRealization {r0 n k : ℕ} (L0 : Matrix (Fin r0) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K) (A : Matrix (Fin n) (Fin n) K) (r : ℕ)
    (W : Submodule K ((Fin k → K) × (Fin k → K))) : Prop :=
  ∃ R : Matrix (Fin r) (Fin n) K,
    compressedPairSpace (Matrix.fromRows L0 R) N A = W

/-- 可行性（内蕴形式）：`W₀ ⊆ W ⊆ T_pair`，且 `W` 满足两条投影条件。 -/
def FeasibleSubspace {r0 n k : ℕ} (L0 : Matrix (Fin r0) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K) (A : Matrix (Fin n) (Fin n) K)
    (W : Submodule K ((Fin k → K) × (Fin k → K))) : Prop :=
  fixedRowPairSpace L0 N A ≤ W ∧ W ≤ targetPairSpace N A ∧
    pi2 W ≤ pi1 W ∧
    ∀ lam : K, Module.finrank K ↥(piLam lam W) = Module.finrank K ↥(pi1 W)

/-- 相对维数 `t(W) = dim W - dim W₀`（在 `W₀ ≤ W` 时即 `dim(W/W₀)`）。 -/
noncomputable def relativeDimension {V : Type*} [AddCommGroup V] [Module K V]
    (W0 W : Submodule K V) : ℕ :=
  Module.finrank K ↥W - Module.finrank K ↥W0

/-- `U ≤ W` 时，`U` 沿 `W.subtype` 的原像与 `U` 维数相同。 -/
theorem finrank_comap_subtype_of_le {V : Type*} [AddCommGroup V] [Module K V]
    {U W : Submodule K V} (h : U ≤ W) :
    Module.finrank K (U.comap W.subtype) = Module.finrank K ↥U := by
  let e : U ≃ₗ[K] U.comap W.subtype :=
    { toFun := fun x => ⟨⟨x.1, h x.2⟩, x.2⟩
      invFun := fun y => ⟨y.1.1, y.2⟩
      map_add' := by intro x y; rfl
      map_smul' := by intro c x; rfl
      left_inv := by intro x; rfl
      right_inv := by intro y; rfl }
  exact e.finrank_eq.symm

/-- 商空间维数公式：`W₀ ≤ W` 时 `dim(W/W₀) = dim W - dim W₀`。 -/
theorem finrank_quotient_eq_sub {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {W0 W : Submodule K V} (h : W0 ≤ W) :
    Module.finrank K (W ⧸ W0.comap W.subtype) =
      Module.finrank K ↥W - Module.finrank K ↥W0 := by
  have h1 : Module.finrank K ↥(W0.comap W.subtype) = Module.finrank K ↥W0 :=
    finrank_comap_subtype_of_le h
  have h2 := Submodule.finrank_quotient_add_finrank (W0.comap W.subtype)
  omega

/-- 相对维数的商空间形式：`t(W) = dim(W/W₀)`。 -/
theorem relativeDimension_eq_finrank_quotient {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {W0 W : Submodule K V} (h : W0 ≤ W) :
    relativeDimension W0 W = Module.finrank K (W ⧸ W0.comap W.subtype) := by
  rw [relativeDimension, finrank_quotient_eq_sub h]

/-- `W₀` 与行对矩阵行空间通过 `splitEquiv` 对应。 -/
theorem map_split_fixedRowPairSpace {r0 n k : ℕ} (L0 : Matrix (Fin r0) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K) (A : Matrix (Fin n) (Fin n) K) :
    (rowSpace (L0 * rowPairMatrix N A)).map
        (splitEquiv (K := K) (k := k)).toLinearMap = fixedRowPairSpace L0 N A := by
  simpa [fixedRowPairSpace] using
    (Q1.Section02_EquivalentReformulation.Tools.PairBridge.rowSpace_mul_rowPairMatrix_map'
      (K := K) (L := L0) (N := N) (A := A))

/-- 目标子空间与行对矩阵行空间通过 `splitEquiv` 对应。 -/
theorem map_split_targetPairSpace {n k : ℕ} (N : Matrix (Fin n) (Fin k) K)
    (A : Matrix (Fin n) (Fin n) K) :
    (rowSpace (rowPairMatrix N A)).map
        (splitEquiv (K := K) (k := k)).toLinearMap = targetPairSpace N A := by
  simpa [targetPairSpace] using
    (Q1.Section02_EquivalentReformulation.Tools.PairBridge.rowSpace_mul_rowPairMatrix_map
      (K := K) (L := (1 : Matrix (Fin n) (Fin n) K)) (N := N) (A := A))

/-- `compressedPairSpace` 与行对矩阵行空间通过 `splitEquiv` 对应。 -/
theorem map_split_compressedPairSpace {r0 r n k : ℕ}
    (L0 : Matrix (Fin r0) (Fin n) K) (R : Matrix (Fin r) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K) (A : Matrix (Fin n) (Fin n) K) :
    (rowSpace (Matrix.fromRows L0 R * rowPairMatrix N A)).map
        (splitEquiv (K := K) (k := k)).toLinearMap =
      compressedPairSpace (Matrix.fromRows L0 R) N A := by
  have hcomp : compressedPairSpace (Matrix.fromRows L0 R) N A =
      pairRowSpace ((Matrix.fromRows L0 R) * N)
        (((Matrix.fromRows L0 R) * A) * N) := rfl
  rw [hcomp]
  simpa [Matrix.fromRows_mul] using
    (Q1.Section02_EquivalentReformulation.Tools.PairBridge.rowSpace_mul_rowPairMatrix_map'
      (K := K) (L := Matrix.fromRows L0 R) (N := N) (A := A))

/-- `e` 与 `e.symm` 在子空间映射上互逆。 -/
private theorem map_splitEquiv_symm_map_splitEquiv {k : ℕ}
    (W : Submodule K (((Fin k ⊕ Fin k) → K))) :
    (W.map (splitEquiv (K := K) (k := k)).toLinearMap).map
        (splitEquiv (K := K) (k := k)).symm.toLinearMap = W := by
  ext x
  simp only [Submodule.mem_map]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    simpa using hz
  · intro hx
    exact ⟨splitEquiv (K := K) (k := k) x, ⟨x, hx, rfl⟩,
      by simp⟩

private theorem map_splitEquiv_map_splitEquiv_symm {k : ℕ}
    (W : Submodule K ((Fin k → K) × (Fin k → K))) :
    (W.map (splitEquiv (K := K) (k := k)).symm.toLinearMap).map
        (splitEquiv (K := K) (k := k)).toLinearMap = W := by
  ext x
  simp only [Submodule.mem_map]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    simpa using hz
  · intro hx
    exact ⟨(splitEquiv (K := K) (k := k)).symm x, ⟨x, hx, rfl⟩,
      by simp⟩

/-- [Claim 3.2] 夹逼：对任意 `R`，`W₀ ⊆ W ⊆ T_pair` 且 `dim W ≤ dim W₀ + r`。 -/
theorem sandwich {r0 r n k : ℕ} (L0 : Matrix (Fin r0) (Fin n) K)
    (R : Matrix (Fin r) (Fin n) K) (N : Matrix (Fin n) (Fin k) K)
    (A : Matrix (Fin n) (Fin n) K) :
    fixedRowPairSpace L0 N A ≤ compressedPairSpace (Matrix.fromRows L0 R) N A ∧
    compressedPairSpace (Matrix.fromRows L0 R) N A ≤ targetPairSpace N A ∧
    Module.finrank K ↥(compressedPairSpace (Matrix.fromRows L0 R) N A) ≤
      Module.finrank K ↥(fixedRowPairSpace L0 N A) + r := by
  classical
  have hs := Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.Sandwich.sandwich
    (K := K) L0 R (rowPairMatrix N A)
  refine ⟨?_, ?_, ?_⟩
  · rw [← map_split_fixedRowPairSpace (K := K) L0 N A,
      ← map_split_compressedPairSpace (K := K) L0 R N A]
    exact Submodule.map_mono hs.1
  · rw [← map_split_compressedPairSpace (K := K) L0 R N A,
      ← map_split_targetPairSpace (K := K) N A]
    exact Submodule.map_mono hs.2.1
  · have h0 : Module.finrank K ↥(fixedRowPairSpace L0 N A) =
        Module.finrank K ↥(rowSpace (L0 * rowPairMatrix N A)) := by
      rw [← map_split_fixedRowPairSpace (K := K) L0 N A]
      exact LinearEquiv.finrank_map_eq (splitEquiv (K := K) (k := k)) _
    have h1 : Module.finrank K ↥(compressedPairSpace (Matrix.fromRows L0 R) N A) =
        Module.finrank K ↥(rowSpace (Matrix.fromRows L0 R * rowPairMatrix N A)) := by
      rw [← map_split_compressedPairSpace (K := K) L0 R N A]
      exact LinearEquiv.finrank_map_eq (splitEquiv (K := K) (k := k)) _
    have hdim : Module.finrank K ↥(rowSpace (Matrix.fromRows L0 R * rowPairMatrix N A)) ≤
        Module.finrank K ↥(rowSpace (L0 * rowPairMatrix N A)) + r := by
      simpa using hs.2.2.1
    omega

/-- [Claim 3.6] 可实现性的充要条件（逆向）：若 `W₀ ⊆ W ⊆ T_pair` 且
`dim W ≤ dim W₀ + r`，则存在恰有 `r` 行的 `R` 实现 `W`。 -/
theorem sandwich_converse {r0 r n k : ℕ} (L0 : Matrix (Fin r0) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K) (A : Matrix (Fin n) (Fin n) K)
    (W : Submodule K ((Fin k → K) × (Fin k → K)))
    (hW0 : fixedRowPairSpace L0 N A ≤ W)
    (hWT : W ≤ targetPairSpace N A)
    (hdim : Module.finrank K ↥W ≤
      Module.finrank K ↥(fixedRowPairSpace L0 N A) + r) :
    ∃ R : Matrix (Fin r) (Fin n) K,
      compressedPairSpace (Matrix.fromRows L0 R) N A = W := by
  classical
  let e := splitEquiv (K := K) (k := k)
  let W' : Submodule K ((Fin k ⊕ Fin k) → K) := W.map e.symm.toLinearMap
  have hW'e : W'.map e.toLinearMap = W :=
    map_splitEquiv_map_splitEquiv_symm (K := K) (k := k) W
  have hW0' : rowSpace (L0 * rowPairMatrix N A) ≤ W' := by
    have h := Submodule.map_mono (f := e.symm.toLinearMap) hW0
    simp only [e] at h
    rw [← map_split_fixedRowPairSpace (K := K) L0 N A,
      map_splitEquiv_symm_map_splitEquiv (K := K) (k := k)
        (rowSpace (L0 * rowPairMatrix N A))] at h
    simpa [W', e] using h
  have hWT' : W' ≤ rowSpace (rowPairMatrix N A) := by
    have h := Submodule.map_mono (f := e.symm.toLinearMap) hWT
    simp only [e] at h
    rw [← map_split_targetPairSpace (K := K) N A,
      map_splitEquiv_symm_map_splitEquiv (K := K) (k := k)
        (rowSpace (rowPairMatrix N A))] at h
    simpa [W', e] using h
  have hdim' : Module.finrank K ↥W' ≤
      Module.finrank K ↥(rowSpace (L0 * rowPairMatrix N A)) + r := by
    have hfe : Module.finrank K ↥W' = Module.finrank K ↥W := by
      rw [← hW'e]
      exact (LinearEquiv.finrank_map_eq e W').symm
    have hf0 : Module.finrank K ↥(rowSpace (L0 * rowPairMatrix N A)) =
        Module.finrank K ↥(fixedRowPairSpace L0 N A) := by
      rw [← map_split_fixedRowPairSpace (K := K) L0 N A]
      exact (LinearEquiv.finrank_map_eq e _).symm
    omega
  obtain ⟨R, hR⟩ :=
    Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.Sandwich.sandwich_converse
      (K := K) L0 (rowPairMatrix N A) W' hW0' hWT' hdim'
  refine ⟨R, ?_⟩
  have h := congrArg (fun S => S.map e.toLinearMap) hR
  rw [map_split_compressedPairSpace (K := K) L0 R N A, hW'e] at h
  exact h

/-! ### Section 01 可行性接口：从复化秩条件到投影条件与最小相对维数 -/

/-- 实矩阵的核空间在复化后仍是核空间。 -/
private theorem range_complexify_mulVecLin_eq_ker_complexify {p n k : ℕ}
    (N : Matrix (Fin n) (Fin k) ℝ) (P : Matrix (Fin p ⊕ Fin p) (Fin n) ℝ)
    (hN : N.mulVecLin.range = P.mulVecLin.ker) :
    (N.map (algebraMap ℝ ℂ)).mulVecLin.range =
      (P.map (algebraMap ℝ ℂ)).mulVecLin.ker := by
  have hsub : (N.map (algebraMap ℝ ℂ)).mulVecLin.range
      ≤ (P.map (algebraMap ℝ ℂ)).mulVecLin.ker := by
    rw [Matrix.range_mulVecLin, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    show (P.map (algebraMap ℝ ℂ)) *ᵥ (N.map (algebraMap ℝ ℂ)).col j = 0
    rw [Matrix.col_map]
    have hcol : N.col j ∈ N.mulVecLin.range := by
      rw [Matrix.range_mulVecLin]
      exact Submodule.subset_span ⟨j, rfl⟩
    have hker : N.col j ∈ P.mulVecLin.ker := by
      rw [← hN]
      exact hcol
    have hzero : P *ᵥ N.col j = 0 := hker
    funext i
    have hmap : ((P.map (algebraMap ℝ ℂ)) *ᵥ ((algebraMap ℝ ℂ) ∘ N.col j)) i = 0 := by
      rw [← RingHom.map_mulVec (algebraMap ℝ ℂ) P (N.col j), hzero]
      simp
    exact hmap
  have hdim_range : Module.finrank ℂ ↥((N.map (algebraMap ℝ ℂ)).mulVecLin.range) = N.rank := by
    rw [Matrix.range_mulVecLin, ← Matrix.rank_eq_finrank_span_cols (N.map (algebraMap ℝ ℂ)),
      Q1.Tools.RealComplexRank.rank_map_ofReal]
  have hdim_ker : Module.finrank ℂ ↥((P.map (algebraMap ℝ ℂ)).mulVecLin.ker) = N.rank := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (P.map (algebraMap ℝ ℂ)).mulVecLin
    have hrange : Module.finrank ℂ ↥((P.map (algebraMap ℝ ℂ)).mulVecLin.range)
        = (P.map (algebraMap ℝ ℂ)).rank := by
      rw [Matrix.range_mulVecLin, ← Matrix.rank_eq_finrank_span_cols (P.map (algebraMap ℝ ℂ))]
    have hfn : Module.finrank ℂ (Fin n → ℂ) = n := by simp
    have hrank : (P.map (algebraMap ℝ ℂ)).rank = P.rank :=
      Q1.Tools.RealComplexRank.rank_map_ofReal P
    rw [hrange, hfn] at hrn
    have hkerC : Module.finrank ℂ ↥((P.map (algebraMap ℝ ℂ)).mulVecLin.ker) = n - P.rank := by
      omega
    have hrnR := LinearMap.finrank_range_add_finrank_ker P.mulVecLin
    have hrangeR : Module.finrank ℝ ↥(P.mulVecLin.range) = P.rank := by
      rw [Matrix.range_mulVecLin, ← Matrix.rank_eq_finrank_span_cols P]
    have hfnR : Module.finrank ℝ (Fin n → ℝ) = n := by simp
    rw [hrangeR, hfnR] at hrnR
    have hkerR : Module.finrank ℝ ↥(P.mulVecLin.ker) = n - P.rank := by
      omega
    have hNrank : N.rank = Module.finrank ℝ ↥(P.mulVecLin.ker) := by
      rw [← hN, Matrix.range_mulVecLin, ← Matrix.rank_eq_finrank_span_cols N]
    calc Module.finrank ℂ ↥((P.map (algebraMap ℝ ℂ)).mulVecLin.ker) = n - P.rank := hkerC
      _ = Module.finrank ℝ ↥(P.mulVecLin.ker) := hkerR.symm
      _ = N.rank := hNrank.symm
  exact Submodule.eq_of_le_of_finrank_eq hsub (by rw [hdim_range, hdim_ker])

/-- 实数据的 `ValidRows` 等价于复化行对空间上的两条投影条件。 -/
private theorem validRows_iff_projection_conditions {n p r0 k : ℕ}
    (D : SystemData n p r0) (N : Matrix (Fin n) (Fin k) ℝ)
    (hN : N.mulVecLin.range = (Matrix.fromRows (D.C * D.A) D.C).mulVecLin.ker)
    {r : ℕ} (R : Matrix (Fin r) (Fin n) ℝ) :
    ValidRows D r R ↔
      let L := Matrix.fromRows D.L0 R
      let W := pairRowSpace (L * N) (L * D.A * N)
      pi2 ((Q1.Tools.Complexification.complexifySubmodule W).map
          (rowPairLinear (ι := Fin k))) ≤
        pi1 ((Q1.Tools.Complexification.complexifySubmodule W).map
          (rowPairLinear (ι := Fin k))) ∧
      ∀ z : ℂ,
        Module.finrank ℂ ↥(piLam z
            ((Q1.Tools.Complexification.complexifySubmodule W).map
              (rowPairLinear (ι := Fin k)))) =
          Module.finrank ℂ ↥(pi1
            ((Q1.Tools.Complexification.complexifySubmodule W).map
              (rowPairLinear (ι := Fin k)))) := by
  classical
  let L := Matrix.fromRows D.L0 R
  let H : Matrix (Fin r0 ⊕ Fin r) (Fin k) ℝ := L * N
  let HA : Matrix (Fin r0 ⊕ Fin r) (Fin k) ℝ := L * D.A * N
  let Cc : Matrix (Fin p) (Fin n) ℂ := complexify D.C
  let Ac : Matrix (Fin n) (Fin n) ℂ := complexify D.A
  have hP : Matrix.fromRows (Cc * Ac) Cc =
      (Matrix.fromRows (D.C * D.A) D.C).map (algebraMap ℝ ℂ) := by
    simp only [Cc, Ac, complexify, Matrix.fromRows_map, Matrix.map_mul]
  have hNc : (N.map (algebraMap ℝ ℂ)).mulVecLin.range =
      (Matrix.fromRows (Cc * Ac) Cc).mulVecLin.ker := by
    rw [hP]
    exact range_complexify_mulVecLin_eq_ker_complexify N
      (Matrix.fromRows (D.C * D.A) D.C) hN
  have hLAmap : (L.map (algebraMap ℝ ℂ)) * Ac =
      (L * D.A).map (algebraMap ℝ ℂ) := by
    dsimp [Ac, complexify]
    exact (Matrix.map_mul (f := algebraMap ℝ ℂ) (L := L) (M := D.A)).symm
  have hH : (L.map (algebraMap ℝ ℂ)) * (N.map (algebraMap ℝ ℂ)) =
      H.map (algebraMap ℝ ℂ) := by
    dsimp [H]
    exact (Matrix.map_mul (f := algebraMap ℝ ℂ) (L := L) (M := N)).symm
  have hHA : ((L * D.A).map (algebraMap ℝ ℂ)) * (N.map (algebraMap ℝ ℂ)) =
      HA.map (algebraMap ℝ ℂ) := by
    dsimp [HA]
    exact (Matrix.map_mul (f := algebraMap ℝ ℂ) (L := L * D.A) (M := N)).symm
  have hAraw : rankConditionA D.C D.A L ↔
      rawAlgebraic Cc (Cc * Ac) (L.map (algebraMap ℝ ℂ))
        ((L.map (algebraMap ℝ ℂ)) * Ac) := by
    simpa [complexify, Cc, Ac] using
      (rankConditionA_iff_complex (A := D.A) (C := D.C) (L := L))
  have hBraw : rankConditionB D.C D.A L ↔
      rawSpectral Cc (Cc * Ac) (L.map (algebraMap ℝ ℂ))
        ((L.map (algebraMap ℝ ℂ)) * Ac) := by
    simpa [complexify, Cc, Ac] using
      (rankConditionB_iff_complex (A := D.A) (C := D.C) (L := L))
  have hA : rankConditionA D.C D.A L ↔
      compressedAlgebraic (H.map (algebraMap ℝ ℂ)) (HA.map (algebraMap ℝ ℂ)) := by
    rw [hAraw]
    have hraw := rawAlgebraic_iff_compressed (K := ℂ) Cc (Cc * Ac)
      (L.map (algebraMap ℝ ℂ)) ((L.map (algebraMap ℝ ℂ)) * Ac)
      (N.map (algebraMap ℝ ℂ)) hNc
    rw [hraw, hLAmap, hH, hHA]
  have hB : rankConditionB D.C D.A L ↔
      compressedSpectral (H.map (algebraMap ℝ ℂ)) (HA.map (algebraMap ℝ ℂ)) := by
    rw [hBraw]
    have hraw := rawSpectral_iff_compressed (K := ℂ) Cc (Cc * Ac)
      (L.map (algebraMap ℝ ℂ)) ((L.map (algebraMap ℝ ℂ)) * Ac)
      (N.map (algebraMap ℝ ℂ)) hNc
    rw [hraw, hLAmap, hH, hHA]
  have hc := Q1.Section00_EquivalentReformulation.Subsection03_Projections.RowSpaceForm.conditions_via_W_complex_of_real
    H HA
  rw [ValidRows]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by simpa [H, HA, L] using hc.1.mp (hA.mp h1),
      by intro z; simpa [H, HA, L] using hc.2.mp (hB.mp h2) z⟩
  · rintro ⟨hle, hspec⟩
    have h1' : compressedAlgebraic (H.map (algebraMap ℝ ℂ)) (HA.map (algebraMap ℝ ℂ)) := by
      apply hc.1.mpr
      simpa [H, HA, L] using hle
    have h2' : compressedSpectral (H.map (algebraMap ℝ ℂ)) (HA.map (algebraMap ℝ ℂ)) := by
      apply hc.2.mpr
      intro z
      simpa [H, HA, L] using hspec z
    exact ⟨hA.mpr h1', hB.mpr h2'⟩

/-- 秩条件只依赖实复化行对空间 `W = ρ(row L)`。 -/
private theorem validRows_congr_of_pairRowSpace_eq {n p r0 k : ℕ}
    (D : SystemData n p r0) (N : Matrix (Fin n) (Fin k) ℝ)
    (hN : N.mulVecLin.range = (Matrix.fromRows (D.C * D.A) D.C).mulVecLin.ker)
    {r r' : ℕ} (R : Matrix (Fin r) (Fin n) ℝ)
    (R' : Matrix (Fin r') (Fin n) ℝ)
    (hW : pairRowSpace (Matrix.fromRows D.L0 R * N)
            (Matrix.fromRows D.L0 R * D.A * N) =
          pairRowSpace (Matrix.fromRows D.L0 R' * N)
            (Matrix.fromRows D.L0 R' * D.A * N)) :
    ValidRows D r R ↔ ValidRows D r' R' := by
  rw [validRows_iff_projection_conditions D N hN R,
    validRows_iff_projection_conditions D N hN R']
  dsimp only
  rw [hW]

/-- 最小自由行数 `t_min = q_min - r₀`；无可行设计时为 `⊤`。 -/
noncomputable def minFreeRows {n p r0 : ℕ} (D : SystemData n p r0) : WithTop ℕ :=
  qMin D - (r0 : WithTop ℕ)

/-- 可行子空间（由实自由行块实现）的最小相对维数；无可行设计时为 `⊤`。 -/
noncomputable def minRelativeDim {n p r0 k : ℕ} (D : SystemData n p r0)
    (N : Matrix (Fin n) (Fin k) ℝ) : WithTop ℕ :=
  Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.SystemModel.minOfNatSet
    { t : ℕ | ∃ (r : ℕ) (R : Matrix (Fin r) (Fin n) ℝ),
        ValidRows D r R ∧
          relativeDimension (K := ℝ)
              (fixedRowPairSpace (K := ℝ) D.L0 N D.A)
              (compressedPairSpace (K := ℝ) (Matrix.fromRows D.L0 R) N D.A) = t }

/-- 存在可行设计等价于存在满足 `ValidRows` 的实自由行块。 -/
private theorem feasible_iff_exists_validRows {n p r0 : ℕ} (D : SystemData n p r0) :
    (∃ q, Feasible D q) ↔
      ∃ (r : ℕ) (R : Matrix (Fin r) (Fin n) ℝ), ValidRows D r R := by
  constructor
  · rintro ⟨q, hq0, R, hR⟩
    exact ⟨q - r0, R, hR⟩
  · rintro ⟨r, R, hR⟩
    refine ⟨r0 + r, ⟨by omega, ?_⟩⟩
    have hsub : (r0 + r) - r0 = r := by omega
    rw [hsub]
    exact ⟨R, hR⟩

/-- [Claim 3.8] 最小相对维数等于最小自由行数；无可行设计时两边同为 `⊤`。 -/
theorem minFreeRows_eq_minRelativeDim {n p r0 k : ℕ} (D : SystemData n p r0)
    (N : Matrix (Fin n) (Fin k) ℝ)
    (hN : N.mulVecLin.range = (Matrix.fromRows (D.C * D.A) D.C).mulVecLin.ker) :
    minFreeRows D = minRelativeDim D N := by
  classical
  by_cases hT : ∃ q, Feasible D q
  · let q0 := firstFeasible D hT
    let rmin := q0 - r0
    have hqmin : qMin D = (q0 : WithTop ℕ) := qMin_eq_find D hT
    have hFeas : Feasible D q0 := feasible_firstFeasible D hT
    have hr0le : r0 ≤ q0 := hFeas.1
    have hminFree : minFreeRows D = (rmin : WithTop ℕ) := by
      unfold minFreeRows
      rw [hqmin]
      exact (WithTop.coe_sub (a := q0) (b := r0)).symm
    let S : Set ℕ :=
      { t : ℕ | ∃ (r : ℕ) (R : Matrix (Fin r) (Fin n) ℝ),
          ValidRows D r R ∧
            relativeDimension (K := ℝ)
                (fixedRowPairSpace (K := ℝ) D.L0 N D.A)
                (compressedPairSpace (K := ℝ) (Matrix.fromRows D.L0 R) N D.A) = t }
    have hminRelDef : minRelativeDim D N = minOfNatSet S := rfl
    obtain ⟨R0, hR0⟩ := hFeas.2
    let W0R : Submodule ℝ ((Fin k → ℝ) × (Fin k → ℝ)) :=
      compressedPairSpace (K := ℝ) (Matrix.fromRows D.L0 R0) N D.A
    let t0 : ℕ := relativeDimension (K := ℝ)
      (fixedRowPairSpace (K := ℝ) D.L0 N D.A) W0R
    have ht0S : t0 ∈ S := ⟨rmin, R0, hR0, rfl⟩
    have hSne : ∃ n, n ∈ S := ⟨t0, ht0S⟩
    have hUp : minRelativeDim D N ≤ (rmin : WithTop ℕ) := by
      rw [hminRelDef]
      have hle := minOfNatSet_le hSne ht0S
      have hs := sandwich (K := ℝ) D.L0 R0 N D.A
      have hfin := Submodule.finrank_mono hs.1
      have ht0le : t0 ≤ rmin := by
        dsimp [t0, W0R, relativeDimension, rmin]
        omega
      exact le_trans hle (by exact_mod_cast ht0le)
    have hLow : ∀ t : ℕ, t ∈ S → rmin ≤ t := by
      rintro t ⟨r, R, hRvalid, ht⟩
      let W : Submodule ℝ ((Fin k → ℝ) × (Fin k → ℝ)) :=
        compressedPairSpace (K := ℝ) (Matrix.fromRows D.L0 R) N D.A
      have hs := sandwich (K := ℝ) D.L0 R N D.A
      let r' : ℕ := relativeDimension (K := ℝ)
        (fixedRowPairSpace (K := ℝ) D.L0 N D.A) W
      have hr'eq : r' = t := ht
      have hdim : Module.finrank ℝ ↥W ≤
          Module.finrank ℝ ↥(fixedRowPairSpace (K := ℝ) D.L0 N D.A) + r' := by
        have hfin := Submodule.finrank_mono hs.1
        dsimp [r', relativeDimension]
        omega
      obtain ⟨R', hR'⟩ := sandwich_converse (K := ℝ) D.L0 N D.A W hs.1 hs.2.1 hdim
      have hvalid' : ValidRows D r' R' := by
        have hW' : pairRowSpace (Matrix.fromRows D.L0 R' * N)
              (Matrix.fromRows D.L0 R' * D.A * N) =
            pairRowSpace (Matrix.fromRows D.L0 R * N)
              (Matrix.fromRows D.L0 R * D.A * N) := by
          have h := hR'
          simp only [W, compressedPairSpace,
            Q1.Section02_EquivalentReformulation.Subsection01_Equivalence.SubspaceRepresentation.compressedPairSpace,
            Matrix.fromRows_mul] at h
          simpa only [Matrix.fromRows_mul] using h
        exact (validRows_congr_of_pairRowSpace_eq D N hN R' R hW').mpr hRvalid
      have hFeas' : Feasible D (r0 + r') := by
        refine ⟨by omega, ?_⟩
        have hsub : (r0 + r') - r0 = r' := by omega
        rw [hsub]
        exact ⟨R', hvalid'⟩
      have hqle : (q0 : WithTop ℕ) ≤ ((r0 + r') : WithTop ℕ) := by
        simpa [hqmin] using qMin_le_of_feasible D hFeas'
      have hqleraw : q0 ≤ r0 + r' := by exact_mod_cast hqle
      have hrm : rmin ≤ r' := by dsimp [rmin]; omega
      rwa [hr'eq] at hrm
    have hLower : (rmin : WithTop ℕ) ≤ minOfNatSet S := by
      obtain ⟨tstar, htstarS, hminEq⟩ := minOfNatSet_exists_mem S hSne
      rw [hminEq]
      exact_mod_cast hLow tstar htstarS
    have hUp' : minOfNatSet S ≤ (rmin : WithTop ℕ) := by
      rw [← hminRelDef]
      exact hUp
    rw [hminFree, hminRelDef]
    exact le_antisymm hLower hUp'
  · have hqmin : qMin D = ⊤ := (qMin_eq_top_iff D).mpr hT
    have hminFree : minFreeRows D = ⊤ := by
      simp [minFreeRows, hqmin]
    have hminRelTop : minRelativeDim D N = ⊤ := by
      unfold minRelativeDim
      rw [minOfNatSet_eq_top_iff]
      rintro ⟨t, r, R, hR, _ht⟩
      exact hT ((feasible_iff_exists_validRows D).mpr ⟨r, R, hR⟩)
    rw [hminFree, hminRelTop]

end Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.QuotientFreeRows
