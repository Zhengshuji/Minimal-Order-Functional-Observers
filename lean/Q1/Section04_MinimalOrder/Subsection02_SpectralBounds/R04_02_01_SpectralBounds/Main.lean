import Q1.Section02_FeasibilityCertificates.Subsection03_Certificates.R02_03_03_ExactDecision.Definitions
import Q1.Section04_MinimalOrder.Subsection01_MinimalOrderTheorem.R04_01_01_MinimalOrderTheorem.Main
import Q1.Section00_EquivalentReformulation.Subsection03_Projections.R00_03_02_StructureBound.RealComplex

/-! 04.02.01 的谱下界。 -/

namespace Q1.Section04_MinimalOrder.Subsection02_SpectralBounds.SpectralBounds040201
open Q1.Section04_MinimalOrder.Subsection01_MinimalOrderTheorem.MinimalOrder
open Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion
open Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.AttainablePairs

theorem extension_lower_bound {a s t ω : ℕ} (h₁ : a ≤ ω) (h₂ : ω < s + t) :
    a + 1 - s ≤ t := by omega

open Module
open Q1.Section00_EquivalentReformulation.Subsection03_Projections.RowSpaceForm
open Q1.Section00_EquivalentReformulation.Subsection03_Projections.StructureBound

/-- Bounds on the two fixed projections and the dimension of a nonzero
feasible extension. -/
theorem spectral_extension_bounds {F : Type*} [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ F] {W₀ W : Submodule ℝ (F × F)}
    (hne : W₀ ≠ ⊥) (hsub : W₀ ≤ W) (hle : pi2 W ≤ pi1 W)
    (hspec : ∀ z : ℂ, finrank ℂ ↥(piLam z (pairComplex W)) =
      finrank ℂ ↥(pi1 (pairComplex W))) :
    finrank ℝ ↥(pi1 W₀ ⊔ pi2 W₀) ≤ finrank ℝ ↥(pi1 W) ∧
      finrank ℝ ↥(pi1 W) < finrank ℝ ↥W₀ + (finrank ℝ ↥W - finrank ℝ ↥W₀) := by
  have hdim := Submodule.finrank_mono hsub
  have hdim₀ : finrank ℝ ↥W₀ ≠ 0 := fun h => hne (Submodule.finrank_eq_zero.mp h)
  have hdim₂ := Submodule.finrank_mono hle
  have hsum := finrank_le_pi1_add_pi2 W
  have hpos : 0 < finrank ℝ ↥(pi1 W) := by omega
  have hfst : pi1 W₀ ≤ pi1 W := Submodule.map_mono hsub
  have hsnd : pi2 W₀ ≤ pi2 W := Submodule.map_mono hsub
  have hlower := (real_structure_bound hle hpos hspec).1
  exact ⟨Submodule.finrank_mono (sup_le hfst (hsnd.trans hle)), by omega⟩

/-- Relative dimension is bounded below by the combined fixed projection
dimension plus one, minus the dimension of the fixed space. -/
theorem spectral_extension_lower_bound {F : Type*} [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ F] {W₀ W : Submodule ℝ (F × F)}
    (hne : W₀ ≠ ⊥) (hsub : W₀ ≤ W) (hle : pi2 W ≤ pi1 W)
    (hspec : ∀ z : ℂ, finrank ℂ ↥(piLam z (pairComplex W)) =
      finrank ℂ ↥(pi1 (pairComplex W))) :
    finrank ℝ ↥(pi1 W₀ ⊔ pi2 W₀) + 1 - finrank ℝ ↥W₀ ≤
      finrank ℝ ↥W - finrank ℝ ↥W₀ := by
  obtain ⟨h₁, h₂⟩ := spectral_extension_bounds hne hsub hle hspec
  exact extension_lower_bound h₁ h₂



/-- 第一投影非零则行对空间非零。 -/
theorem pairRowSpace_ne_bot_of_pi1_ne_bot {q k : Type*} [Fintype q] [Fintype k]
    (H HA : Matrix q k ℝ) (h : pi1 (K := ℝ) (pairRowSpace H HA) ≠ ⊥) :
    pairRowSpace H HA ≠ ⊥ := by
  intro hbot
  apply h
  rw [hbot, pi1, Submodule.map_bot]

/-- 第一行空间非零则行对空间非零。 -/
theorem pairRowSpace_ne_bot_of_rowSpace_ne_bot {q k : Type*} [Fintype q] [Fintype k]
    (H HA : Matrix q k ℝ) (h : rowSpace H ≠ ⊥) :
    pairRowSpace H HA ≠ ⊥ := by
  apply pairRowSpace_ne_bot_of_pi1_ne_bot H HA
  simpa [pi1_pairRowSpace] using h


/-- 非零矩阵的行空间非零。 -/
theorem rowSpace_ne_bot_of_ne_zero {q k : Type*} [Fintype q] [Fintype k]
    (M : Matrix q k ℝ) (h : M ≠ 0) : rowSpace M ≠ ⊥ := by
  intro hbot
  apply h
  ext i j
  have hmem : M i ∈ rowSpace M := Submodule.subset_span ⟨i, rfl⟩
  rw [hbot] at hmem
  have hzero : M i = 0 := by simpa using hmem
  exact congrFun hzero j

/-- 固定行块 `L₀N` 非零时，`W₀` 非零。 -/
theorem fixedRows_pairRowSpace_ne_bot {r0 n k : ℕ}
    (L0 : Matrix (Fin r0) (Fin n) ℝ) (N : Matrix (Fin n) (Fin k) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (h : L0 * N ≠ 0) :
    pairRowSpace (L0 * N) (L0 * A * N) ≠ ⊥ :=
  pairRowSpace_ne_bot_of_rowSpace_ne_bot (L0 * N) (L0 * A * N)
    (rowSpace_ne_bot_of_ne_zero (L0 * N) h)




/-- 谱下界中的数值量 `dim(π₁W₀ ⊔ π₂W₀)+1-dim W₀`。 -/
noncomputable def lowerBound040201 (S : Submodule ℝ ((Fin k → ℝ) × (Fin k → ℝ))) : ℕ :=
  finrank ℝ ↥(pi1 (K := ℝ) S ⊔ pi2 (K := ℝ) S) + 1 - finrank ℝ ↥S


/-- `relativeDim` 行空间形式与行对空间形式一致。 -/
theorem relativeDim_pair_eq_matrix {r0 r n k : ℕ}
    (L0 : Matrix (Fin r0) (Fin n) ℝ) (R : Matrix (Fin r) (Fin n) ℝ)
    (N : Matrix (Fin n) (Fin k) ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    relativeDim (K := ℝ)
      (pairRowSpace (Matrix.fromRows L0 R * N) (Matrix.fromRows L0 R * A * N))
      (pairRowSpace (L0 * N) (L0 * A * N))
      =
    relativeDim (K := ℝ)
      (rowSpace (Matrix.fromRows L0 R * rowPairMatrix N A))
      (rowSpace (L0 * rowPairMatrix N A)) := by
  simp only [relativeDim]
  rw [finrank_rowSpace_mul_rowPairMatrix L0 N A,
    finrank_rowSpace_mul_rowPairMatrix (Matrix.fromRows L0 R) N A]
  rw [Matrix.mul_assoc L0 A N, Matrix.mul_assoc (Matrix.fromRows L0 R) A N]

/-- `W/W₀` 的维数不超过新增自由行数：`relativeDim (row([L₀;R]M)) (row(L₀M)) ≤ r`。 -/
theorem relativeDim_rowSpace_fromRows_le {K : Type*} [Field K] {r0 r n : ℕ}
    {m : Type*} [Fintype m]
    (L0 : Matrix (Fin r0) (Fin n) K) (R : Matrix (Fin r) (Fin n) K)
    (M : Matrix (Fin n) m K) :
    relativeDim (K := K) (rowSpace (Matrix.fromRows L0 R * M)) (rowSpace (L0 * M)) ≤ r := by
  have hW : rowSpace (Matrix.fromRows L0 R * M) = rowSpace (L0 * M) ⊔ rowSpace (R * M) := by
    rw [Matrix.fromRows_mul, rowSpace_fromRows]
  have hsup : finrank K ↥(rowSpace (L0 * M) ⊔ rowSpace (R * M)) ≤
      finrank K ↥(rowSpace (L0 * M)) + finrank K ↥(rowSpace (R * M)) := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (rowSpace (L0 * M)) (rowSpace (R * M))
    omega
  have hU : finrank K ↥(rowSpace (R * M)) ≤ r := by
    rw [← rank_eq_finrank_rowSpace (R * M)]
    simpa using Matrix.rank_le_card_height (R * M)
  rw [relativeDim, hW]
  omega

/-- `L₀` 的行对空间包含在 `[L₀;R]` 的行对空间中。 -/
theorem pairRowSpace_fromRows_left_le {K : Type*} [Field K] {r0 r n k : ℕ}
    (L0 : Matrix (Fin r0) (Fin n) K) (R : Matrix (Fin r) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K) (A : Matrix (Fin n) (Fin n) K) :
    pairRowSpace (L0 * N) (L0 * A * N) ≤
      pairRowSpace (Matrix.fromRows L0 R * N) (Matrix.fromRows L0 R * A * N) := by
  rw [pairRowSpace, pairRowSpace]
  apply Submodule.span_mono
  rintro p ⟨i, rfl⟩
  refine ⟨Sum.inl i, ?_⟩
  ext j <;> simp [Matrix.fromRows_apply_inl]

/-- 矩阵形式的空间谱下界（`W₀` 来自固定行，`W` 来自 `[L₀;R]`）。 -/
theorem spectral_lower_bound_pairRowSpace {r0 r n k : ℕ}
    (L0 : Matrix (Fin r0) (Fin n) ℝ) (R : Matrix (Fin r) (Fin n) ℝ)
    (N : Matrix (Fin n) (Fin k) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hne : pairRowSpace (L0 * N) (L0 * A * N) ≠ ⊥)
    (hle : pi2 (K := ℝ)
      (pairRowSpace (Matrix.fromRows L0 R * N) (Matrix.fromRows L0 R * A * N)) ≤
      pi1 (K := ℝ)
        (pairRowSpace (Matrix.fromRows L0 R * N) (Matrix.fromRows L0 R * A * N)))
    (hspec : ∀ z : ℂ,
      finrank ℂ ↥(piLam (K := ℂ) z
        (Q1.Section00_EquivalentReformulation.Subsection03_Projections.StructureBound.pairComplex
          (pairRowSpace (Matrix.fromRows L0 R * N) (Matrix.fromRows L0 R * A * N))))
        = finrank ℂ ↥(pi1 (K := ℂ)
          (Q1.Section00_EquivalentReformulation.Subsection03_Projections.StructureBound.pairComplex
            (pairRowSpace (Matrix.fromRows L0 R * N) (Matrix.fromRows L0 R * A * N))))) :
    finrank ℝ ↥(pi1 (K := ℝ) (pairRowSpace (L0 * N) (L0 * A * N)) ⊔
        pi2 (K := ℝ) (pairRowSpace (L0 * N) (L0 * A * N))) + 1 -
        finrank ℝ ↥(pairRowSpace (L0 * N) (L0 * A * N)) ≤
      relativeDim (K := ℝ)
        (pairRowSpace (Matrix.fromRows L0 R * N) (Matrix.fromRows L0 R * A * N))
        (pairRowSpace (L0 * N) (L0 * A * N)) := by
  have hsub := pairRowSpace_fromRows_left_le L0 R N A
  have h := spectral_extension_lower_bound (F := Fin k → ℝ) hne hsub hle hspec
  simpa [relativeDim] using h


/-- 给定实 `DEC` 见证，矩阵形式下界只需再假设 `W₀≠⊥` 与复谱条件。 -/
theorem spectral_lower_bound_of_DEC_witness {p r0 r n k : ℕ}
    (C : Matrix (Fin p) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (L0 : Matrix (Fin r0) (Fin n) ℝ) (N : Matrix (Fin n) (Fin k) ℝ)
    (hN : N.mulVecLin.range = (Matrix.fromRows (C * A) C).mulVecLin.ker)
    (R : Matrix (Fin r) (Fin n) ℝ)
    (hcond : let L := Matrix.fromRows L0 R
      rawAlgebraic C (C * A) L (L * A) ∧ rawSpectral C (C * A) L (L * A))
    (hne : pairRowSpace (L0 * N) (L0 * A * N) ≠ ⊥)
    (hspec : ∀ z : ℂ,
      finrank ℂ ↥(piLam (K := ℂ) z
        (Q1.Section00_EquivalentReformulation.Subsection03_Projections.StructureBound.pairComplex
          (pairRowSpace (Matrix.fromRows L0 R * N) (Matrix.fromRows L0 R * A * N))))
        = finrank ℂ ↥(pi1 (K := ℂ)
          (Q1.Section00_EquivalentReformulation.Subsection03_Projections.StructureBound.pairComplex
            (pairRowSpace (Matrix.fromRows L0 R * N) (Matrix.fromRows L0 R * A * N))))) :
    finrank ℝ ↥(pi1 (K := ℝ) (pairRowSpace (L0 * N) (L0 * A * N)) ⊔
        pi2 (K := ℝ) (pairRowSpace (L0 * N) (L0 * A * N))) + 1 -
        finrank ℝ ↥(pairRowSpace (L0 * N) (L0 * A * N)) ≤
      relativeDim (K := ℝ)
        (pairRowSpace (Matrix.fromRows L0 R * N) (Matrix.fromRows L0 R * A * N))
        (pairRowSpace (L0 * N) (L0 * A * N)) := by
  let L := Matrix.fromRows L0 R
  have hle : pi2 (K := ℝ) (pairRowSpace (L * N) (L * A * N)) ≤
      pi1 (K := ℝ) (pairRowSpace (L * N) (L * A * N)) := by
    have h := (raw_conditions_via_W C (C * A) L (L * A) N hN).1.mp hcond.1
    simpa [L, Matrix.mul_assoc] using h
  exact spectral_lower_bound_pairRowSpace L0 R N A hne hle hspec





section ComplexSpectral

variable {F : Type*} [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]

/-- 在复谱界中统一使用普通乘积模结构。 -/
local instance (priority := 10000) instProdModule : Module ℂ (F × F) :=
  Prod.instModule

/-- 复域上的空间谱下界。 -/
theorem spectral_extension_lower_bound_complex
    {W₀ W : Submodule ℂ (F × F)}
    (hne : W₀ ≠ ⊥) (hsub : W₀ ≤ W)
    (hle : pi2 (K := ℂ) W ≤ pi1 (K := ℂ) W)
    (hspec : ∀ z : ℂ, finrank ℂ ↥(piLam (K := ℂ) z W) =
      finrank ℂ ↥(pi1 (K := ℂ) W)) :
    finrank ℂ ↥(pi1 (K := ℂ) W₀ ⊔ pi2 (K := ℂ) W₀) + 1 -
        finrank ℂ ↥W₀ ≤
      finrank ℂ ↥W - finrank ℂ ↥W₀ := by
  have hdim0 : finrank ℂ ↥W₀ ≠ 0 := fun h => hne (Submodule.finrank_eq_zero.mp h)
  have hdimW0 : finrank ℂ ↥W₀ ≤ finrank ℂ ↥W := Submodule.finrank_mono hsub
  have hWpos : 0 < finrank ℂ ↥W :=
    lt_of_lt_of_le (Nat.pos_of_ne_zero hdim0) hdimW0
  have hdim2 : finrank ℂ ↥(pi2 (K := ℂ) W) ≤ finrank ℂ ↥(pi1 (K := ℂ) W) :=
    Submodule.finrank_mono hle
  have hsum := Q1.Section00_EquivalentReformulation.Subsection03_Projections.StructureBound.finrank_le_pi1_add_pi2 W
  have hpos : 0 < finrank ℂ ↥(pi1 (K := ℂ) W) := by omega
  have hfst : pi1 (K := ℂ) W₀ ≤ pi1 (K := ℂ) W := Submodule.map_mono hsub
  have hsnd : pi2 (K := ℂ) W₀ ≤ pi1 (K := ℂ) W := (Submodule.map_mono hsub).trans hle
  have hlower := (Q1.Section00_EquivalentReformulation.Subsection03_Projections.StructureBound.structure_bound
    (K := ℂ) (F := F) hle hpos hspec).1
  have hsup : finrank ℂ ↥(pi1 (K := ℂ) W₀ ⊔ pi2 (K := ℂ) W₀) ≤
      finrank ℂ ↥(pi1 (K := ℂ) W) := Submodule.finrank_mono (sup_le hfst hsnd)
  omega


/-- 复域 `DEC` 见证的矩阵形式谱下界。 -/
theorem spectral_lower_bound_of_DEC_witness_complex {p r0 r n k : ℕ}
    (C : Matrix (Fin p) (Fin n) ℂ) (A : Matrix (Fin n) (Fin n) ℂ)
    (L0 : Matrix (Fin r0) (Fin n) ℂ) (N : Matrix (Fin n) (Fin k) ℂ)
    (hN : N.mulVecLin.range = (Matrix.fromRows (C * A) C).mulVecLin.ker)
    (R : Matrix (Fin r) (Fin n) ℂ)
    (hcond : let L := Matrix.fromRows L0 R
      rawAlgebraic C (C * A) L (L * A) ∧ rawSpectral C (C * A) L (L * A))
    (hne : pairRowSpace (L0 * N) (L0 * A * N) ≠ ⊥) :
    finrank ℂ ↥(pi1 (K := ℂ) (pairRowSpace (L0 * N) (L0 * A * N)) ⊔
        pi2 (K := ℂ) (pairRowSpace (L0 * N) (L0 * A * N))) + 1 -
        finrank ℂ ↥(pairRowSpace (L0 * N) (L0 * A * N)) ≤
      relativeDim (K := ℂ)
        (pairRowSpace (Matrix.fromRows L0 R * N) (Matrix.fromRows L0 R * A * N))
        (pairRowSpace (L0 * N) (L0 * A * N)) := by
  let L := Matrix.fromRows L0 R
  have hW := raw_conditions_via_W C (C * A) L (L * A) N hN
  have hle : pi2 (K := ℂ) (pairRowSpace (L * N) (L * A * N)) ≤
      pi1 (K := ℂ) (pairRowSpace (L * N) (L * A * N)) := hW.1.mp hcond.1
  have hspec : ∀ z : ℂ, finrank ℂ ↥(piLam (K := ℂ) z (pairRowSpace (L * N) (L * A * N)))
      = finrank ℂ ↥(pi1 (K := ℂ) (pairRowSpace (L * N) (L * A * N))) := hW.2.mp hcond.2
  have h := spectral_extension_lower_bound_complex (F := Fin k → ℂ)
    hne (pairRowSpace_fromRows_left_le L0 R N A) hle hspec
  simpa [L, relativeDim] using h

end ComplexSpectral

/-- 在给定 `hle`/`hspec` 时，谱下界不超过新增自由行数。 -/
theorem spectral_lower_bound_of_witness_hspec {p r0 r n k : ℕ}
    (C : Matrix (Fin p) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (L0 : Matrix (Fin r0) (Fin n) ℝ) (R : Matrix (Fin r) (Fin n) ℝ)
    (N : Matrix (Fin n) (Fin k) ℝ)
    (hne : pairRowSpace (L0 * N) (L0 * A * N) ≠ ⊥)
    (hle : let W := pairRowSpace (Matrix.fromRows L0 R * N) (Matrix.fromRows L0 R * A * N)
      pi2 (K := ℝ) W ≤ pi1 (K := ℝ) W)
    (hspec : let W := pairRowSpace (Matrix.fromRows L0 R * N) (Matrix.fromRows L0 R * A * N)
      ∀ z : ℂ, finrank ℂ ↥(piLam (K := ℂ) z
        (Q1.Section00_EquivalentReformulation.Subsection03_Projections.StructureBound.pairComplex W))
        = finrank ℂ ↥(pi1 (K := ℂ)
          (Q1.Section00_EquivalentReformulation.Subsection03_Projections.StructureBound.pairComplex W))) :
    lowerBound040201 (pairRowSpace (L0 * N) (L0 * A * N)) ≤ r := by
  let W := pairRowSpace (Matrix.fromRows L0 R * N) (Matrix.fromRows L0 R * A * N)
  have h := spectral_lower_bound_pairRowSpace L0 R N A hne hle hspec
  have hrel := relativeDim_rowSpace_fromRows_le L0 R (rowPairMatrix N A)
  have hbridge := relativeDim_pair_eq_matrix L0 R N A
  rw [hbridge] at h
  simpa [lowerBound040201, W] using le_trans h hrel


/-- 用最小自由行见证的 `hle`/`hspec` 得到 `qMin` 下界。 -/
theorem qMin_lower_bound_of_witness_hspec {p r0 n k : ℕ}
    (C : Matrix (Fin p) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (L0 : Matrix (Fin r0) (Fin n) ℝ) (N : Matrix (Fin n) (Fin k) ℝ)
    (h : ∃ r, DEC C A L0 r)
    (Rmin : Matrix (Fin (minFreeRows C A L0 h)) (Fin n) ℝ)
    (hne : pairRowSpace (L0 * N) (L0 * A * N) ≠ ⊥)
    (hle : pi2 (K := ℝ)
      (pairRowSpace (Matrix.fromRows L0 Rmin * N) (Matrix.fromRows L0 Rmin * A * N)) ≤
      pi1 (K := ℝ)
        (pairRowSpace (Matrix.fromRows L0 Rmin * N) (Matrix.fromRows L0 Rmin * A * N)))
    (hspec : ∀ z : ℂ, finrank ℂ ↥(piLam (K := ℂ) z
        (Q1.Section00_EquivalentReformulation.Subsection03_Projections.StructureBound.pairComplex
          (pairRowSpace (Matrix.fromRows L0 Rmin * N) (Matrix.fromRows L0 Rmin * A * N))))
        = finrank ℂ ↥(pi1 (K := ℂ)
          (Q1.Section00_EquivalentReformulation.Subsection03_Projections.StructureBound.pairComplex
            (pairRowSpace (Matrix.fromRows L0 Rmin * N) (Matrix.fromRows L0 Rmin * A * N))))) :
    r0 + lowerBound040201 (pairRowSpace (L0 * N) (L0 * A * N)) ≤ qMin C A L0 h := by
  have hB := spectral_lower_bound_of_witness_hspec C A L0 Rmin N hne hle hspec
  simp only [qMin]
  omega


/-- `pairComplex` 复化不改变第一投影的维数。 -/
theorem finrank_pi1_pairComplex {F : Type*} [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ F] (W : Submodule ℝ (F × F)) :
    finrank ℂ ↥(pi1 (K := ℂ) (pairComplex W)) = finrank ℝ ↥(pi1 (K := ℝ) W) := by
  rw [pi1_pairComplex]
  exact Q1.Tools.Complexification.finrank_complexifySubmodule _

section RealComplexBridge

open Q1.Tools

/-- 实矩阵对的全复频率谱条件：每个复频率处铅笔的秩等于 `H` 的秩。 -/
def realSpectral040201 {ι : Type*} [Fintype ι] {k : ℕ}
    (H HA : Matrix ι (Fin k) ℝ) : Prop :=
  ∀ z : ℂ, (z • H.map (algebraMap ℝ ℂ) - HA.map (algebraMap ℝ ℂ)).rank = H.rank

variable {ι : Type*}

/-- `Complexification (ι → ℝ) × Complexification (ι → ℝ)` 上的标准直积模结构；
固定它以便 `π₁`、`π_λ` 与 `pairComplex` 使用同一条实例路径。 -/
abbrev pairProdModule :
    Module ℂ (Complexification (ι → ℝ) × Complexification (ι → ℝ)) := Prod.instModule

attribute [local instance 10000] pairProdModule

/-- 把复化行对空间的四个实坐标重排到复行对空间：
`((a,b),(c,d)) ↦ (a + ib, c + id)`。 -/
noncomputable def complexPairPi :
    (Complexification (ι → ℝ) × Complexification (ι → ℝ)) ≃ₗ[ℂ] ((ι → ℂ) × (ι → ℂ)) where
  toFun p := (complexifyPi p.1, complexifyPi p.2)
  invFun z := ((complexifyPi (ι := ι)).symm z.1, (complexifyPi (ι := ι)).symm z.2)
  left_inv p := by
    apply Prod.ext
    · exact (complexifyPi (ι := ι)).left_inv p.1
    · exact (complexifyPi (ι := ι)).left_inv p.2
  right_inv z := by
    apply Prod.ext
    · exact (complexifyPi (ι := ι)).right_inv z.1
    · exact (complexifyPi (ι := ι)).right_inv z.2
  map_add' p q := by
    apply Prod.ext
    · exact map_add (complexifyPi (ι := ι)) p.1 q.1
    · exact map_add (complexifyPi (ι := ι)) p.2 q.2
  map_smul' c p := by
    apply Prod.ext
    · exact map_smul (complexifyPi (ι := ι)) c p.1
    · exact map_smul (complexifyPi (ι := ι)) c p.2

@[simp] theorem complexPairPi_apply
    (p : Complexification (ι → ℝ) × Complexification (ι → ℝ)) :
    complexPairPi (ι := ι) p = (complexifyPi p.1, complexifyPi p.2) := rfl

/-- 点式交换：`complexPairPi ∘ complexifyProdLinear = rowPairComplexEquiv`。 -/
theorem complexPairPi_complexifyProdLinear
    (s : Complexification ((ι → ℝ) × (ι → ℝ))) :
    complexPairPi (ι := ι) (complexifyProdLinear (E := ι → ℝ) (F := ι → ℝ) s)
      = rowPairComplexEquiv (ι := ι) s := rfl

/-- 点式交换：第一投影在重排下与 `complexifyPi` 相容。 -/
theorem pi1_complexPairPi (u : Complexification (ι → ℝ) × Complexification (ι → ℝ)) :
    LinearMap.fst ℂ (ι → ℂ) (ι → ℂ) (complexPairPi (ι := ι) u)
      = complexifyPi (ι := ι)
          (LinearMap.fst ℂ (Complexification (ι → ℝ)) (Complexification (ι → ℝ)) u) := rfl

/-- 点式交换：方向投影 `π_λ` 在重排下与 `complexifyPi` 相容。 -/
theorem piLam_complexPairPi (z : ℂ)
    (u : Complexification (ι → ℝ) × Complexification (ι → ℝ)) :
    (z • LinearMap.fst ℂ (ι → ℂ) (ι → ℂ) - LinearMap.snd ℂ (ι → ℂ) (ι → ℂ))
        (complexPairPi (ι := ι) u)
      = complexifyPi (ι := ι)
          ((z • LinearMap.fst ℂ (Complexification (ι → ℝ)) (Complexification (ι → ℝ))
            - LinearMap.snd ℂ (Complexification (ι → ℝ)) (Complexification (ι → ℝ))) u) := by
  simp [complexPairPi_apply]

variable {q : Type*} [Fintype q] [Fintype ι]

/-- `pairComplex W` 在坐标重排 `complexPairPi` 下的像恰是复矩阵的行对空间。 -/
theorem map_pairComplex_eq_pairRowSpace (H HA : Matrix q ι ℝ) :
    (pairComplex (pairRowSpace H HA)).map
        (complexPairPi (ι := ι)).toLinearMap =
      pairRowSpace (H.map (algebraMap ℝ ℂ)) (HA.map (algebraMap ℝ ℂ)) := by
  rw [← map_complexifySubmodule_pairRowSpace H HA]
  unfold pairComplex
  apply Submodule.ext
  intro p
  simp only [Submodule.mem_map]
  constructor
  · rintro ⟨u, ⟨s, hs, hsu⟩, hup⟩
    subst hsu
    exact ⟨s, hs, by rw [← hup]; rfl⟩
  · rintro ⟨s, hs, hsp⟩
    exact ⟨complexifyProdLinear s, ⟨s, hs, rfl⟩, by rw [← hsp]; rfl⟩

/-- 第一投影在坐标重排下不变（相差 `complexifyPi`）。 -/
theorem pi1_pairComplex_bridge (H HA : Matrix q ι ℝ) :
    pi1 (K := ℂ) (pairRowSpace (H.map (algebraMap ℝ ℂ)) (HA.map (algebraMap ℝ ℂ))) =
      (pi1 (K := ℂ) (pairComplex (pairRowSpace H HA))).map
        (complexifyPi (ι := ι)).toLinearMap := by
  rw [← map_pairComplex_eq_pairRowSpace H HA]
  apply Submodule.ext
  intro x
  simp only [pi1, Submodule.mem_map]
  constructor
  · rintro ⟨u, ⟨s, hs, hsu⟩, hxu⟩
    refine ⟨LinearMap.fst ℂ (Complexification (ι → ℝ)) (Complexification (ι → ℝ)) s,
      ⟨s, hs, rfl⟩, ?_⟩
    rw [← hxu, ← hsu]
    exact (pi1_complexPairPi (ι := ι) s).symm
  · rintro ⟨u, ⟨s, hs, hsu⟩, hxu⟩
    subst hsu
    exact ⟨complexPairPi (ι := ι) s, ⟨s, hs, rfl⟩, by
      rw [← hxu]
      exact pi1_complexPairPi (ι := ι) s⟩

/-- 方向投影 `π_λ` 在坐标重排下不变（相差 `complexifyPi`）。 -/
theorem piLam_pairComplex_bridge (H HA : Matrix q ι ℝ) (z : ℂ) :
    piLam (K := ℂ) z (pairRowSpace (H.map (algebraMap ℝ ℂ)) (HA.map (algebraMap ℝ ℂ))) =
      (piLam (K := ℂ) z (pairComplex (pairRowSpace H HA))).map
        (complexifyPi (ι := ι)).toLinearMap := by
  rw [← map_pairComplex_eq_pairRowSpace H HA]
  apply Submodule.ext
  intro x
  simp only [piLam, Submodule.mem_map]
  constructor
  · rintro ⟨u, ⟨s, hs, hsu⟩, hxu⟩
    refine ⟨(z • LinearMap.fst ℂ (Complexification (ι → ℝ)) (Complexification (ι → ℝ))
        - LinearMap.snd ℂ (Complexification (ι → ℝ)) (Complexification (ι → ℝ))) s,
      ⟨s, hs, rfl⟩, ?_⟩
    rw [← hxu, ← hsu]
    exact (piLam_complexPairPi (ι := ι) z s).symm
  · rintro ⟨u, ⟨s, hs, hsu⟩, hxu⟩
    subst hsu
    exact ⟨complexPairPi (ι := ι) s, ⟨s, hs, rfl⟩, by
      rw [← hxu]
      exact piLam_complexPairPi (ι := ι) z s⟩

/-- 复化不改变矩阵的秩（任意有限行/列索引）。 -/
theorem rank_map_ofReal_general (H HA : Matrix q ι ℝ) :
    (H.map (algebraMap ℝ ℂ)).rank = H.rank := by
  have h2 := congrArg (fun S : Submodule ℂ (ι → ℂ) => finrank ℂ ↥S)
    (pi1_pairComplex_bridge H HA)
  simp only [LinearEquiv.finrank_map_eq] at h2
  rw [pi1_pairRowSpace] at h2
  rw [pi1_pairComplex, Q1.Tools.Complexification.finrank_complexifySubmodule,
    pi1_pairRowSpace, ← rank_eq_finrank_rowSpace (H.map (algebraMap ℝ ℂ)),
    ← rank_eq_finrank_rowSpace H] at h2
  exact h2

/-- **矩阵复谱桥**：实数据在全复频率下的谱条件推出 `pairComplex` 上的投影维数条件；
对任意有限列索引成立。 -/
theorem fullSpectrum_pairBridge_of_forall_rank (H HA : Matrix q ι ℝ)
    (h : ∀ z : ℂ,
      (z • H.map (algebraMap ℝ ℂ) - HA.map (algebraMap ℝ ℂ)).rank = H.rank) :
    ∀ z : ℂ,
      finrank ℂ ↥(piLam (K := ℂ) z (pairComplex (pairRowSpace H HA))) =
        finrank ℂ ↥(pi1 (K := ℂ) (pairComplex (pairRowSpace H HA))) := by
  have hrank := rank_map_ofReal_general H HA
  have hcomp : compressedSpectral (H.map (algebraMap ℝ ℂ)) (HA.map (algebraMap ℝ ℂ)) := by
    intro z
    rw [h z, hrank]
  have hspec := (conditions_via_W_complex H HA).2.mp hcomp
  intro z
  have h1 : finrank ℂ ↥(piLam (K := ℂ) z (pairRowSpace (H.map (algebraMap ℝ ℂ))
        (HA.map (algebraMap ℝ ℂ)))) =
      finrank ℂ ↥(piLam (K := ℂ) z (pairComplex (pairRowSpace H HA))) := by
    rw [piLam_pairComplex_bridge H HA z]
    exact LinearEquiv.finrank_map_eq (complexifyPi (ι := ι)) _
  have h2 : finrank ℂ ↥(pi1 (K := ℂ) (pairRowSpace (H.map (algebraMap ℝ ℂ))
        (HA.map (algebraMap ℝ ℂ)))) =
      finrank ℂ ↥(pi1 (K := ℂ) (pairComplex (pairRowSpace H HA))) := by
    rw [pi1_pairComplex_bridge H HA]
    exact LinearEquiv.finrank_map_eq (complexifyPi (ι := ι)) _
  rw [← h1, ← h2]
  exact hspec z

/-- **目标 2（`fullSpectrum_pairBridge`）**：由 `realSpectral040201 H HA` 推出
`pairComplex (pairRowSpace H HA)` 上 `π_λ` 与 `π₁` 的复维数相等。 -/
theorem fullSpectrum_pairBridge {k : ℕ} (H HA : Matrix q (Fin k) ℝ)
    (h : realSpectral040201 H HA) :
    ∀ z : ℂ,
      finrank ℂ ↥(piLam (K := ℂ) z (pairComplex (pairRowSpace H HA))) =
        finrank ℂ ↥(pi1 (K := ℂ) (pairComplex (pairRowSpace H HA))) :=
  fullSpectrum_pairBridge_of_forall_rank H HA h

/-- `fullSpectrum_pairBridge` 的 `fromRows` 形式（TODO 中的精确签名）。 -/
theorem fullSpectrum_pairBridge_fromRows {r₀ r n k : ℕ}
    (L₀ : Matrix (Fin r₀) (Fin n) ℝ) (R : Matrix (Fin r) (Fin n) ℝ)
    (N : Matrix (Fin n) (Fin k) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (h : realSpectral040201 (Matrix.fromRows L₀ R * N) (Matrix.fromRows L₀ R * A * N)) :
    ∀ z : ℂ,
      finrank ℂ ↥(piLam (K := ℂ) z
        (pairComplex (pairRowSpace (Matrix.fromRows L₀ R * N)
          (Matrix.fromRows L₀ R * A * N)))) =
      finrank ℂ ↥(pi1 (K := ℂ)
        (pairComplex (pairRowSpace (Matrix.fromRows L₀ R * N)
          (Matrix.fromRows L₀ R * A * N)))) :=
  fullSpectrum_pairBridge (Matrix.fromRows L₀ R * N) (Matrix.fromRows L₀ R * A * N) h

end RealComplexBridge


/-- 实数据谱条件直接给固定阶下界 `≤ r`（目标 3 的无假设版）。 -/
theorem spectral_lower_bound_of_real_witness {p r0 r n k : ℕ}
    (C : Matrix (Fin p) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (L0 : Matrix (Fin r0) (Fin n) ℝ) (R : Matrix (Fin r) (Fin n) ℝ)
    (N : Matrix (Fin n) (Fin k) ℝ)
    (hne : pairRowSpace (L0 * N) (L0 * A * N) ≠ ⊥)
    (hle : pi2 (K := ℝ)
      (pairRowSpace (Matrix.fromRows L0 R * N) (Matrix.fromRows L0 R * A * N)) ≤
      pi1 (K := ℝ)
        (pairRowSpace (Matrix.fromRows L0 R * N) (Matrix.fromRows L0 R * A * N)))
    (hreal : realSpectral040201 (Matrix.fromRows L0 R * N)
      (Matrix.fromRows L0 R * A * N)) :
    lowerBound040201 (pairRowSpace (L0 * N) (L0 * A * N)) ≤ r :=
  spectral_lower_bound_of_witness_hspec C A L0 R N hne hle
    (fullSpectrum_pairBridge_fromRows L0 R N A hreal)

/-- 实数据最小自由行见证给 `qMin` 下界（目标 4 的无假设版）。 -/
theorem qMin_lower_bound_of_real_witness {p r0 n k : ℕ}
    (C : Matrix (Fin p) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (L0 : Matrix (Fin r0) (Fin n) ℝ) (N : Matrix (Fin n) (Fin k) ℝ)
    (h : ∃ r, DEC C A L0 r)
    (Rmin : Matrix (Fin (minFreeRows C A L0 h)) (Fin n) ℝ)
    (hne : pairRowSpace (L0 * N) (L0 * A * N) ≠ ⊥)
    (hle : pi2 (K := ℝ)
      (pairRowSpace (Matrix.fromRows L0 Rmin * N) (Matrix.fromRows L0 Rmin * A * N)) ≤
      pi1 (K := ℝ)
        (pairRowSpace (Matrix.fromRows L0 Rmin * N) (Matrix.fromRows L0 Rmin * A * N)))
    (hreal : realSpectral040201 (Matrix.fromRows L0 Rmin * N)
      (Matrix.fromRows L0 Rmin * A * N)) :
    r0 + lowerBound040201 (pairRowSpace (L0 * N) (L0 * A * N)) ≤ qMin C A L0 h :=
  qMin_lower_bound_of_witness_hspec C A L0 N h Rmin hne hle
    (fullSpectrum_pairBridge_fromRows L0 Rmin N A hreal)




open Matrix

/-- 04.02.01 的实数据复域 `DEC` 接口（G3：设计 `R` 实、秩与谱按 `ℂ` 计）。
复用 02.03.03 的权威定义，此处只做本成果命名空间内的缩写。 -/
abbrev DECℂ {p r0 n : ℕ}
    (C : Matrix (Fin p) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (L0 : Matrix (Fin r0) (Fin n) ℝ) (r : ℕ) : Prop :=
  Q1.Section02_FeasibilityCertificates.Subsection03_Certificates.ExactDecision.DECℂ C A L0 r

/-- 实矩阵复化不改变秩。 -/
private theorem rank_map_real {a b : Type*} [Fintype a] [Fintype b]
    (M : Matrix a b ℝ) :
    (M.map (algebraMap ℝ ℂ)).rank = M.rank :=
  rank_map_ofReal_general M 0

/-- 复化不改变 (5a)：若复化数据的 `rawAlgebraic` 成立，则实数据也成立。 -/
private theorem rawAlgebraic_of_map {a b c : Type*} [Fintype a] [Fintype b] [Fintype c]
    {C CA : Matrix a c ℝ} {L LA : Matrix b c ℝ}
    (h : rawAlgebraic (C.map (algebraMap ℝ ℂ)) (CA.map (algebraMap ℝ ℂ))
      (L.map (algebraMap ℝ ℂ)) (LA.map (algebraMap ℝ ℂ))) :
    rawAlgebraic C CA L LA := by
  unfold rawAlgebraic at h ⊢
  have e1 : Matrix.fromRows (LA.map (algebraMap ℝ ℂ))
      (Matrix.fromRows (L.map (algebraMap ℝ ℂ))
        (Matrix.fromRows (CA.map (algebraMap ℝ ℂ)) (C.map (algebraMap ℝ ℂ))))
      = (Matrix.fromRows LA (Matrix.fromRows L (Matrix.fromRows CA C))).map (algebraMap ℝ ℂ) := by
    simp only [← Matrix.fromRows_map]
  have e2 : Matrix.fromRows (L.map (algebraMap ℝ ℂ))
      (Matrix.fromRows (CA.map (algebraMap ℝ ℂ)) (C.map (algebraMap ℝ ℂ)))
      = (Matrix.fromRows L (Matrix.fromRows CA C)).map (algebraMap ℝ ℂ) := by
    simp only [← Matrix.fromRows_map]
  rw [e1, e2] at h
  simpa only [rank_map_real] using h

/-- 实矩阵的 `(λ • M - N).map` 等于 `λ` 复化后的复矩阵铅笔。 -/
private theorem map_smul_sub_real {a b : Type*} [Fintype a] [Fintype b]
    (M N : Matrix a b ℝ) (lam : ℝ) :
    ((lam • M - N).map (algebraMap ℝ ℂ))
      = (algebraMap ℝ ℂ lam) • M.map (algebraMap ℝ ℂ) - N.map (algebraMap ℝ ℂ) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    map_sub, map_mul]

/-- 复化不改变 (5b)：若复化数据对所有复频率的 `rawSpectral` 成立，则实数据对所有实频率成立。 -/
private theorem rawSpectral_of_map {a b c : Type*} [Fintype a] [Fintype b] [Fintype c]
    {C CA : Matrix a c ℝ} {L LA : Matrix b c ℝ}
    (h : rawSpectral (C.map (algebraMap ℝ ℂ)) (CA.map (algebraMap ℝ ℂ))
      (L.map (algebraMap ℝ ℂ)) (LA.map (algebraMap ℝ ℂ))) :
    rawSpectral C CA L LA := by
  intro lam
  have hlam := h (algebraMap ℝ ℂ lam)
  have hL : Matrix.fromRows ((lam • L - LA).map (algebraMap ℝ ℂ))
      (Matrix.fromRows (CA.map (algebraMap ℝ ℂ)) (C.map (algebraMap ℝ ℂ)))
      = (Matrix.fromRows (lam • L - LA) (Matrix.fromRows CA C)).map (algebraMap ℝ ℂ) := by
    simp only [← Matrix.fromRows_map]
  have hR : Matrix.fromRows (L.map (algebraMap ℝ ℂ))
      (Matrix.fromRows (CA.map (algebraMap ℝ ℂ)) (C.map (algebraMap ℝ ℂ)))
      = (Matrix.fromRows L (Matrix.fromRows CA C)).map (algebraMap ℝ ℂ) := by
    simp only [← Matrix.fromRows_map]
  rw [← map_smul_sub_real L LA lam] at hlam
  rw [hL, hR] at hlam
  simpa only [rank_map_real] using hlam

/-- `(5b)` 复化后仍成立：实数据的复谱 `DECℂ` 见证给出实 `DEC` 见证。 -/
theorem DEC_of_DECℂ {p r0 n : ℕ}
    (C : Matrix (Fin p) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (L0 : Matrix (Fin r0) (Fin n) ℝ) (r : ℕ) (h : DECℂ C A L0 r) :
    DEC C A L0 r := by
  obtain ⟨R, h1, h2⟩ := h
  refine ⟨R, ?_, ?_⟩
  · apply rawAlgebraic_of_map
    simpa only [Matrix.map_mul] using h1
  · apply rawSpectral_of_map
    simpa only [Matrix.map_mul] using h2

/-- **核的复化桥**：若实矩阵 `P, N` 满足 `range N = ker P`，则复化后仍满足。 -/
private theorem range_map_mulVecLin_eq_ker_map {p n k : ℕ}
    (N : Matrix (Fin n) (Fin k) ℝ) (P : Matrix (Fin p ⊕ Fin p) (Fin n) ℝ)
    (hN : N.mulVecLin.range = P.mulVecLin.ker) :
    (N.map (algebraMap ℝ ℂ)).mulVecLin.range
      = (P.map (algebraMap ℝ ℂ)).mulVecLin.ker := by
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
  have hdim_range : finrank ℂ ↥((N.map (algebraMap ℝ ℂ)).mulVecLin.range) = N.rank := by
    rw [Matrix.range_mulVecLin, ← Matrix.rank_eq_finrank_span_cols (N.map (algebraMap ℝ ℂ)),
      rank_map_real]
  have hdim_ker : finrank ℂ ↥((P.map (algebraMap ℝ ℂ)).mulVecLin.ker) = N.rank := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (P.map (algebraMap ℝ ℂ)).mulVecLin
    have hrange : finrank ℂ ↥((P.map (algebraMap ℝ ℂ)).mulVecLin.range)
        = (P.map (algebraMap ℝ ℂ)).rank := by
      rw [Matrix.range_mulVecLin, ← Matrix.rank_eq_finrank_span_cols (P.map (algebraMap ℝ ℂ))]
    have hfn : finrank ℂ (Fin n → ℂ) = n := by simp
    have hrank : (P.map (algebraMap ℝ ℂ)).rank = P.rank := rank_map_real P
    rw [hrange, hfn] at hrn
    have hkerC : finrank ℂ ↥((P.map (algebraMap ℝ ℂ)).mulVecLin.ker) = n - P.rank := by
      omega
    have hrnR := LinearMap.finrank_range_add_finrank_ker P.mulVecLin
    have hrangeR : finrank ℝ ↥(P.mulVecLin.range) = P.rank := by
      rw [Matrix.range_mulVecLin, ← Matrix.rank_eq_finrank_span_cols P]
    have hfnR : finrank ℝ (Fin n → ℝ) = n := by simp
    rw [hrangeR, hfnR] at hrnR
    have hkerR : finrank ℝ ↥(P.mulVecLin.ker) = n - P.rank := by
      omega
    have hNrank : N.rank = finrank ℝ ↥(P.mulVecLin.ker) := by
      rw [← hN, Matrix.range_mulVecLin, ← Matrix.rank_eq_finrank_span_cols N]
    calc finrank ℂ ↥((P.map (algebraMap ℝ ℂ)).mulVecLin.ker) = n - P.rank := hkerC
      _ = finrank ℝ ↥(P.mulVecLin.ker) := hkerR.symm
      _ = N.rank := hNrank.symm
  exact Submodule.eq_of_le_of_finrank_eq hsub (by rw [hdim_range, hdim_ker])

/-- **`DECℂ` 见证的全部实条件**：同一见证 `R` 同时给出实 `DEC` 条件、
`π₂ ≤ π₁` 与全复频率的谱条件。 -/
theorem DECℂ_witness_realConditions {p r0 r n k : ℕ}
    (C : Matrix (Fin p) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (L0 : Matrix (Fin r0) (Fin n) ℝ) (N : Matrix (Fin n) (Fin k) ℝ)
    (hN : N.mulVecLin.range = (Matrix.fromRows (C * A) C).mulVecLin.ker)
    (h : DECℂ C A L0 r) :
    ∃ R : Matrix (Fin r) (Fin n) ℝ,
      let L := Matrix.fromRows L0 R
      rawAlgebraic C (C * A) L (L * A) ∧ rawSpectral C (C * A) L (L * A) ∧
        pi2 (K := ℝ) (pairRowSpace (L * N) (L * A * N)) ≤
          pi1 (K := ℝ) (pairRowSpace (L * N) (L * A * N)) ∧
        realSpectral040201 (L * N) (L * A * N) := by
  obtain ⟨R, hcond⟩ := h
  refine ⟨R, ?_⟩
  dsimp only
  have hA : rawAlgebraic C (C * A) (Matrix.fromRows L0 R) (Matrix.fromRows L0 R * A) := by
    apply rawAlgebraic_of_map
    simpa only [Matrix.map_mul] using hcond.1
  have hS : rawSpectral C (C * A) (Matrix.fromRows L0 R) (Matrix.fromRows L0 R * A) := by
    apply rawSpectral_of_map
    simpa only [Matrix.map_mul] using hcond.2
  refine ⟨hA, hS, ?_, ?_⟩
  · exact (raw_conditions_via_W C (C * A) (Matrix.fromRows L0 R)
      (Matrix.fromRows L0 R * A) N hN).1.mp hA
  · have hNc : (N.map (algebraMap ℝ ℂ)).mulVecLin.range
        = (Matrix.fromRows ((C.map (algebraMap ℝ ℂ)) * (A.map (algebraMap ℝ ℂ)))
            (C.map (algebraMap ℝ ℂ))).mulVecLin.ker := by
      have hP : Matrix.fromRows ((C.map (algebraMap ℝ ℂ)) * (A.map (algebraMap ℝ ℂ)))
          (C.map (algebraMap ℝ ℂ)) = (Matrix.fromRows (C * A) C).map (algebraMap ℝ ℂ) := by
        rw [Matrix.fromRows_map, Matrix.map_mul]
      rw [hP]
      exact range_map_mulVecLin_eq_ker_map N (Matrix.fromRows (C * A) C) hN
    have hcomp : compressedSpectral
        ((Matrix.fromRows L0 R).map (algebraMap ℝ ℂ) * N.map (algebraMap ℝ ℂ))
        (((Matrix.fromRows L0 R).map (algebraMap ℝ ℂ) * A.map (algebraMap ℝ ℂ))
          * N.map (algebraMap ℝ ℂ)) := by
      exact (rawSpectral_iff_compressed (C.map (algebraMap ℝ ℂ))
        ((C.map (algebraMap ℝ ℂ)) * (A.map (algebraMap ℝ ℂ)))
        ((Matrix.fromRows L0 R).map (algebraMap ℝ ℂ))
        ((Matrix.fromRows L0 R).map (algebraMap ℝ ℂ) * A.map (algebraMap ℝ ℂ))
        (N.map (algebraMap ℝ ℂ)) hNc).mp (by
          simpa only [Matrix.map_mul] using hcond.2)
    intro z
    have hz := hcomp z
    have hz' : (z • ((Matrix.fromRows L0 R * N).map (algebraMap ℝ ℂ))
        - ((Matrix.fromRows L0 R * A * N).map (algebraMap ℝ ℂ))).rank
        = ((Matrix.fromRows L0 R * N).map (algebraMap ℝ ℂ)).rank := by
      simpa only [Matrix.map_mul, Matrix.mul_assoc] using hz
    simpa only [rank_map_real] using hz'

/-- 固定阶谱下界：只假设实数据复域 `DECℂ` 见证。 -/
theorem spectral_lower_bound_of_DECℂ {p r0 r n k : ℕ}
    (C : Matrix (Fin p) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (L0 : Matrix (Fin r0) (Fin n) ℝ) (N : Matrix (Fin n) (Fin k) ℝ)
    (hN : N.mulVecLin.range = (Matrix.fromRows (C * A) C).mulVecLin.ker)
    (h : DECℂ C A L0 r)
    (hne : pairRowSpace (L0 * N) (L0 * A * N) ≠ ⊥) :
    lowerBound040201 (pairRowSpace (L0 * N) (L0 * A * N)) ≤ r := by
  obtain ⟨R, _, _, hle, hreal⟩ := DECℂ_witness_realConditions C A L0 N hN h
  exact spectral_lower_bound_of_real_witness C A L0 R N hne hle hreal

/-- `DECℂ` 下的最小自由行数。 -/
noncomputable def minFreeRowsℂ {p r0 n : ℕ}
    (C : Matrix (Fin p) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (L0 : Matrix (Fin r0) (Fin n) ℝ) (h : ∃ r, DECℂ C A L0 r) : ℕ := by
  classical
  exact Nat.find h

/-- `minFreeRowsℂ` 确实可达。 -/
theorem DECℂ_minFreeRows {p r0 n : ℕ}
    (C : Matrix (Fin p) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (L0 : Matrix (Fin r0) (Fin n) ℝ) (h : ∃ r, DECℂ C A L0 r) :
    DECℂ C A L0 (minFreeRowsℂ C A L0 h) := by
  classical
  exact Nat.find_spec h

/-- 复谱意义下的最小总行数。 -/
noncomputable def qMinℂ {p r0 n : ℕ}
    (C : Matrix (Fin p) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (L0 : Matrix (Fin r0) (Fin n) ℝ) (h : ∃ r, DECℂ C A L0 r) : ℕ :=
  r0 + minFreeRowsℂ C A L0 h

/-- **最小阶谱下界（复谱 / G3）**：`DECℂ` 的最小总行数满足谱下界。 -/
theorem qMinℂ_lower_bound {p r0 n k : ℕ}
    (C : Matrix (Fin p) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (L0 : Matrix (Fin r0) (Fin n) ℝ) (N : Matrix (Fin n) (Fin k) ℝ)
    (hN : N.mulVecLin.range = (Matrix.fromRows (C * A) C).mulVecLin.ker)
    (h : ∃ r, DECℂ C A L0 r)
    (hne : pairRowSpace (L0 * N) (L0 * A * N) ≠ ⊥) :
    r0 + lowerBound040201 (pairRowSpace (L0 * N) (L0 * A * N)) ≤ qMinℂ C A L0 h := by
  have hb := spectral_lower_bound_of_DECℂ C A L0 N hN (DECℂ_minFreeRows C A L0 h) hne
  simp only [qMinℂ]
  omega

/-- 在实 `DEC` 的 `qMin` 见证上额外假设复谱条件时的最小阶下界。 -/
theorem qMin_lower_bound_of_DECℂ {p r0 n k : ℕ}
    (C : Matrix (Fin p) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (L0 : Matrix (Fin r0) (Fin n) ℝ) (N : Matrix (Fin n) (Fin k) ℝ)
    (hN : N.mulVecLin.range = (Matrix.fromRows (C * A) C).mulVecLin.ker)
    (h : ∃ r, DEC C A L0 r)
    (hℂ : DECℂ C A L0 (qMin C A L0 h - r0))
    (hne : pairRowSpace (L0 * N) (L0 * A * N) ≠ ⊥) :
    r0 + lowerBound040201 (pairRowSpace (L0 * N) (L0 * A * N)) ≤ qMin C A L0 h := by
  have hb := spectral_lower_bound_of_DECℂ C A L0 N hN hℂ hne
  simp only [qMin] at hb ⊢
  omega

/-- 复谱最小阶不小于实最小阶：`qMin ≤ qMinℂ`。 -/
theorem qMin_le_qMinℂ {p r0 n : ℕ}
    (C : Matrix (Fin p) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (L0 : Matrix (Fin r0) (Fin n) ℝ)
    (h : ∃ r, DEC C A L0 r) (hℂ : ∃ r, DECℂ C A L0 r) :
    qMin C A L0 h ≤ qMinℂ C A L0 hℂ := by
  have hdec : DEC C A L0 (minFreeRowsℂ C A L0 hℂ) :=
    DEC_of_DECℂ C A L0 (minFreeRowsℂ C A L0 hℂ) (DECℂ_minFreeRows C A L0 hℂ)
  have hle := minFreeRows_le C A L0 h hdec
  simp only [qMin, qMinℂ]
  omega


/-- 若实 `qMin` 的自由行数恰好满足复谱 `DECℂ`，则实、复两个最小阶相等。 -/
theorem qMin_eq_qMinℂ_of_DECℂ_at_qMin {p r0 n : ℕ}
    (C : Matrix (Fin p) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (L0 : Matrix (Fin r0) (Fin n) ℝ)
    (h : ∃ r, DEC C A L0 r)
    (hℂ : DECℂ C A L0 (qMin C A L0 h - r0)) :
    qMin C A L0 h = qMinℂ C A L0 ⟨qMin C A L0 h - r0, hℂ⟩ := by
  classical
  let hℂex : ∃ r, DECℂ C A L0 r := ⟨qMin C A L0 h - r0, hℂ⟩
  have hle1 : minFreeRows C A L0 h ≤ minFreeRowsℂ C A L0 hℂex :=
    minFreeRows_le C A L0 h
      (DEC_of_DECℂ C A L0 (minFreeRowsℂ C A L0 hℂex)
        (DECℂ_minFreeRows C A L0 hℂex))
  have hle2 : minFreeRowsℂ C A L0 hℂex ≤ minFreeRows C A L0 h := by
    have hq : qMin C A L0 h - r0 = minFreeRows C A L0 h := by simp [qMin]
    exact Nat.find_min' hℂex (hq ▸ hℂ)
  change qMin C A L0 h = r0 + minFreeRowsℂ C A L0 hℂex
  simp only [qMin]
  omega


/-- `qMinℂ` 对应的自由行数满足 `DECℂ`。 -/
theorem DECℂ_qMinℂ {p r0 n : ℕ}
    (C : Matrix (Fin p) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (L0 : Matrix (Fin r0) (Fin n) ℝ) (h : ∃ r, DECℂ C A L0 r) :
    DECℂ C A L0 (qMinℂ C A L0 h - r0) := by
  simpa [qMinℂ] using DECℂ_minFreeRows C A L0 h

/-- `qMinℂ` 不超过任何可行总行数。 -/
theorem qMinℂ_le {p r0 n : ℕ}
    (C : Matrix (Fin p) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (L0 : Matrix (Fin r0) (Fin n) ℝ) (h : ∃ r, DECℂ C A L0 r)
    {q : ℕ} (hr0 : r0 ≤ q) (hq : DECℂ C A L0 (q - r0)) :
    qMinℂ C A L0 h ≤ q := by
  classical
  have hle : minFreeRowsℂ C A L0 h ≤ q - r0 := Nat.find_min' h hq
  change r0 + minFreeRowsℂ C A L0 h ≤ q
  omega

end Q1.Section04_MinimalOrder.Subsection02_SpectralBounds.SpectralBounds040201
