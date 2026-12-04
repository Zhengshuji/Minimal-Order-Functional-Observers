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

end Q1.Section04_MinimalOrder.Subsection02_SpectralBounds.SpectralBounds040201
