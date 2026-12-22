import Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.R02_03_01_QuotientFreeRows.Statements

/-! R02_03_01_QuotientFreeRows 的辅助引理。 -/

namespace Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.QuotientFreeRows

open Module LinearMap Matrix
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion
open Q1.Tools.LinearAlgebra.Subsection02_Subspaces.AttainablePairs
open Q1.Tools.LinearAlgebra.Subsection03_Projections.RowSpaceForm
open Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.SystemModel
open Q1.Section02_EquivalentReformulation.Tools.PairBridge
variable {K : Type*} [Field K]

@[simp] theorem pairRowMapProd_apply {n k : ℕ} (N : Matrix (Fin n) (Fin k) K)
    (A : Matrix (Fin n) (Fin n) K) (u : Fin n → K) :
    pairRowMapProd N A u = (rowMul N u, rowMul (A * N) u) :=
  rfl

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
theorem map_splitEquiv_symm_map_splitEquiv {k : ℕ}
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

theorem map_splitEquiv_map_splitEquiv_symm {k : ℕ}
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

/-- 实矩阵的核空间在复化后仍是核空间。 -/
theorem range_complexify_mulVecLin_eq_ker_complexify {p n k : ℕ}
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
      Q1.Tools.LinearAlgebra.RealComplexRank.rank_map_ofReal]
  have hdim_ker : Module.finrank ℂ ↥((P.map (algebraMap ℝ ℂ)).mulVecLin.ker) = N.rank := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (P.map (algebraMap ℝ ℂ)).mulVecLin
    have hrange : Module.finrank ℂ ↥((P.map (algebraMap ℝ ℂ)).mulVecLin.range)
        = (P.map (algebraMap ℝ ℂ)).rank := by
      rw [Matrix.range_mulVecLin, ← Matrix.rank_eq_finrank_span_cols (P.map (algebraMap ℝ ℂ))]
    have hfn : Module.finrank ℂ (Fin n → ℂ) = n := by simp
    have hrank : (P.map (algebraMap ℝ ℂ)).rank = P.rank :=
      Q1.Tools.LinearAlgebra.RealComplexRank.rank_map_ofReal P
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
theorem validRows_iff_projection_conditions {n p r0 k : ℕ}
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
  have hc := Q1.Tools.LinearAlgebra.Subsection03_Projections.RowSpaceForm.conditions_via_W_complex_of_real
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
theorem validRows_congr_of_pairRowSpace_eq {n p r0 k : ℕ}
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

/-- 存在可行设计等价于存在满足 `ValidRows` 的实自由行块。 -/
theorem feasible_iff_exists_validRows {n p r0 : ℕ} (D : SystemData n p r0) :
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

end Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.QuotientFreeRows
