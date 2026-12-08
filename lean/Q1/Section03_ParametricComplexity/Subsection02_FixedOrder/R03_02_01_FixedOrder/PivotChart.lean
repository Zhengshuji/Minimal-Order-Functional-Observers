import Q1.Section03_ParametricComplexity.Subsection02_FixedOrder.R03_02_01_FixedOrder.PivotFactorization
import Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.R00_02_01_AttainablePairs.MatrixBridge
import Q1.Section00_EquivalentReformulation.Subsection01_Compression.R00_01_02_CompressionCriterion.Algebraic
import Q1.Section02_FeasibilityCertificates.Subsection03_Certificates.R02_03_02_GramCertificate.Claim11_MinorsGram
import Q1.Section02_FeasibilityCertificates.Subsection03_Certificates.R02_03_03_ExactDecision.RatDescent

/-! Fixed-order charts with prescribed rows and a full complex-frequency test. -/

namespace Q1.Section03_ParametricComplexity.Subsection02_FixedOrder.PivotChart

open Matrix
open Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.AttainablePairs
open Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion
open Q1.Section02_FeasibilityCertificates.Subsection03_Certificates.GramCertificate
open Q1.Section02_FeasibilityCertificates.Subsection02_SpectralForms.WindowMatrix
open Q1.Section03_ParametricComplexity.Subsection02_FixedOrder.PivotFactorization

/-- Numbered rows obtained by putting the specified rows before the free rows. -/
def assembledRows {K : Type*} {r₀ r q n : ℕ} (e : Fin r₀ ⊕ Fin r ≃ Fin q)
    (L₀ : Matrix (Fin r₀) (Fin n) K) (R : Matrix (Fin r) (Fin n) K) :
    Matrix (Fin q) (Fin n) K :=
  fun i => Sum.elim L₀ R (e.symm i)

@[simp] theorem assembledRows_inl {K : Type*} {r₀ r q n : ℕ}
    (e : Fin r₀ ⊕ Fin r ≃ Fin q) (L₀ : Matrix (Fin r₀) (Fin n) K)
    (R : Matrix (Fin r) (Fin n) K) (i : Fin r₀) :
    assembledRows e L₀ R (e (Sum.inl i)) = L₀ i := by
  unfold assembledRows
  rw [e.symm_apply_apply]
  rfl

@[simp] theorem assembledRows_inr {K : Type*} {r₀ r q n : ℕ}
    (e : Fin r₀ ⊕ Fin r ≃ Fin q) (L₀ : Matrix (Fin r₀) (Fin n) K)
    (R : Matrix (Fin r) (Fin n) K) (i : Fin r) :
    assembledRows e L₀ R (e (Sum.inr i)) = R i := by
  unfold assembledRows
  rw [e.symm_apply_apply]
  rfl

/-- The same two matrices enter both the prescribed and the free row equations. -/
def chartRows {K : Type*} [Field K] {r₀ r q n k : ℕ} {d : Type*}
    (e : Fin r₀ ⊕ Fin r ≃ Fin q) (L₀ : Matrix (Fin r₀) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K) (A : Matrix (Fin n) (Fin n) K)
    (D : Matrix d (Fin k ⊕ Fin k) K) (H HA : Matrix (Fin q) (Fin k) K) : Prop :=
  (∀ i, H (e (Sum.inl i)) = (L₀ * N) i ∧ HA (e (Sum.inl i)) = (L₀ * (A * N)) i) ∧
  ∀ i, D *ᵥ Sum.elim (H (e (Sum.inr i))) (HA (e (Sum.inr i))) = 0

/-- The chart row equations are exactly the rows realizable by a single
free-row matrix with the prescribed prefix. -/
theorem chartRows_iff_exists_rows {K : Type*} [Field K] {r₀ r q n k : ℕ} {d : Type*}
    (e : Fin r₀ ⊕ Fin r ≃ Fin q) (L₀ : Matrix (Fin r₀) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K) (A : Matrix (Fin n) (Fin n) K)
    (D : Matrix d (Fin k ⊕ Fin k) K)
    (hD : ∀ w, D *ᵥ w = 0 ↔ w ∈ rowSpace (rowPairMatrix N A))
    (H HA : Matrix (Fin q) (Fin k) K) :
    chartRows e L₀ N A D H HA ↔
      ∃ R : Matrix (Fin r) (Fin n) K, assembledRows e L₀ R * N = H ∧
        assembledRows e L₀ R * (A * N) = HA := by
  classical
  constructor
  · rintro ⟨h₀, hfree⟩
    have hpre (i : Fin r) : ∃ v : Fin n → K,
        v ᵥ* rowPairMatrix N A = Sum.elim (H (e (Sum.inr i))) (HA (e (Sum.inr i))) :=
      (mem_rowSpace_iff_exists_vecMul _ _).mp ((hD _).mp (hfree i))
    choose R hR using hpre
    refine ⟨R, ?_, ?_⟩
    · ext i j
      obtain ⟨a, rfl⟩ := e.surjective i
      rcases a with a | a
      · exact (congrArg (fun v => (v ᵥ* N) j) (assembledRows_inl e L₀ R a)).trans
          (congrFun (h₀ a).1 j).symm
      · exact (congrArg (fun v => (v ᵥ* N) j) (assembledRows_inr e L₀ R a)).trans
          (congrFun (hR a) (Sum.inl j))
    · ext i j
      obtain ⟨a, rfl⟩ := e.surjective i
      rcases a with a | a
      · exact (congrArg (fun v => (v ᵥ* (A * N)) j) (assembledRows_inl e L₀ R a)).trans
          (congrFun (h₀ a).2 j).symm
      · exact (congrArg (fun v => (v ᵥ* (A * N)) j) (assembledRows_inr e L₀ R a)).trans
          (congrFun (hR a) (Sum.inr j))
  · rintro ⟨R, rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · intro i
      constructor <;> funext a <;> simp [Matrix.mul_apply]
    · intro i
      apply (hD _).mpr
      apply (mem_rowSpace_iff_exists_vecMul _ _).mpr
      refine ⟨R i, ?_⟩
      funext j
      cases j <;> simp [rowPairMatrix, Matrix.mul_apply, Matrix.vecMul, dotProduct]

/-- A finite-dimensional row space has an annihilator matrix over its own
coefficient field, obtained by writing the quotient map in coordinates. -/
theorem exists_chart_annihilator {K I : Type*} [Field K] [Fintype I]
    (W : Submodule K (I → K)) :
    ∃ (d : ℕ) (D : Matrix (Fin d) I K), ∀ w, D *ᵥ w = 0 ↔ w ∈ W := by
  classical
  let E := (Module.finBasis K ((I → K) ⧸ W)).equivFun
  let f := E.toLinearMap.comp W.mkQ
  refine ⟨_, LinearMap.toMatrix' f, fun w => ?_⟩
  have h : LinearMap.toMatrix' f *ᵥ w = f w :=
    LinearMap.congr_fun (Matrix.toLin'_toMatrix' f) w
  rw [h]
  change E (W.mkQ w) = 0 ↔ w ∈ W
  rw [← map_zero E]
  exact E.injective.eq_iff.trans (Submodule.Quotient.mk_eq_zero W)

/-- A rational annihilator still cuts out exactly the row space of the
matrix after extending scalars to the reals. -/
theorem chart_annihilator_rat_real {I J d : Type*} [Fintype I] [Fintype J] [Fintype d]
    (M : Matrix I J ℚ) (D : Matrix d J ℚ)
    (hD : ∀ w, D *ᵥ w = 0 ↔ w ∈ rowSpace M) :
    ∀ w, D.map (algebraMap ℚ ℝ) *ᵥ w = 0 ↔ w ∈ rowSpace (M.map (algebraMap ℚ ℝ)) := by
  classical
  let MR := M.map (algebraMap ℚ ℝ)
  let DR := D.map (algebraMap ℚ ℝ)
  have hQ : D.mulVecLin.ker = rowSpace M := by
    ext w
    exact hD w
  have hprod : D * M.transpose = 0 := by
    ext i j
    have hz := (hD (M j)).mpr (Submodule.subset_span ⟨j, rfl⟩)
    exact congrFun hz i
  have hprodR : DR * MR.transpose = 0 := by
    have hz := congrArg (fun T : Matrix d I ℚ => T.map (algebraMap ℚ ℝ)) hprod
    rw [Matrix.map_mul] at hz
    have hzero : (0 : Matrix d I ℚ).map (algebraMap ℚ ℝ) = 0 := by
      ext i j
      change algebraMap ℚ ℝ 0 = 0
      exact map_zero _
    rw [hzero] at hz
    exact hz
  have hle : rowSpace MR ≤ DR.mulVecLin.ker := by
    apply Submodule.span_le.mpr
    rintro w ⟨i, rfl⟩
    change DR *ᵥ MR i = 0
    funext j
    exact congrFun (congrFun hprodR j) i
  have hnullQ := LinearMap.finrank_range_add_finrank_ker D.mulVecLin
  have hnullR := LinearMap.finrank_range_add_finrank_ker DR.mulVecLin
  change D.rank + Module.finrank ℚ ↥(D.mulVecLin.ker) = _ at hnullQ
  change DR.rank + Module.finrank ℝ ↥(DR.mulVecLin.ker) = _ at hnullR
  rw [hQ, ← rank_eq_finrank_rowSpace, Module.finrank_pi_fintype] at hnullQ
  change (D.map (algebraMap ℚ ℝ)).rank + Module.finrank ℝ ↥(DR.mulVecLin.ker) = _ at hnullR
  rw [rank_map_ratReal_arb, Module.finrank_pi_fintype] at hnullR
  simp at hnullQ hnullR
  have hdim : Module.finrank ℝ ↥(rowSpace MR) = M.rank := by
    rw [← rank_eq_finrank_rowSpace]
    exact rank_map_ratReal_arb M
  have heq : rowSpace MR = DR.mulVecLin.ker := Submodule.eq_of_le_of_finrank_eq hle (by omega)
  intro w
  change w ∈ DR.mulVecLin.ker ↔ w ∈ rowSpace MR
  rw [heq]

/-- The annihilator can be chosen rational even though its row-space test
will be used over the reals. -/
theorem exists_rat_chart_annihilator {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J ℚ) :
    ∃ (d : ℕ) (D : Matrix (Fin d) J ℚ), ∀ w,
      D.map (algebraMap ℚ ℝ) *ᵥ w = 0 ↔ w ∈ rowSpace (M.map (algebraMap ℚ ℝ)) := by
  obtain ⟨d, D, hD⟩ := exists_chart_annihilator (rowSpace M)
  exact ⟨d, D, chart_annihilator_rat_real M D hD⟩

/-- The rational row-pair data can be supplied directly to a real chart. -/
theorem exists_rat_rowPair_annihilator {n k : ℕ} (N : Matrix (Fin n) (Fin k) ℚ)
    (A : Matrix (Fin n) (Fin n) ℚ) :
    ∃ (d : ℕ) (D : Matrix (Fin d) (Fin k ⊕ Fin k) ℚ), ∀ w,
      D.map (algebraMap ℚ ℝ) *ᵥ w = 0 ↔
        w ∈ rowSpace (rowPairMatrix (N.map (algebraMap ℚ ℝ)) (A.map (algebraMap ℚ ℝ))) := by
  have hmap : (rowPairMatrix N A).map (algebraMap ℚ ℝ) =
      rowPairMatrix (N.map (algebraMap ℚ ℝ)) (A.map (algebraMap ℚ ℝ)) := by
    ext i j
    rcases j with j | j
    · rfl
    · have hcast : (A * N).map (algebraMap ℚ ℝ) =
          A.map (algebraMap ℚ ℝ) * N.map (algebraMap ℚ ℝ) := Matrix.map_mul
      exact congrFun (congrFun hcast i) j
  rw [← hmap]
  exact exists_rat_chart_annihilator (rowPairMatrix N A)

/-- Real reduced pencil and its full complex-frequency condition. -/
def fullSpectrum {q k : ℕ} (H HA : Matrix (Fin q) (Fin k) ℝ) (ω : ℕ) : Prop :=
  ∀ z : ℂ, (z • H.map (algebraMap ℝ ℂ) - HA.map (algebraMap ℝ ℂ)).rank = ω

/-- A real identity pivot remains an identity pivot after scalar extension. -/
theorem fullSpectrum_pivot_iff {q k ω : ℕ} (X G : Matrix (Fin q) (Fin ω) ℝ)
    (B : Matrix (Fin ω) (Fin k) ℝ) (j : Fin ω → Fin k) (hj : B.submatrix id j = 1) :
    fullSpectrum (X * B) (G * B) ω ↔ fullSpectrum X G ω := by
  classical
  have hjC : (B.map (algebraMap ℝ ℂ)).submatrix id j = 1 := by
    ext a b
    have hreal : B a (j b) = (1 : Matrix (Fin ω) (Fin ω) ℝ) a b :=
      congrFun (congrFun hj a) b
    change algebraMap ℝ ℂ (B a (j b)) = (1 : Matrix (Fin ω) (Fin ω) ℂ) a b
    rw [hreal]
    by_cases h : a = b <;> simp [Matrix.one_apply, h]
  have hr (z : ℂ) :
      (z • (X * B).map (algebraMap ℝ ℂ) - (G * B).map (algebraMap ℝ ℂ)).rank =
      (z • X.map (algebraMap ℝ ℂ) - G.map (algebraMap ℝ ℂ)).rank := by
    simpa only [Matrix.map_mul] using
      rank_pencil_of_identity_pivot (X.map (algebraMap ℝ ℂ)) (G.map (algebraMap ℝ ℂ))
        (B.map (algebraMap ℝ ℂ)) j hjC z
  exact ⟨fun h z => (hr z).symm.trans (h z), fun h z => (hr z).trans (h z)⟩

/-- Reduced Gram equation, with the window dimensions inherited from Section 02. -/
def reducedGram {q ω : ℕ} (X G : Matrix (Fin q) (Fin ω) ℝ) : Prop :=
  let Z := windowMatrix (minorFamily (ω := ω) X G) ω
  ∃ x : Fin (2 * ω) → ℝ, (Z.transpose * Z) *ᵥ x = windowOne (K := ℝ) ω

private theorem exists_reduced_factor {q ω : ℕ}
    (X G : Matrix (Fin q) (Fin ω) ℝ) (hr : X.rank = ω) :
    ∃ F : Matrix (Fin q) (Fin q) ℝ, G = F * X := by
  have htop : rowSpace X = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_eq le_top
    rw [rank_eq_finrank_rowSpace] at hr
    simpa using hr
  exact exists_factor_of_rowSpace_le X G (htop ▸ le_top)

/-- Full column rank makes Proposition 1（02.03.02） applicable to every reduced second block. -/
theorem reducedGram_iff_fullSpectrum {q ω : ℕ} (X G : Matrix (Fin q) (Fin ω) ℝ)
    (hω : 1 ≤ ω) (hr : X.rank = ω) :
    reducedGram X G ↔ fullSpectrum X G ω :=
  (claim11_iff_gram X G hω hr (exists_reduced_factor X G hr)).symm

/-- A zero compressed pair is attainable exactly when both fixed blocks
vanish. The zero free-row matrix then realizes it. -/
theorem exists_zero_compressed_pair_iff {K : Type*} [Field K] {r₀ r q n k : ℕ}
    (e : Fin r₀ ⊕ Fin r ≃ Fin q) (L₀ : Matrix (Fin r₀) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K) (A : Matrix (Fin n) (Fin n) K) :
    (∃ R : Matrix (Fin r) (Fin n) K, assembledRows e L₀ R * N = 0 ∧
        assembledRows e L₀ R * (A * N) = 0) ↔ L₀ * N = 0 ∧ L₀ * (A * N) = 0 := by
  constructor
  · rintro ⟨R, hN, hA⟩
    refine ⟨?_, ?_⟩ <;> ext i j
    · exact (congrArg (fun v => (v ᵥ* N) j) (assembledRows_inl e L₀ R i)).symm.trans
        (congrFun (congrFun hN (e (Sum.inl i))) j)
    · exact (congrArg (fun v => (v ᵥ* (A * N)) j) (assembledRows_inl e L₀ R i)).symm.trans
        (congrFun (congrFun hA (e (Sum.inl i))) j)
  · rintro ⟨hN, hA⟩
    refine ⟨0, ?_, ?_⟩ <;> ext i j
    · obtain ⟨a, rfl⟩ := e.surjective i
      rcases a with a | a
      · exact (congrArg (fun v => (v ᵥ* N) j) (assembledRows_inl e L₀ 0 a)).trans
          (congrFun (congrFun hN a) j)
      · exact (congrArg (fun v => (v ᵥ* N) j) (assembledRows_inr e L₀ 0 a)).trans
          (by change ((0 : Fin n → K) ᵥ* _) j = 0; simp)
    · obtain ⟨a, rfl⟩ := e.surjective i
      rcases a with a | a
      · exact (congrArg (fun v => (v ᵥ* (A * N)) j) (assembledRows_inl e L₀ 0 a)).trans
          (congrFun (congrFun hA a) j)
      · exact (congrArg (fun v => (v ᵥ* (A * N)) j) (assembledRows_inr e L₀ 0 a)).trans
          (by change ((0 : Fin n → K) ᵥ* _) j = 0; simp)

/-- Correctness of the positive-rank pivot charts with the coordinate
matrix kept as a shared witness for all the row equations. -/
theorem exists_pivot_chart_iff {r₀ r q n k ω : ℕ} {d : Type*}
    (e : Fin r₀ ⊕ Fin r ≃ Fin q) (L₀ : Matrix (Fin r₀) (Fin n) ℝ)
    (N : Matrix (Fin n) (Fin k) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix d (Fin k ⊕ Fin k) ℝ)
    (hD : ∀ w, D *ᵥ w = 0 ↔ w ∈ rowSpace (rowPairMatrix N A)) (hω : 1 ≤ ω) :
    (∃ (j : Fin ω ↪ Fin k) (X G : Matrix (Fin q) (Fin ω) ℝ)
        (B : Matrix (Fin ω) (Fin k) ℝ),
        X.rank = ω ∧ B.submatrix id j = 1 ∧
          chartRows e L₀ N A D (X * B) (G * B) ∧ reducedGram X G) ↔
      ∃ R : Matrix (Fin r) (Fin n) ℝ,
        let L := assembledRows e L₀ R
        let H := L * N
        let HA := L * (A * N)
        H.rank = ω ∧ (∃ F : Matrix (Fin q) (Fin q) ℝ, HA = F * H) ∧
          fullSpectrum H HA ω := by
  constructor
  · rintro ⟨j, X, G, B, hr, hj, hrows, hgram⟩
    obtain ⟨R, hH, hHA⟩ :=
      (chartRows_iff_exists_rows e L₀ N A D hD (X * B) (G * B)).mp hrows
    obtain ⟨F, hF⟩ := exists_reduced_factor X G hr
    refine ⟨R, ?_⟩
    change (assembledRows e L₀ R * N).rank = ω ∧
      (∃ F : Matrix (Fin q) (Fin q) ℝ,
        assembledRows e L₀ R * (A * N) = F * (assembledRows e L₀ R * N)) ∧
      fullSpectrum (assembledRows e L₀ R * N) (assembledRows e L₀ R * (A * N)) ω
    rw [hH, hHA]
    refine ⟨(rank_mul_of_identity_pivot X B j hj).trans hr, ⟨F, ?_⟩, ?_⟩
    · rw [hF, Matrix.mul_assoc]
    · exact (fullSpectrum_pivot_iff X G B j hj).mpr
        ((reducedGram_iff_fullSpectrum X G hω hr).mp hgram)
  · rintro ⟨R, hr, ⟨F, hF⟩, hspec⟩
    let H := assembledRows e L₀ R * N
    let HA := assembledRows e L₀ R * (A * N)
    obtain ⟨j, _, B, ⟨hXB, hj⟩, _⟩ := exists_pivot_factorization H hr
    let X := H.submatrix id j
    let G := F * X
    have hGB : G * B = HA := by
      rw [show G = F * X from rfl, Matrix.mul_assoc, hXB]
      exact hF.symm
    have hX : X.rank = ω := by
      rw [← rank_mul_of_identity_pivot X B j hj, hXB]
      exact hr
    have hrows := (chartRows_iff_exists_rows e L₀ N A D hD H HA).mpr ⟨R, rfl, rfl⟩
    have hc : fullSpectrum (X * B) (G * B) ω := by rwa [hXB, hGB]
    refine ⟨j, X, G, B, hX, hj, ?_, ?_⟩
    · rwa [hXB, hGB]
    · exact (reducedGram_iff_fullSpectrum X G hω hX).mpr
        ((fullSpectrum_pivot_iff X G B j hj).mp hc)

end Q1.Section03_ParametricComplexity.Subsection02_FixedOrder.PivotChart
