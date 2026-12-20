import Q1.Section03_ParametricComplexity.Subsection02_FixedOrder.R03_02_01_FixedOrder.PivotChart
import Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.R03_01_03_RankGram.RankConsistencyMain

/-! The pivot, fixed-row, and free-row equations form one linear system in the
entries of the same coordinate matrix. -/

namespace Q1.Section03_ParametricComplexity.Subsection02_FixedOrder.PivotChart

open Matrix

abbrev EquationIndex (r₀ r k ω : ℕ) (d : Type*) :=
  (Fin ω × Fin ω) ⊕ (Fin r₀ × Fin k) ⊕ (Fin r₀ × Fin k) ⊕ (Fin r × d)

def chartLhs {r₀ r q k ω : ℕ} {d : Type*} (e : Fin r₀ ⊕ Fin r ≃ Fin q)
    (j : Fin ω → Fin k) (X G : Matrix (Fin q) (Fin ω) ℝ)
    (D : Matrix d (Fin k ⊕ Fin k) ℝ) (b : Fin ω × Fin k → ℝ) :
    EquationIndex r₀ r k ω d → ℝ :=
  let B : Matrix (Fin ω) (Fin k) ℝ := fun a l => b (a, l)
  let H := X * B
  let HA := G * B
  fun
    | .inl p => B p.1 (j p.2)
    | .inr (.inl p) => H (e (Sum.inl p.1)) p.2
    | .inr (.inr (.inl p)) => HA (e (Sum.inl p.1)) p.2
    | .inr (.inr (.inr p)) =>
        (D *ᵥ Sum.elim (H (e (Sum.inr p.1))) (HA (e (Sum.inr p.1)))) p.2

def chartRhs {r₀ r n k ω : ℕ} {d : Type*}
    (L₀ : Matrix (Fin r₀) (Fin n) ℝ) (N : Matrix (Fin n) (Fin k) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) : EquationIndex r₀ r k ω d → ℝ
  | .inl p => (1 : Matrix (Fin ω) (Fin ω) ℝ) p.1 p.2
  | .inr (.inl p) => (L₀ * N) p.1 p.2
  | .inr (.inr (.inl p)) => (L₀ * (A * N)) p.1 p.2
  | .inr (.inr (.inr _)) => 0

/-- One vector collects every row equation and the identity pivot equations. -/
theorem chartLhs_eq_iff {r₀ r q n k ω : ℕ} {d : Type*}
    (e : Fin r₀ ⊕ Fin r ≃ Fin q) (j : Fin ω → Fin k)
    (L₀ : Matrix (Fin r₀) (Fin n) ℝ) (N : Matrix (Fin n) (Fin k) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (X G : Matrix (Fin q) (Fin ω) ℝ)
    (D : Matrix d (Fin k ⊕ Fin k) ℝ) (B : Matrix (Fin ω) (Fin k) ℝ) :
    chartLhs e j X G D (fun p => B p.1 p.2) = chartRhs L₀ N A ↔
      B.submatrix id j = 1 ∧ chartRows e L₀ N A D (X * B) (G * B) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · ext a l
      exact congrFun h (Sum.inl (a, l))
    · intro i
      exact ⟨funext fun l => congrFun h (Sum.inr (Sum.inl (i, l))),
        funext fun l => congrFun h (Sum.inr (Sum.inr (Sum.inl (i, l))))⟩
    · intro i
      exact funext fun t => congrFun h (Sum.inr (Sum.inr (Sum.inr (i, t))))
  · rintro ⟨hj, hfixed, hfree⟩
    funext i
    rcases i with p | p | p | p
    · exact congrFun (congrFun hj p.1) p.2
    · exact congrFun (hfixed p.1).1 p.2
    · exact congrFun (hfixed p.1).2 p.2
    · exact congrFun (hfree p.1) p.2

set_option maxHeartbeats 1000000 in
private def chartLinear {r₀ r q k ω : ℕ} {d : Type*}
    (e : Fin r₀ ⊕ Fin r ≃ Fin q) (j : Fin ω → Fin k)
    (X G : Matrix (Fin q) (Fin ω) ℝ) (D : Matrix d (Fin k ⊕ Fin k) ℝ) :
    (Fin ω × Fin k → ℝ) →ₗ[ℝ] (EquationIndex r₀ r k ω d → ℝ) where
  toFun := chartLhs e j X G D
  map_add' b c := by
    let B : Matrix (Fin ω) (Fin k) ℝ := fun a l => b (a, l)
    let C : Matrix (Fin ω) (Fin k) ℝ := fun a l => c (a, l)
    funext i
    rcases i with p | p | p | p
    · rfl
    · change (X * (B + C)) (e (Sum.inl p.1)) p.2 = _
      rw [Matrix.mul_add]
      rfl
    · change (G * (B + C)) (e (Sum.inl p.1)) p.2 = _
      rw [Matrix.mul_add]
      rfl
    · let i := e (Sum.inr p.1)
      change (D *ᵥ Sum.elim ((X * (B + C)) i) ((G * (B + C)) i)) p.2 = _
      rw [Matrix.mul_add, Matrix.mul_add]
      have h : Sum.elim ((X * B + X * C) i) ((G * B + G * C) i) =
          Sum.elim ((X * B) i) ((G * B) i) + Sum.elim ((X * C) i) ((G * C) i) := by
        funext x
        cases x <;> rfl
      rw [h, Matrix.mulVec_add]
      rfl
  map_smul' t b := by
    let B : Matrix (Fin ω) (Fin k) ℝ := fun a l => b (a, l)
    funext i
    rcases i with p | p | p | p
    · rfl
    · change (X * (t • B)) (e (Sum.inl p.1)) p.2 = _
      rw [Matrix.mul_smul]
      rfl
    · change (G * (t • B)) (e (Sum.inl p.1)) p.2 = _
      rw [Matrix.mul_smul]
      rfl
    · let i := e (Sum.inr p.1)
      change (D *ᵥ Sum.elim ((X * (t • B)) i) ((G * (t • B)) i)) p.2 = _
      rw [Matrix.mul_smul, Matrix.mul_smul]
      have h : Sum.elim ((t • (X * B)) i) ((t • (G * B)) i) =
          t • Sum.elim ((X * B) i) ((G * B) i) := by
        funext x
        cases x <;> rfl
      rw [h, Matrix.mulVec_smul]
      rfl

/-- The coefficient matrix of the joint pivot and row system. -/
noncomputable def chartMatrix {r₀ r q k ω : ℕ} {d : Type*} [Fintype d] [DecidableEq d]
    (e : Fin r₀ ⊕ Fin r ≃ Fin q) (j : Fin ω → Fin k)
    (X G : Matrix (Fin q) (Fin ω) ℝ) (D : Matrix d (Fin k ⊕ Fin k) ℝ) :
    Matrix (EquationIndex r₀ r k ω d) (Fin ω × Fin k) ℝ :=
  LinearMap.toMatrix' (chartLinear e j X G D)

/-- `chartMatrix` 与 `chartLhs` 的公开接口：乘一个系数向量等于对应的线性式。 -/
theorem chartMatrix_mulVec_eq_chartLhs {r₀ r q k ω : ℕ} {d : Type*}
    [Fintype d] [DecidableEq d] (e : Fin r₀ ⊕ Fin r ≃ Fin q)
    (j : Fin ω → Fin k) (X G : Matrix (Fin q) (Fin ω) ℝ)
    (D : Matrix d (Fin k ⊕ Fin k) ℝ) (b : Fin ω × Fin k → ℝ) :
    chartMatrix e j X G D *ᵥ b = chartLhs e j X G D b :=
  LinearMap.congr_fun (Matrix.toLin'_toMatrix' (chartLinear e j X G D)) b

theorem exists_chartMatrix_solution_iff {r₀ r q n k ω : ℕ} {d : Type*}
    [Fintype d] [DecidableEq d] (e : Fin r₀ ⊕ Fin r ≃ Fin q) (j : Fin ω → Fin k)
    (L₀ : Matrix (Fin r₀) (Fin n) ℝ) (N : Matrix (Fin n) (Fin k) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (X G : Matrix (Fin q) (Fin ω) ℝ)
    (D : Matrix d (Fin k ⊕ Fin k) ℝ) :
    (∃ b, chartMatrix e j X G D *ᵥ b = chartRhs L₀ N A) ↔
      ∃ B : Matrix (Fin ω) (Fin k) ℝ, B.submatrix id j = 1 ∧
        chartRows e L₀ N A D (X * B) (G * B) := by
  have h (b : Fin ω × Fin k → ℝ) : chartMatrix e j X G D *ᵥ b = chartLhs e j X G D b :=
    LinearMap.congr_fun (Matrix.toLin'_toMatrix' (chartLinear e j X G D)) b
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨fun a l => b (a, l), (chartLhs_eq_iff e j L₀ N A X G D _).mp ?_⟩
    rw [← h b]
    exact hb
  · rintro ⟨B, hB⟩
    refine ⟨fun p => B p.1 p.2, ?_⟩
    rw [h]
    exact (chartLhs_eq_iff e j L₀ N A X G D B).mpr hB

open Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.RankGram.RankConsistency
open Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.RankGram.RankConsistency.Claim8SumSquares

/-- The augmented-rank criterion works for the chart's structured index types
after enumerating their finite row and column sets. -/
theorem exists_mulVec_iff_rank_augmented {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J ℝ) (c : I → ℝ) :
    let er := (Fintype.equivFin I).symm
    let ec := (Fintype.equivFin J).symm
    (∃ b, M *ᵥ b = c) ↔
      (augment (M.submatrix er ec) (c ∘ er)).rank = (M.submatrix er ec).rank := by
  classical
  let er := (Fintype.equivFin I).symm
  let ec := (Fintype.equivFin J).symm
  change (∃ b, M *ᵥ b = c) ↔
    (augment (M.submatrix er ec) (c ∘ er)).rank = (M.submatrix er ec).rank
  rw [rank_augment_eq_iff]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b ∘ ec, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.submatrix_mulVec_equiv,
      show (b ∘ ec) ∘ ec.symm = b from funext (fun i => by simp), hb]
  · rintro ⟨b, hb⟩
    rw [Matrix.mulVecLin_apply, Matrix.submatrix_mulVec_equiv] at hb
    refine ⟨b ∘ ec.symm, ?_⟩
    funext i
    obtain ⟨a, rfl⟩ := er.surjective i
    exact congrFun hb a

/-- The chart consistency test, with no quantified coordinate matrix. -/
noncomputable def chartRankTest {r₀ r q n k ω : ℕ} {d : Type*}
    [Fintype d] [DecidableEq d] (e : Fin r₀ ⊕ Fin r ≃ Fin q) (j : Fin ω → Fin k)
    (L₀ : Matrix (Fin r₀) (Fin n) ℝ) (N : Matrix (Fin n) (Fin k) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (X G : Matrix (Fin q) (Fin ω) ℝ)
    (D : Matrix d (Fin k ⊕ Fin k) ℝ) : Prop :=
  let er := (Fintype.equivFin (EquationIndex r₀ r k ω d)).symm
  let ec := (Fintype.equivFin (Fin ω × Fin k)).symm
  let M := (chartMatrix e j X G D).submatrix er ec
  (augment M (chartRhs L₀ N A ∘ er)).rank = M.rank

theorem chartRankTest_iff_exists_coordinates {r₀ r q n k ω : ℕ} {d : Type*}
    [Fintype d] [DecidableEq d] (e : Fin r₀ ⊕ Fin r ≃ Fin q) (j : Fin ω → Fin k)
    (L₀ : Matrix (Fin r₀) (Fin n) ℝ) (N : Matrix (Fin n) (Fin k) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (X G : Matrix (Fin q) (Fin ω) ℝ)
    (D : Matrix d (Fin k ⊕ Fin k) ℝ) :
    chartRankTest e j L₀ N A X G D ↔
      ∃ B : Matrix (Fin ω) (Fin k) ℝ, B.submatrix id j = 1 ∧
        chartRows e L₀ N A D (X * B) (G * B) :=
  (exists_mulVec_iff_rank_augmented (chartMatrix e j X G D) (chartRhs L₀ N A)).symm.trans
    (exists_chartMatrix_solution_iff e j L₀ N A X G D)

/-- Correctness of the rank-test and Gram chart for a positive compressed rank.
Only the reduced blocks and the Gram certificate are quantified in the chart. -/
theorem exists_rank_test_chart_iff {r₀ r q n k ω : ℕ} {d : Type*}
    [Fintype d] [DecidableEq d] (e : Fin r₀ ⊕ Fin r ≃ Fin q)
    (L₀ : Matrix (Fin r₀) (Fin n) ℝ) (N : Matrix (Fin n) (Fin k) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (D : Matrix d (Fin k ⊕ Fin k) ℝ)
    (hD : ∀ w, D *ᵥ w = 0 ↔ w ∈
      Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion.rowSpace
        (Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.AttainablePairs.rowPairMatrix N A))
    (hω : 1 ≤ ω) :
    (∃ (j : Fin ω ↪ Fin k) (X G : Matrix (Fin q) (Fin ω) ℝ),
        0 < elemSymm X ω ∧ chartRankTest e j L₀ N A X G D ∧ reducedGram X G) ↔
      ∃ R : Matrix (Fin r) (Fin n) ℝ,
        let L := assembledRows e L₀ R
        let H := L * N
        let HA := L * (A * N)
        H.rank = ω ∧ (∃ F : Matrix (Fin q) (Fin q) ℝ, HA = F * H) ∧
          fullSpectrum H HA ω := by
  refine Iff.trans ?_ (exists_pivot_chart_iff e L₀ N A D hD hω)
  constructor
  · rintro ⟨j, X, G, hX, htest, hgram⟩
    obtain ⟨B, hj, hrows⟩ := (chartRankTest_iff_exists_coordinates e j L₀ N A X G D).mp htest
    have hle : X.rank ≤ ω := by simpa using Matrix.rank_le_card_width X
    have hge := (elemSymm_pos_iff_rank_ge X ω).mp hX
    exact ⟨j, X, G, B, le_antisymm hle hge, hj, hrows, hgram⟩
  · rintro ⟨j, X, G, B, hX, hj, hrows, hgram⟩
    exact ⟨j, X, G, (elemSymm_pos_iff_rank_ge X ω).mpr hX.ge,
      (chartRankTest_iff_exists_coordinates e j L₀ N A X G D).mpr ⟨B, hj, hrows⟩, hgram⟩

private theorem zero_of_rank_zero {q k : ℕ} (H : Matrix (Fin q) (Fin k) ℝ)
    (h : H.rank = 0) : H = 0 := by
  rw [Matrix.rank_eq_finrank_span_cols] at h
  have hbot : Submodule.span ℝ (Set.range H.col) = ⊥ := Submodule.finrank_eq_zero.mp h
  ext i j
  have hj : H.col j ∈ Submodule.span ℝ (Set.range H.col) :=
    Submodule.subset_span ⟨j, rfl⟩
  rw [hbot] at hj
  have hcol : H.col j = 0 := by simpa using hj
  exact congrFun hcol i

/-- Combining the zero and positive compressed-rank cases gives the complete
algebraic chart test for the fixed number of row slots. -/
theorem fixed_order_charts_iff {r₀ r q n k : ℕ} {d : Type*}
    [Fintype d] [DecidableEq d] (e : Fin r₀ ⊕ Fin r ≃ Fin q)
    (L₀ : Matrix (Fin r₀) (Fin n) ℝ) (N : Matrix (Fin n) (Fin k) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (D : Matrix d (Fin k ⊕ Fin k) ℝ)
    (hD : ∀ w, D *ᵥ w = 0 ↔ w ∈
      Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion.rowSpace
        (Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.AttainablePairs.rowPairMatrix N A)) :
    (L₀ * N = 0 ∧ L₀ * (A * N) = 0 ∨
      ∃ ω, 1 ≤ ω ∧ ∃ (j : Fin ω ↪ Fin k) (X G : Matrix (Fin q) (Fin ω) ℝ),
        0 < elemSymm X ω ∧ chartRankTest e j L₀ N A X G D ∧ reducedGram X G) ↔
      ∃ R : Matrix (Fin r) (Fin n) ℝ,
        let L := assembledRows e L₀ R
        let H := L * N
        let HA := L * (A * N)
        (∃ F : Matrix (Fin q) (Fin q) ℝ, HA = F * H) ∧ fullSpectrum H HA H.rank := by
  constructor
  · rintro (hzero | ⟨ω, hω, hchart⟩)
    · obtain ⟨R, hN, hA⟩ := (exists_zero_compressed_pair_iff e L₀ N A).mpr hzero
      refine ⟨R, ?_⟩
      change (∃ F : Matrix (Fin q) (Fin q) ℝ, assembledRows e L₀ R * (A * N) =
        F * (assembledRows e L₀ R * N)) ∧
        fullSpectrum (assembledRows e L₀ R * N) (assembledRows e L₀ R * (A * N))
          (assembledRows e L₀ R * N).rank
      rw [hN, hA]
      exact ⟨⟨0, by simp⟩, by simp [fullSpectrum]⟩
    · obtain ⟨R, hr, hF, hspec⟩ := (exists_rank_test_chart_iff e L₀ N A D hD hω).mp hchart
      exact ⟨R, hF, hr.symm ▸ hspec⟩
  · rintro ⟨R, ⟨F, hF⟩, hspec⟩
    let H := assembledRows e L₀ R * N
    by_cases hz : H.rank = 0
    · have hN : H = 0 := zero_of_rank_zero H hz
      have hA : assembledRows e L₀ R * (A * N) = 0 := by
        rw [show assembledRows e L₀ R * (A * N) = F * H from hF, hN, Matrix.mul_zero]
      exact Or.inl ((exists_zero_compressed_pair_iff e L₀ N A).mp ⟨R, hN, hA⟩)
    · have hω : 1 ≤ H.rank := Nat.one_le_iff_ne_zero.mpr hz
      exact Or.inr ⟨H.rank, hω, (exists_rank_test_chart_iff e L₀ N A D hD hω).mpr
        ⟨R, rfl, ⟨F, hF⟩, hspec⟩⟩

end Q1.Section03_ParametricComplexity.Subsection02_FixedOrder.PivotChart
