import Q1.Section03_ParametricComplexity.Subsection00_FeasibleOrderLegacy.R03_01_01_MinimalOrderTheorem.MatrixPairBridge
import Q1.Section00_EquivalentReformulation.Subsection03_Projections.R00_03_02_StructureBound.RealComplex
import Q1.Section00_EquivalentReformulation.Subsection03_Projections.R00_03_01_RowSpaceForm.Main
import Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.R00_02_02_Sandwich.Sandwich
import Q1.Section03_ParametricComplexity.Subsection00_FeasibleOrderLegacy.R03_01_01_MinimalOrderTheorem.Auxiliary
import Q1.Section03_ParametricComplexity.Subsection00_FeasibleOrderLegacy.R03_01_01_MinimalOrderTheorem.Definitions

/-!
Formalization of the Main Theorem of 04.01.01: `DEC(r) → DEC(r+1)` by adding a zero row.
-/

namespace Q1.Section03_ParametricComplexity.Subsection00_FeasibleOrderLegacy.MinimalOrderTheorem

open Matrix
open Module
open Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.Sandwich
open Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.AttainablePairs
open Q1.Section00_EquivalentReformulation.Subsection03_Projections.RowSpaceForm
open Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion

variable {K : Type*} [Field K]

/-- [Theorem] **Theorem 3**：`DEC(q) ⟹ DEC(q+1)`，补一个零行。 -/
theorem DEC_succ {p r0 n : ℕ} (C : Matrix (Fin p) (Fin n) K)
    (A : Matrix (Fin n) (Fin n) K) (L0 : Matrix (Fin r0) (Fin n) K) (r : ℕ) :
    DEC C A L0 r → DEC C A L0 (r + 1) := by
  classical
  rintro ⟨R, hcond⟩
  let R' : Matrix (Fin (r + 1)) (Fin n) K :=
    Matrix.of (fun (i : Fin (r + 1)) (j : Fin n) =>
      if h : (i : ℕ) < r then R ⟨i, h⟩ j else 0)
  have hgen : ∀ (i : Fin (r + 1)) (h : (i : ℕ) < r), R' i = R ⟨i, h⟩ := by
    intro i h
    ext k
    simp only [R', Matrix.of_apply]
    rw [dite_eq_left h]
  have hgen0 : ∀ (i : Fin (r + 1)), ¬ ((i : ℕ) < r) → R' i = 0 := by
    intro i h
    ext k
    simp only [R', Matrix.of_apply]
    rw [dite_eq_right h]
    simp
  have hR' : rowSpace R' = rowSpace R := by
    apply le_antisymm
    · rw [rowSpace, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      show R' i ∈ rowSpace R
      by_cases h : (i : ℕ) < r
      · rw [hgen i h]
        exact Submodule.subset_span ⟨⟨i, h⟩, rfl⟩
      · rw [hgen0 i h]
        exact Submodule.zero_mem _
    · rw [rowSpace, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      show R j ∈ rowSpace R'
      have hlt : (j : ℕ) < r + 1 := Nat.lt_succ_of_lt j.isLt
      have key : R' ⟨j, hlt⟩ = R j := by
        have h1 := hgen ⟨j, hlt⟩ j.isLt
        simpa using h1
      rw [← key]
      exact Submodule.subset_span ⟨⟨j, hlt⟩, rfl⟩
  let L : Matrix (Fin r0 ⊕ Fin r) (Fin n) K := Matrix.fromRows L0 R
  let L' : Matrix (Fin r0 ⊕ Fin (r + 1)) (Fin n) K := Matrix.fromRows L0 R'
  let D : Matrix (Fin p ⊕ Fin p) (Fin n) K := Matrix.fromRows (C * A) C
  have hLR : rowSpace L' = rowSpace L := by
    dsimp only [L, L']
    rw [rowSpace_fromRows, rowSpace_fromRows, hR']
  have hLAmul : rowSpace (L' * A) = rowSpace (L * A) := rowSpace_mul_congr hLR A
  have hpen : ∀ z : K, rowSpace (z • L' - L' * A)
      = rowSpace (z • L - L * A) := fun z => rowSpace_pencil_congr hLR A z
  refine ⟨R', ?_⟩
  exact (rawConditions_congr L L' A D hLR.symm hLAmul.symm (fun z => (hpen z).symm)).mp hcond

/-- 通过逐次补零，将见证延伸到任意更大的自由行数。 -/
theorem DEC_of_le {p r₀ n : ℕ} (C : Matrix (Fin p) (Fin n) K)
    (A : Matrix (Fin n) (Fin n) K) (L₀ : Matrix (Fin r₀) (Fin n) K)
    {r t : ℕ} (hrt : r ≤ t) (h : DEC C A L₀ r) : DEC C A L₀ t := by
  induction t, hrt using Nat.le_induction with
  | base => exact h
  | succ k _ ih => exact DEC_succ C A L₀ k ih

theorem exists_DEC_le_iff {p r₀ n : ℕ} (C : Matrix (Fin p) (Fin n) K)
    (A : Matrix (Fin n) (Fin n) K) (L₀ : Matrix (Fin r₀) (Fin n) K) (t : ℕ) :
    (∃ r ≤ t, DEC C A L₀ r) ↔ DEC C A L₀ t := by
  constructor
  · rintro ⟨r, hr, h⟩
    exact DEC_of_le C A L₀ hr h
  · exact fun h => ⟨t, le_rfl, h⟩


/-- 若存在可行的自由行数，则存在最小的可行自由行数。 -/
theorem exists_minimal_DEC {p r0 n : ℕ} (C : Matrix (Fin p) (Fin n) K)
    (A : Matrix (Fin n) (Fin n) K) (L0 : Matrix (Fin r0) (Fin n) K)
    (h : ∃ r, DEC C A L0 r) :
    ∃ r, DEC C A L0 r ∧ ∀ s, s < r → ¬ DEC C A L0 s := by
  classical
  obtain ⟨r, hr⟩ := h
  refine ⟨Nat.find ⟨r, hr⟩, Nat.find_spec ⟨r, hr⟩, ?_⟩
  intro s hs
  exact Nat.find_min ⟨r, hr⟩ hs


/-- `MINDEC(Q)`：在总行数 `q ≤ min Q n` 内存在可行解（自由行数 `q - r₀`）。 -/
def MINDEC {p r0 n : ℕ} (C : Matrix (Fin p) (Fin n) K)
    (A : Matrix (Fin n) (Fin n) K) (L0 : Matrix (Fin r0) (Fin n) K)
    (Q : ℕ) : Prop :=
  ∃ r, r ≤ min Q n - r0 ∧ DEC C A L0 r

/-- **Claim 5（MINDEC 的退化）**：有限析取等于最大项。 -/
theorem MINDEC_iff {p r0 n : ℕ} (C : Matrix (Fin p) (Fin n) K)
    (A : Matrix (Fin n) (Fin n) K) (L0 : Matrix (Fin r0) (Fin n) K) (Q : ℕ) :
    MINDEC C A L0 Q ↔ DEC C A L0 (min Q n - r0) :=
  exists_DEC_le_iff C A L0 _


/-- 存在可行自由行数时的最小自由行数。 -/
noncomputable def minFreeRows {p r0 n : ℕ} (C : Matrix (Fin p) (Fin n) K)
    (A : Matrix (Fin n) (Fin n) K) (L0 : Matrix (Fin r0) (Fin n) K)
    (h : ∃ r, DEC C A L0 r) : ℕ := by
  classical
  exact Nat.find h

/-- `minFreeRows` 确实可行。 -/
theorem DEC_minFreeRows {p r0 n : ℕ} (C : Matrix (Fin p) (Fin n) K)
    (A : Matrix (Fin n) (Fin n) K) (L0 : Matrix (Fin r0) (Fin n) K)
    (h : ∃ r, DEC C A L0 r) :
    DEC C A L0 (minFreeRows C A L0 h) := by
  classical
  exact Nat.find_spec h

/-- `minFreeRows` 不超过任何可行自由行数。 -/
theorem minFreeRows_le {p r0 n : ℕ} (C : Matrix (Fin p) (Fin n) K)
    (A : Matrix (Fin n) (Fin n) K) (L0 : Matrix (Fin r0) (Fin n) K)
    (h : ∃ r, DEC C A L0 r) {r : ℕ} (hr : DEC C A L0 r) :
    minFreeRows C A L0 h ≤ r := by
  classical
  exact Nat.find_min' h hr


/-- 最小总行数 `q_min = r₀ + t_min`（在存在可行解时）。 -/
noncomputable def qMin {p r0 n : ℕ} (C : Matrix (Fin p) (Fin n) K)
    (A : Matrix (Fin n) (Fin n) K) (L0 : Matrix (Fin r0) (Fin n) K)
    (h : ∃ r, DEC C A L0 r) : ℕ :=
  r0 + minFreeRows C A L0 h

/-- `qMin` 对应的自由行数可行。 -/
theorem DEC_qMin {p r0 n : ℕ} (C : Matrix (Fin p) (Fin n) K)
    (A : Matrix (Fin n) (Fin n) K) (L0 : Matrix (Fin r0) (Fin n) K)
    (h : ∃ r, DEC C A L0 r) :
    DEC C A L0 (qMin C A L0 h - r0) := by
  simpa [qMin] using DEC_minFreeRows C A L0 h

/-- `qMin` 不超过任何可行总行数。 -/
theorem qMin_le {p r0 n : ℕ} (C : Matrix (Fin p) (Fin n) K)
    (A : Matrix (Fin n) (Fin n) K) (L0 : Matrix (Fin r0) (Fin n) K)
    (h : ∃ r, DEC C A L0 r) {q : ℕ} (hr0 : r0 ≤ q) (hq : DEC C A L0 (q - r0)) :
    qMin C A L0 h ≤ q := by
  have hle := minFreeRows_le C A L0 h hq
  simp only [qMin]
  omega


/-- `MINDEC` 对 `Q` 单调。 -/
theorem MINDEC_mono {p r0 n : ℕ} (C : Matrix (Fin p) (Fin n) K)
    (A : Matrix (Fin n) (Fin n) K) (L0 : Matrix (Fin r0) (Fin n) K)
    {Q Q' : ℕ} (hQQ' : Q ≤ Q') :
    MINDEC C A L0 Q → MINDEC C A L0 Q' := by
  rintro ⟨r, hr, hDEC⟩
  refine ⟨r, ?_, hDEC⟩
  have hmin : min Q n ≤ min Q' n :=
    le_min (le_trans (min_le_left _ _) hQQ') (min_le_right _ _)
  omega


/-- 在原始范围 `r₀ ≤ Q ≤ n` 内，`MINDEC Q` 等价于 `qMin ≤ Q`。 -/
theorem MINDEC_iff_qMin_le {p r0 n : ℕ} (C : Matrix (Fin p) (Fin n) K)
    (A : Matrix (Fin n) (Fin n) K) (L0 : Matrix (Fin r0) (Fin n) K)
    (h : ∃ r, DEC C A L0 r) {Q : ℕ} (hr0 : r0 ≤ Q) (hQn : Q ≤ n) :
    MINDEC C A L0 Q ↔ qMin C A L0 h ≤ Q := by
  have hmin : min Q n = Q := min_eq_left hQn
  constructor
  · rintro ⟨r, hr, hDEC⟩
    rw [hmin] at hr
    have hle := minFreeRows_le C A L0 h hDEC
    simp only [qMin]
    omega
  · intro hle
    have hle' : minFreeRows C A L0 h ≤ Q - r0 := by
      simp only [qMin] at hle
      omega
    have hDEC : DEC C A L0 (Q - r0) :=
      DEC_of_le C A L0 hle' (DEC_minFreeRows C A L0 h)
    unfold MINDEC
    rw [hmin]
    exact ⟨Q - r0, le_rfl, hDEC⟩


/-- 在 `qMin ≤ n` 时，`MINDEC` 在 `qMin` 处成立。 -/
theorem MINDEC_qMin {p r0 n : ℕ} (C : Matrix (Fin p) (Fin n) K)
    (A : Matrix (Fin n) (Fin n) K) (L0 : Matrix (Fin r0) (Fin n) K)
    (h : ∃ r, DEC C A L0 r) (hq : qMin C A L0 h ≤ n) :
    MINDEC C A L0 (qMin C A L0 h) := by
  rw [MINDEC_iff_qMin_le C A L0 h (by simp only [qMin]; omega) hq]


/-- 由 `DEC` 见证得到一个落在夹逼区间内、维数不超过 `dim W₀ + r` 的压缩行空间。 -/
theorem DEC_exists_sandwich_W {p r0 n m : ℕ}
    (C : Matrix (Fin p) (Fin n) K) (A : Matrix (Fin n) (Fin n) K)
    (L0 : Matrix (Fin r0) (Fin n) K) (M : Matrix (Fin n) (Fin m) K)
    (r : ℕ) (h : DEC C A L0 r) :
    ∃ W : Submodule K (Fin m → K),
      rowSpace (L0 * M) ≤ W ∧ W ≤ rowSpace M ∧
        finrank K W ≤ finrank K (rowSpace (L0 * M)) + r := by
  obtain ⟨R, _⟩ := h
  have hs := sandwich L0 R M
  refine ⟨rowSpace (Matrix.fromRows L0 R * M), hs.1, hs.2.1, ?_⟩
  simpa using hs.2.2.1


/-- `DEC` 见证给出的压缩行对空间满足投影可行性条件。 -/
theorem DEC_pairRowSpace_conditions {p r0 n k : ℕ}
    (C : Matrix (Fin p) (Fin n) K) (A : Matrix (Fin n) (Fin n) K)
    (L0 : Matrix (Fin r0) (Fin n) K) (N : Matrix (Fin n) (Fin k) K)
    (hN : N.mulVecLin.range =
      (Matrix.fromRows (C * A) C).mulVecLin.ker) (r : ℕ)
    (h : DEC C A L0 r) :
    ∃ R : Matrix (Fin r) (Fin n) K,
      let L := Matrix.fromRows L0 R
      pi2 (pairRowSpace (L * N) (L * A * N)) ≤
        pi1 (pairRowSpace (L * N) (L * A * N)) ∧
      (∀ lam : K,
        finrank K ↥(piLam lam (pairRowSpace (L * N) (L * A * N)))
          = finrank K ↥(pi1 (pairRowSpace (L * N) (L * A * N)))) := by
  obtain ⟨R, hcond⟩ := h
  refine ⟨R, ?_⟩
  have hW := raw_conditions_via_W C (C * A) (Matrix.fromRows L0 R)
    ((Matrix.fromRows L0 R) * A) N hN
  exact ⟨hW.1.mp hcond.1, hW.2.mp hcond.2⟩


/-- 可行压缩行空间的维数上界：`dim W ≤ 2 dim π₁(W)`。 -/
theorem feasible_dimW_le_two {F : Type*} [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ F] {W : Submodule ℝ (F × F)}
    (hle : pi2 (K := ℝ) W ≤ pi1 (K := ℝ) W)
    (hω : 0 < Module.finrank ℝ ↥(pi1 (K := ℝ) W))
    (hspec : ∀ z : ℂ,
      Module.finrank ℂ ↥(piLam (K := ℂ) z
        (Q1.Section00_EquivalentReformulation.Subsection03_Projections.StructureBound.pairComplex W))
        = Module.finrank ℂ ↥(pi1 (K := ℂ)
          (Q1.Section00_EquivalentReformulation.Subsection03_Projections.StructureBound.pairComplex W))) :
    Module.finrank ℝ ↥W ≤ 2 * Module.finrank ℝ ↥(pi1 (K := ℝ) W) :=
  (Q1.Section00_EquivalentReformulation.Subsection03_Projections.StructureBound.real_structure_bound
    (F := F) hle hω hspec).2


/-- `DEC` 见证的 `W` 同时满足 `dim W ≤ dim T`。 -/
theorem DEC_exists_sandwich_W_finrank_le_T {p r0 n m : ℕ}
    (C : Matrix (Fin p) (Fin n) K) (A : Matrix (Fin n) (Fin n) K)
    (L0 : Matrix (Fin r0) (Fin n) K) (M : Matrix (Fin n) (Fin m) K)
    (r : ℕ) (h : DEC C A L0 r) :
    ∃ W : Submodule K (Fin m → K),
      rowSpace (L0 * M) ≤ W ∧ W ≤ rowSpace M ∧
        finrank K W ≤ finrank K (rowSpace (L0 * M)) + r ∧
        finrank K W ≤ finrank K (rowSpace M) := by
  obtain ⟨W, h0, hT, hdim⟩ := DEC_exists_sandwich_W C A L0 M r h
  exact ⟨W, h0, hT, hdim, Submodule.finrank_mono hT⟩


/-- 相对维数 `t(W) = dim W - dim W₀`（在 `W₀ ≤ W` 时即 `dim(W/W₀)`）。 -/
noncomputable def relativeDim {V : Type*} [AddCommGroup V] [Module K V]
    (W W0 : Submodule K V) : ℕ :=
  finrank K W - finrank K W0

/-- 若 `W₀ ≤ W ≤ T`，则相对维数 `t(W) ≤ t(T)`。 -/
theorem relativeDim_le_of_le {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {W W0 T : Submodule K V}
    (h0 : W0 ≤ W) (hWT : W ≤ T) :
    relativeDim (K := K) W W0 ≤ relativeDim (K := K) T W0 := by
  have hdim : finrank K W ≤ finrank K T := Submodule.finrank_mono hWT
  simp only [relativeDim]
  omega


/-- `DEC` 见证的 `W` 的相对维数不超过 `T` 的相对维数（Claim 4 的维数比较）。 -/
theorem DEC_exists_sandwich_W_relativeDim_le {p r0 n m : ℕ}
    (C : Matrix (Fin p) (Fin n) K) (A : Matrix (Fin n) (Fin n) K)
    (L0 : Matrix (Fin r0) (Fin n) K) (M : Matrix (Fin n) (Fin m) K)
    (r : ℕ) (h : DEC C A L0 r) :
    ∃ W : Submodule K (Fin m → K),
      rowSpace (L0 * M) ≤ W ∧ W ≤ rowSpace M ∧
        relativeDim (K := K) W (rowSpace (L0 * M)) ≤
          relativeDim (K := K) (rowSpace M) (rowSpace (L0 * M)) := by
  obtain ⟨W, h0, hT, _⟩ := DEC_exists_sandwich_W_finrank_le_T C A L0 M r h
  exact ⟨W, h0, hT, relativeDim_le_of_le h0 hT⟩


/-- `W₀ ≤ W` 时，相对维数为零当且仅当 `W = W₀`。 -/
theorem relativeDim_eq_zero_iff {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {W W0 : Submodule K V} (h0 : W0 ≤ W) :
    relativeDim (K := K) W W0 = 0 ↔ W = W0 := by
  constructor
  · intro hz
    have hdim : finrank K W0 ≤ finrank K W := Submodule.finrank_mono h0
    have heq : finrank K W0 = finrank K W := by
      simp only [relativeDim] at hz
      omega
    exact (Submodule.eq_of_le_of_finrank_eq h0 heq).symm
  · rintro rfl
    simp [relativeDim]






/-- `DEC` 见证在矩阵行空间形式下的投影可行性。 -/
theorem DEC_rowSpace_conditions {p r0 n k : ℕ}
    (C : Matrix (Fin p) (Fin n) K) (A : Matrix (Fin n) (Fin n) K)
    (L0 : Matrix (Fin r0) (Fin n) K) (N : Matrix (Fin n) (Fin k) K)
    (hN : N.mulVecLin.range =
      (Matrix.fromRows (C * A) C).mulVecLin.ker) (r : ℕ)
    (h : DEC C A L0 r) :
    ∃ R : Matrix (Fin r) (Fin n) K,
      let L := Matrix.fromRows L0 R
      let W := (rowSpace (L * rowPairMatrix N A)).map splitEquiv.toLinearMap
      pi2 W ≤ pi1 W ∧
      (∀ lam : K,
        finrank K ↥(piLam lam W) = finrank K ↥(pi1 W)) := by
  obtain ⟨R, hR⟩ := DEC_pairRowSpace_conditions C A L0 N hN r h
  refine ⟨R, ?_⟩
  dsimp only
  rw [rowSpace_mul_rowPairMatrix_map]
  convert hR using 2 <;> rw [Matrix.mul_assoc]


/-- 夹逼区间内的任意 `W` 都可用 `t(T)=dim(T/W₀)` 行实现。 -/
theorem exists_rows_realizing_W {r0 n : ℕ} {m : Type*} [Fintype m]
    (L0 : Matrix (Fin r0) (Fin n) K)
    (M : Matrix (Fin n) m K) (W : Submodule K (m → K))
    (h0 : rowSpace (L0 * M) ≤ W) (hT : W ≤ rowSpace M) :
    ∃ R : Matrix (Fin (relativeDim (K := K) (rowSpace M) (rowSpace (L0 * M)))) (Fin n) K,
      rowSpace (Matrix.fromRows L0 R * M) = W := by
  have hdim : finrank K W ≤ finrank K (rowSpace (L0 * M)) +
      relativeDim (K := K) (rowSpace M) (rowSpace (L0 * M)) := by
    have hle : finrank K W ≤ finrank K (rowSpace M) := Submodule.finrank_mono hT
    simp only [relativeDim]
    omega
  exact sandwich_converse L0 M W h0 hT hdim










/-- Claim 4 的饱和性（无界行槽）：`DEC` 在 `m = t(T)` 行处成立。 -/
theorem DEC_saturation_slot {p r0 n k : ℕ}
    (C : Matrix (Fin p) (Fin n) K) (A : Matrix (Fin n) (Fin n) K)
    (L0 : Matrix (Fin r0) (Fin n) K) (N : Matrix (Fin n) (Fin k) K)
    (hN : N.mulVecLin.range =
      (Matrix.fromRows (C * A) C).mulVecLin.ker) (r : ℕ)
    (h : DEC C A L0 r) :
    DEC C A L0 (relativeDim (K := K)
      (rowSpace (rowPairMatrix N A))
      (rowSpace (L0 * rowPairMatrix N A))) := by
  classical
  obtain ⟨R, hcond⟩ := h
  let L := Matrix.fromRows L0 R
  let M := rowPairMatrix N A
  let Wm := rowSpace (L * M)
  have hs := sandwich L0 R M
  obtain ⟨Rm, hRm⟩ := exists_rows_realizing_W (M := M) (W := Wm) L0 hs.1 hs.2.1
  have hRm' : rowSpace (Matrix.fromRows L0 Rm * rowPairMatrix N A) = Wm := by
    simpa [M] using hRm
  have hpair : pi2 (pairRowSpace (L * N) (L * A * N)) ≤
        pi1 (pairRowSpace (L * N) (L * A * N)) ∧
      (∀ lam : K, finrank K ↥(piLam lam (pairRowSpace (L * N) (L * A * N)))
        = finrank K ↥(pi1 (pairRowSpace (L * N) (L * A * N)))) :=
    ⟨(raw_conditions_via_W C (C * A) L (L * A) N hN).1.mp hcond.1,
     (raw_conditions_via_W C (C * A) L (L * A) N hN).2.mp hcond.2⟩
  have hpairW : pi2 (Wm.map (splitEquiv (K := K) (k := k)).toLinearMap) ≤
        pi1 (Wm.map (splitEquiv (K := K) (k := k)).toLinearMap) ∧
      (∀ lam : K, finrank K ↥(piLam lam (Wm.map (splitEquiv (K := K) (k := k)).toLinearMap))
        = finrank K ↥(pi1 (Wm.map (splitEquiv (K := K) (k := k)).toLinearMap))) := by
    dsimp only [Wm, M]
    constructor
    · rw [rowSpace_mul_rowPairMatrix_map']
      exact hpair.1
    · intro lam
      rw [rowSpace_mul_rowPairMatrix_map']
      exact hpair.2 lam
  refine ⟨Rm, ?_⟩
  refine ⟨(raw_conditions_via_W C (C * A) (Matrix.fromRows L0 Rm)
    ((Matrix.fromRows L0 Rm) * A) N hN).1.mpr ?_,
    (raw_conditions_via_W C (C * A) (Matrix.fromRows L0 Rm)
      ((Matrix.fromRows L0 Rm) * A) N hN).2.mpr ?_⟩
  · rw [← rowSpace_mul_rowPairMatrix_map' (L := Matrix.fromRows L0 Rm) N A]
    rw [hRm']
    exact hpairW.1
  · rw [← rowSpace_mul_rowPairMatrix_map' (L := Matrix.fromRows L0 Rm) N A]
    rw [hRm']
    exact hpairW.2


/-- 饱和性的向上形式：任意 `t ≥ m` 都可行。 -/
theorem DEC_saturation_slot_of_le {p r0 n k : ℕ}
    (C : Matrix (Fin p) (Fin n) K) (A : Matrix (Fin n) (Fin n) K)
    (L0 : Matrix (Fin r0) (Fin n) K) (N : Matrix (Fin n) (Fin k) K)
    (hN : N.mulVecLin.range =
      (Matrix.fromRows (C * A) C).mulVecLin.ker) (r : ℕ)
    (h : DEC C A L0 r) {t : ℕ}
    (ht : relativeDim (K := K) (rowSpace (rowPairMatrix N A))
      (rowSpace (L0 * rowPairMatrix N A)) ≤ t) :
    DEC C A L0 t :=
  DEC_of_le C A L0 ht (DEC_saturation_slot C A L0 N hN r h)


/-- Theorem 3 的公式部分：`q_min = r₀ + t_min`。 -/
theorem qMin_eq {p r0 n : ℕ} (C : Matrix (Fin p) (Fin n) K)
    (A : Matrix (Fin n) (Fin n) K) (L0 : Matrix (Fin r0) (Fin n) K)
    (h : ∃ r, DEC C A L0 r) :
    qMin C A L0 h = r0 + minFreeRows C A L0 h := rfl


/-- Theorem 3 的可达性：`qMin` 处存在具体见证 `R`。 -/
theorem qMin_attained {p r0 n : ℕ} (C : Matrix (Fin p) (Fin n) K)
    (A : Matrix (Fin n) (Fin n) K) (L0 : Matrix (Fin r0) (Fin n) K)
    (h : ∃ r, DEC C A L0 r) :
    ∃ R : Matrix (Fin (qMin C A L0 h - r0)) (Fin n) K,
      let L := Matrix.fromRows L0 R
      rawAlgebraic C (C * A) L (L * A) ∧ rawSpectral C (C * A) L (L * A) :=
  DEC_qMin C A L0 h


/-- 相对维数不超过 `W` 的维数：`t(W) ≤ dim W`。 -/
theorem relativeDim_le_finrank {V : Type*} [AddCommGroup V] [Module K V]
    (W W0 : Submodule K V) :
    relativeDim (K := K) W W0 ≤ finrank K W := by
  simp only [relativeDim]
  omega


/-- 可行性 + `λ=0` 的维数条件给出 `π₁(W)=π₂(W)`。 -/
theorem pi1_eq_pi2_of_feasible {F : Type*} [AddCommGroup F] [Module K F]
    [FiniteDimensional K F] {W : Submodule K (F × F)}
    (hle : pi2 W ≤ pi1 W)
    (h0 : finrank K ↥(piLam (0 : K) W) = finrank K ↥(pi1 W)) :
    pi1 W = pi2 W := by
  have hdim : finrank K ↥(pi2 W) = finrank K ↥(pi1 W) := by
    rw [← piLam_zero W]
    exact h0
  exact (Submodule.eq_of_le_of_finrank_eq hle hdim).symm


/-- 行对空间的第二投影落在 `row(A*N)` 中。 -/
theorem pi2_pairRowSpace_le_rowSpace_mul {r : Type*} [Fintype r]
    (L : Matrix r (Fin n) K) (N : Matrix (Fin n) (Fin k) K)
    (A : Matrix (Fin n) (Fin n) K) :
    pi2 (pairRowSpace (L * N) (L * (A * N))) ≤ rowSpace (A * N) := by
  rw [pi2_pairRowSpace]
  exact rowSpace_mul_le L (A * N)


/-- 可行时 `dim π₁(W) ≤ dim row(A*N)`（即 `≤ ℓ`）。 -/
theorem finrank_pi1_le_rowSpace_mul {F : Type*} [AddCommGroup F] [Module K F]
    [FiniteDimensional K F] {r : Type*} [Fintype r]
    (L : Matrix r (Fin n) K) (N : Matrix (Fin n) (Fin k) K)
    (A : Matrix (Fin n) (Fin n) K)
    (hle : pi2 (pairRowSpace (L * N) (L * (A * N))) ≤
      pi1 (pairRowSpace (L * N) (L * (A * N))))
    (h0 : finrank K ↥(piLam (0 : K) (pairRowSpace (L * N) (L * (A * N))))
      = finrank K ↥(pi1 (pairRowSpace (L * N) (L * (A * N))))) :
    finrank K ↥(pi1 (pairRowSpace (L * N) (L * (A * N))))
      ≤ finrank K ↥(rowSpace (A * N)) := by
  have heq := pi1_eq_pi2_of_feasible hle h0
  rw [heq]
  exact Submodule.finrank_mono (pi2_pairRowSpace_le_rowSpace_mul L N A)


/-- 实数据下，可行的 `pairRowSpace` 维数不超过 `2ℓ`。 -/
theorem pairRowSpace_finrank_le_two_ell {r : Type*} [Fintype r]
    (L : Matrix r (Fin n) ℝ) (N : Matrix (Fin n) (Fin k) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    let W := pairRowSpace (L * N) (L * (A * N))
    pi2 W ≤ pi1 W →
    0 < finrank ℝ ↥(pi1 W) →
    (finrank ℝ ↥(piLam (K := ℝ) (0 : ℝ) W) = finrank ℝ ↥(pi1 W)) →
    (∀ z : ℂ, finrank ℂ ↥(piLam (K := ℂ) z
      (Q1.Section00_EquivalentReformulation.Subsection03_Projections.StructureBound.pairComplex W))
      = finrank ℂ ↥(pi1 (K := ℂ)
        (Q1.Section00_EquivalentReformulation.Subsection03_Projections.StructureBound.pairComplex W))) →
    finrank ℝ ↥W ≤ 2 * finrank ℝ ↥(rowSpace (A * N)) := by
  intro W hle hω h0 hspec
  have hdimW : finrank ℝ ↥W ≤ 2 * finrank ℝ ↥(pi1 (K := ℝ) W) :=
    feasible_dimW_le_two (F := Fin k → ℝ) hle hω hspec
  have hpi : finrank ℝ ↥(pi1 (K := ℝ) W) ≤ finrank ℝ ↥(rowSpace (A * N)) :=
    finrank_pi1_le_rowSpace_mul (K := ℝ) (F := Fin k → ℝ) L N A hle h0
  omega


/-- `W` 可用恰好 `t(W)=dim W-dim W₀` 行实现。 -/
theorem exists_rows_realizing_W_self {r0 n : ℕ} {m : Type*} [Fintype m]
    (L0 : Matrix (Fin r0) (Fin n) K) (M : Matrix (Fin n) m K)
    (W : Submodule K (m → K))
    (h0 : rowSpace (L0 * M) ≤ W) (hT : W ≤ rowSpace M) :
    ∃ R : Matrix (Fin (relativeDim (K := K) W (rowSpace (L0 * M)))) (Fin n) K,
      rowSpace (Matrix.fromRows L0 R * M) = W := by
  have hdim : finrank K W ≤ finrank K (rowSpace (L0 * M)) +
      relativeDim (K := K) W (rowSpace (L0 * M)) := by
    simp only [relativeDim]
    omega
  exact sandwich_converse L0 M W h0 hT hdim



/-- 给定 `DEC` 见证 `R`，`DEC` 在 `t(W)=dim W-dim W₀` 行处成立。 -/
theorem DEC_at_relativeDim {p r0 n k : ℕ}
    (C : Matrix (Fin p) (Fin n) K) (A : Matrix (Fin n) (Fin n) K)
    (L0 : Matrix (Fin r0) (Fin n) K) (N : Matrix (Fin n) (Fin k) K)
    (hN : N.mulVecLin.range =
      (Matrix.fromRows (C * A) C).mulVecLin.ker) (r : ℕ)
    (R : Matrix (Fin r) (Fin n) K)
    (hcond : let L := Matrix.fromRows L0 R
      rawAlgebraic C (C * A) L (L * A) ∧ rawSpectral C (C * A) L (L * A)) :
    DEC C A L0 (relativeDim (K := K)
      (rowSpace (Matrix.fromRows L0 R * rowPairMatrix N A))
      (rowSpace (L0 * rowPairMatrix N A))) := by
  classical
  let L := Matrix.fromRows L0 R
  let M := rowPairMatrix N A
  let Wm := rowSpace (L * M)
  have hs := sandwich L0 R M
  obtain ⟨Rm, hRm⟩ := exists_rows_realizing_W_self (M := M) (W := Wm) L0 hs.1 hs.2.1
  have hRm' : rowSpace (Matrix.fromRows L0 Rm * rowPairMatrix N A) = Wm := by
    simpa [M] using hRm
  have hpair : pi2 (pairRowSpace (L * N) (L * A * N)) ≤
        pi1 (pairRowSpace (L * N) (L * A * N)) ∧
      (∀ lam : K, finrank K ↥(piLam lam (pairRowSpace (L * N) (L * A * N)))
        = finrank K ↥(pi1 (pairRowSpace (L * N) (L * A * N)))) :=
    ⟨(raw_conditions_via_W C (C * A) L (L * A) N hN).1.mp hcond.1,
     (raw_conditions_via_W C (C * A) L (L * A) N hN).2.mp hcond.2⟩
  have hpairW : pi2 (Wm.map (splitEquiv (K := K) (k := k)).toLinearMap) ≤
        pi1 (Wm.map (splitEquiv (K := K) (k := k)).toLinearMap) ∧
      (∀ lam : K, finrank K ↥(piLam lam (Wm.map (splitEquiv (K := K) (k := k)).toLinearMap))
        = finrank K ↥(pi1 (Wm.map (splitEquiv (K := K) (k := k)).toLinearMap))) := by
    dsimp only [Wm, M]
    constructor
    · rw [rowSpace_mul_rowPairMatrix_map']
      exact hpair.1
    · intro lam
      rw [rowSpace_mul_rowPairMatrix_map']
      exact hpair.2 lam
  refine ⟨Rm, ?_⟩
  refine ⟨(raw_conditions_via_W C (C * A) (Matrix.fromRows L0 Rm)
    ((Matrix.fromRows L0 Rm) * A) N hN).1.mpr ?_,
    (raw_conditions_via_W C (C * A) (Matrix.fromRows L0 Rm)
      ((Matrix.fromRows L0 Rm) * A) N hN).2.mpr ?_⟩
  · rw [← rowSpace_mul_rowPairMatrix_map' (L := Matrix.fromRows L0 Rm) N A]
    rw [hRm']
    exact hpairW.1
  · rw [← rowSpace_mul_rowPairMatrix_map' (L := Matrix.fromRows L0 Rm) N A]
    rw [hRm']
    exact hpairW.2


/-- 若 `R` 是 `DEC` 见证，则 `t_min ≤ t(W_R)`。 -/
theorem minFreeRows_le_relativeDim {p r0 n k : ℕ}
    (C : Matrix (Fin p) (Fin n) K) (A : Matrix (Fin n) (Fin n) K)
    (L0 : Matrix (Fin r0) (Fin n) K) (N : Matrix (Fin n) (Fin k) K)
    (hN : N.mulVecLin.range =
      (Matrix.fromRows (C * A) C).mulVecLin.ker) (r : ℕ)
    (h : ∃ t, DEC C A L0 t) (R : Matrix (Fin r) (Fin n) K)
    (hcond : let L := Matrix.fromRows L0 R
      rawAlgebraic C (C * A) L (L * A) ∧ rawSpectral C (C * A) L (L * A)) :
    minFreeRows C A L0 h ≤ relativeDim (K := K)
      (rowSpace (Matrix.fromRows L0 R * rowPairMatrix N A))
      (rowSpace (L0 * rowPairMatrix N A)) :=
  minFreeRows_le C A L0 h (DEC_at_relativeDim C A L0 N hN r R hcond)


/-- `rowSpace (L*rowPairMatrix N A)` 与对应 `pairRowSpace` 维数相同。 -/
theorem finrank_rowSpace_mul_rowPairMatrix {ι : Type*} [Fintype ι]
    (L : Matrix ι (Fin n) K) (N : Matrix (Fin n) (Fin k) K)
    (A : Matrix (Fin n) (Fin n) K) :
    finrank K ↥(rowSpace (L * rowPairMatrix N A))
      = finrank K ↥(pairRowSpace (L * N) (L * (A * N))) := by
  rw [← rowSpace_mul_rowPairMatrix_map (L := L) N A]
  exact (LinearEquiv.finrank_map_eq (splitEquiv (K := K) (k := k)) _).symm


/-- 条件形式的 `t_min ≤ 2ℓ`：给定 `DEC` 见证与结构界所需前提。 -/
theorem minFreeRows_le_two_ell_of_structure {p r0 n k r : ℕ}
    (C : Matrix (Fin p) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (L0 : Matrix (Fin r0) (Fin n) ℝ) (N : Matrix (Fin n) (Fin k) ℝ)
    (hN : N.mulVecLin.range =
      (Matrix.fromRows (C * A) C).mulVecLin.ker)
    (h : ∃ t, DEC C A L0 t) (R : Matrix (Fin r) (Fin n) ℝ)
    (hcond : let L := Matrix.fromRows L0 R
      rawAlgebraic C (C * A) L (L * A) ∧ rawSpectral C (C * A) L (L * A))
    (hle : pi2 (K := ℝ)
        (pairRowSpace (Matrix.fromRows L0 R * N) (Matrix.fromRows L0 R * (A * N))) ≤
      pi1 (K := ℝ)
        (pairRowSpace (Matrix.fromRows L0 R * N) (Matrix.fromRows L0 R * (A * N))))
    (hω : 0 < finrank ℝ ↥(pi1 (K := ℝ)
        (pairRowSpace (Matrix.fromRows L0 R * N) (Matrix.fromRows L0 R * (A * N)))))
    (h0 : finrank ℝ ↥(piLam (K := ℝ) (0 : ℝ)
        (pairRowSpace (Matrix.fromRows L0 R * N) (Matrix.fromRows L0 R * (A * N))))
      = finrank ℝ ↥(pi1 (K := ℝ)
        (pairRowSpace (Matrix.fromRows L0 R * N) (Matrix.fromRows L0 R * (A * N)))))
    (hspec : ∀ z : ℂ, finrank ℂ ↥(piLam (K := ℂ) z
        (Q1.Section00_EquivalentReformulation.Subsection03_Projections.StructureBound.pairComplex
          (pairRowSpace (Matrix.fromRows L0 R * N) (Matrix.fromRows L0 R * (A * N)))))
        = finrank ℂ ↥(pi1 (K := ℂ)
          (Q1.Section00_EquivalentReformulation.Subsection03_Projections.StructureBound.pairComplex
            (pairRowSpace (Matrix.fromRows L0 R * N) (Matrix.fromRows L0 R * (A * N)))))) :
    minFreeRows C A L0 h ≤ 2 * finrank ℝ ↥(rowSpace (A * N)) := by
  let L := Matrix.fromRows L0 R
  let Wm := rowSpace (L * rowPairMatrix N A)
  let Wp := pairRowSpace (L * N) (L * (A * N))
  have hmin := minFreeRows_le_relativeDim C A L0 N hN r h R hcond
  have ht : relativeDim (K := ℝ) Wm (rowSpace (L0 * rowPairMatrix N A)) ≤ finrank ℝ ↥Wm :=
    relativeDim_le_finrank Wm (rowSpace (L0 * rowPairMatrix N A))
  have hdim : finrank ℝ ↥Wm = finrank ℝ ↥Wp :=
    finrank_rowSpace_mul_rowPairMatrix L N A
  have h2 : finrank ℝ ↥Wp ≤ 2 * finrank ℝ ↥(rowSpace (A * N)) :=
    pairRowSpace_finrank_le_two_ell L N A hle hω h0 hspec
  calc minFreeRows C A L0 h
      ≤ relativeDim (K := ℝ) Wm (rowSpace (L0 * rowPairMatrix N A)) := hmin
    _ ≤ finrank ℝ ↥Wm := ht
    _ = finrank ℝ ↥Wp := hdim
    _ ≤ 2 * finrank ℝ ↥(rowSpace (A * N)) := h2



/-- The upper bound uses the algebraic condition and evaluation at zero.
It includes the zero-dimensional compressed row space. -/
theorem minFreeRows_le_two_ell {p r₀ n k : ℕ}
    (C : Matrix (Fin p) (Fin n) K) (A : Matrix (Fin n) (Fin n) K)
    (L₀ : Matrix (Fin r₀) (Fin n) K) (N : Matrix (Fin n) (Fin k) K)
    (hN : N.mulVecLin.range = (Matrix.fromRows (C * A) C).mulVecLin.ker)
    (h : ∃ r, DEC C A L₀ r) :
    minFreeRows C A L₀ h ≤ 2 * finrank K ↥(rowSpace (A * N)) := by
  classical
  have hex := h
  obtain ⟨r, R, hcond⟩ := hex
  let L := Matrix.fromRows L₀ R
  let W := pairRowSpace (L * N) (L * (A * N))
  have hproj := raw_conditions_via_W C (C * A) L (L * A) N hN
  have hle : pi2 W ≤ pi1 W := by
    simpa only [W, Matrix.mul_assoc] using (hproj.1.mp hcond.1)
  have h0 : finrank K ↥(piLam (0 : K) W) = finrank K ↥(pi1 W) := by
    let atZero := fun B : Matrix (Fin r₀ ⊕ Fin r) (Fin k) K =>
      finrank K ↥(piLam (0 : K) (pairRowSpace (L * N) B)) =
        finrank K ↥(pi1 (pairRowSpace (L * N) B))
    exact (congrArg atZero (Matrix.mul_assoc L A N)).mp ((hproj.2.mp hcond.2) 0)
  have heq := pi1_eq_pi2_of_feasible hle h0
  have hsum :=
    Q1.Section00_EquivalentReformulation.Subsection03_Projections.StructureBound.finrank_le_pi1_add_pi2 W
  rw [← heq] at hsum
  have hpi : finrank K ↥(pi1 W) ≤ finrank K ↥(rowSpace (A * N)) := by
    rw [heq]
    apply Submodule.finrank_mono
    dsimp only [W]
    rw [pi2_pairRowSpace]
    exact rowSpace_mul_le L (A * N)
  have hmin := minFreeRows_le_relativeDim C A L₀ N hN r h R hcond
  have ht := relativeDim_le_finrank (K := K)
    (rowSpace (L * rowPairMatrix N A)) (rowSpace (L₀ * rowPairMatrix N A))
  calc minFreeRows C A L₀ h
      ≤ relativeDim (rowSpace (L * rowPairMatrix N A)) (rowSpace (L₀ * rowPairMatrix N A)) := hmin
    _ ≤ finrank K ↥(rowSpace (L * rowPairMatrix N A)) := ht
    _ = finrank K ↥W := finrank_rowSpace_mul_rowPairMatrix L N A
    _ ≤ 2 * finrank K ↥(rowSpace (A * N)) := by omega

/-- **Theorem 3 的上界**：`q_min ≤ r₀ + 2ℓ`，其中 `ℓ = rank(A N)`。 -/
theorem qMin_le_two_ell {p r0 n k : ℕ}
    (C : Matrix (Fin p) (Fin n) K) (A : Matrix (Fin n) (Fin n) K)
    (L0 : Matrix (Fin r0) (Fin n) K) (N : Matrix (Fin n) (Fin k) K)
    (hN : N.mulVecLin.range =
      (Matrix.fromRows (C * A) C).mulVecLin.ker)
    (h : ∃ r, DEC C A L0 r) :
    qMin C A L0 h ≤ r0 + 2 * finrank K ↥(rowSpace (A * N)) := by
  rw [qMin_eq]
  exact Nat.add_le_add_left (minFreeRows_le_two_ell C A L0 N hN h) r0


/-- **Theorem 3（合并形式）**：最小阶的上界与可达性。 -/
theorem theorem3 {p r0 n k : ℕ}
    (C : Matrix (Fin p) (Fin n) K) (A : Matrix (Fin n) (Fin n) K)
    (L0 : Matrix (Fin r0) (Fin n) K) (N : Matrix (Fin n) (Fin k) K)
    (hN : N.mulVecLin.range =
      (Matrix.fromRows (C * A) C).mulVecLin.ker)
    (h : ∃ r, DEC C A L0 r) :
    qMin C A L0 h ≤ r0 + 2 * finrank K ↥(rowSpace (A * N)) ∧
      ∃ R : Matrix (Fin (qMin C A L0 h - r0)) (Fin n) K,
        let L := Matrix.fromRows L0 R
        rawAlgebraic C (C * A) L (L * A) ∧ rawSpectral C (C * A) L (L * A) :=
  ⟨qMin_le_two_ell C A L0 N hN h, qMin_attained C A L0 h⟩

end Q1.Section03_ParametricComplexity.Subsection00_FeasibleOrderLegacy.MinimalOrderTheorem
