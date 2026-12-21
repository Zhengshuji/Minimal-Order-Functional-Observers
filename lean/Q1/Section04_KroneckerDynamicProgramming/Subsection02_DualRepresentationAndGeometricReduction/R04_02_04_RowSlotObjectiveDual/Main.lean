import Mathlib
import Q1.Section04_KroneckerDynamicProgramming.Subsection02_DualRepresentationAndGeometricReduction.R04_02_01_LineBundlesAndDuality.Main
import Q1.Section04_KroneckerDynamicProgramming.Subsection02_DualRepresentationAndGeometricReduction.R04_02_02_OriginalFeasibilityDual.Main
import Q1.Tools.LinearAlgebra.Subsection02_Subspaces.Sandwich.Main
import Q1.Section02_EquivalentReformulation.Tools.MinimalOrder.Main

/-!
# The row-slot objective: fixed-space minimum row count

This file formalizes the first two equalities of 04.02.04 Corollary 3.1: for a
feasible intermediate row space `W`, the minimum number of rows is
`r₀ + dim(W/W₀)`.  The remaining expression in terms of a splitting type is
derived conditionally on the dimension formula from 04.02.03.
-/

namespace Q1.Section04_KroneckerDynamicProgramming.Subsection02_DualRepresentationAndGeometricReduction.RowSlotObjectiveDual

open Matrix Module
open Q1.Tools.LinearAlgebra.Subsection02_Subspaces.Sandwich
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion
open Q1.Section02_EquivalentReformulation.Tools.MinimalOrder
open Q1.Section04_KroneckerDynamicProgramming.Subsection02_DualRepresentationAndGeometricReduction.LineBundlesAndDuality
open Q1.Section04_KroneckerDynamicProgramming.Subsection02_DualRepresentationAndGeometricReduction.OriginalFeasibilityDual
open Q1.Tools.LinearAlgebra.Subsection03_Projections.RowSpaceForm

variable {K : Type*} [Field K]

/-- The minimum row count of a fixed feasible row space `W`, written as
`r₀ + dim(W/W₀)` with `W₀ = row(L₀M)`. -/
noncomputable def minRowCount_of_feasibleSpace {r0 n : ℕ} {m : Type*} [Fintype m]
    (L0 : Matrix (Fin r0) (Fin n) K) (M : Matrix (Fin n) m K)
    (W : Submodule K (m → K)) : ℕ :=
  r0 + relativeDim (K := K) W (rowSpace (L0 * M))

/-- A space `W` is realizable with exactly `r` extra rows iff
`dim(W/W₀) ≤ r`. -/
theorem minRowCount_of_feasibleSpace_witness_iff {r0 r n : ℕ}
    {m : Type*} [Fintype m]
    (L0 : Matrix (Fin r0) (Fin n) K) (M : Matrix (Fin n) m K)
    (W : Submodule K (m → K))
    (hW0 : rowSpace (L0 * M) ≤ W) (hWT : W ≤ rowSpace M) :
    (∃ R : Matrix (Fin r) (Fin n) K,
      rowSpace (Matrix.fromRows L0 R * M) = W) ↔
      relativeDim (K := K) W (rowSpace (L0 * M)) ≤ r := by
  rw [exists_witness_iff_finrank_le L0 M W hW0 hWT]
  simp only [relativeDim]
  have hle : finrank K (rowSpace (L0 * M)) ≤ finrank K W :=
    Submodule.finrank_mono hW0
  omega

/-- The fixed-space minimum row count in terms of dimensions. -/
theorem minRowCount_of_feasibleSpace_eq {r0 n : ℕ} {m : Type*} [Fintype m]
    (L0 : Matrix (Fin r0) (Fin n) K) (M : Matrix (Fin n) m K)
    (W : Submodule K (m → K))
    (hW0 : rowSpace (L0 * M) ≤ W) :
    minRowCount_of_feasibleSpace L0 M W =
      r0 + finrank K W - finrank K (rowSpace (L0 * M)) := by
  have hle : finrank K (rowSpace (L0 * M)) ≤ finrank K W :=
    Submodule.finrank_mono hW0
  simp only [minRowCount_of_feasibleSpace, relativeDim]
  omega

/-- Splitting-type form of Corollary 3.1, conditional on the dimension formula
of 04.02.03. -/
theorem minRowCount_eq_sectionDimension {r0 n : ℕ} {m : Type*} [Fintype m]
    (L0 : Matrix (Fin r0) (Fin n) K) (M : Matrix (Fin n) m K)
    (W : Submodule K (m → K))
    (hW0 : rowSpace (L0 * M) ≤ W)
    (a b : ℕ) (es : List ℕ)
    (hs : sectionDimension es ≤ a + b)
    (hWdim : finrank K W = a + b - sectionDimension es) :
    minRowCount_of_feasibleSpace L0 M W =
      r0 + a + b - finrank K (rowSpace (L0 * M)) - sectionDimension es := by
  have hle : finrank K (rowSpace (L0 * M)) ≤ finrank K W :=
    Submodule.finrank_mono hW0
  have hle' : finrank K (rowSpace (L0 * M)) ≤ a + b - sectionDimension es := by
    rw [← hWdim]
    exact hle
  rw [minRowCount_of_feasibleSpace, relativeDim, hWdim]
  omega

/-- The dual dimension identity behind the optimization formulation: the
minimum row count of `W` equals `r₀ + dim Wmax - dim B - dim W₀`, where
`B = (W|Wmax)°` is the annihilator of `W` in `Wmax∨`. -/
theorem minRowCount_eq_dualObjective {F : Type*} [AddCommGroup F] [Module K F]
    [FiniteDimensional K F]
    (r0 : ℕ) (Wmax W0 W : Submodule K (F × F))
    (_hW0W : W0 ≤ W) (hW : W ≤ Wmax) :
    r0 + finrank K W - finrank K W0 =
      r0 + finrank K Wmax -
        finrank K (W.comap Wmax.subtype).dualAnnihilator - finrank K W0 := by
  have hcomap : finrank K (W.comap Wmax.subtype) = finrank K W :=
    (Submodule.comapSubtypeEquivOfLe hW).finrank_eq
  have hann : finrank K (W.comap Wmax.subtype).dualAnnihilator =
      finrank K Wmax - finrank K (W.comap Wmax.subtype) :=
    finrank_dualAnnihilator (W.comap Wmax.subtype)
  have hWle : finrank K W ≤ finrank K Wmax := Submodule.finrank_mono hW
  rw [hann, hcomap]
  omega

/-- The dual-space conditions corresponding to a feasible row space containing
`W0` inside `Wmax`. -/
def DualFeasiblePair {F : Type*} [AddCommGroup F] [Module K F]
    (Wmax W0 : Submodule K (F × F))
    (B : Submodule K (Module.Dual K Wmax))
    (D : Submodule K (Module.Dual K F)) : Prop :=
  B ≤ (W0.comap Wmax.subtype).dualAnnihilator ∧
    ∀ μ : Option K,
      Submodule.comap
          (((projectiveLinearProjection K F μ).comp Wmax.subtype).dualMap)
          B = D

/-- A feasible row space produces a dual-feasible pair. -/
theorem dualFeasiblePair_of_feasible {F : Type*} [AddCommGroup F] [Module K F]
    [FiniteDimensional K F]
    {Wmax W0 W : Submodule K (F × F)}
    (hW0 : W0 ≤ Wmax) (hW0W : W0 ≤ W) (hW : W ≤ Wmax)
    (hfeas : FeasibleProjection K F W) :
    DualFeasiblePair Wmax W0
      (W.comap Wmax.subtype).dualAnnihilator
      (pi1 W).dualAnnihilator :=
  (feasible_iff_dualAnnihilator_conditions Wmax W0 W hW0 hW).mp ⟨hW0W, hfeas⟩

/-- The row space reconstructed from a dual pair. -/
def spaceOfDualPair {F : Type*} [AddCommGroup F] [Module K F]
    (Wmax : Submodule K (F × F))
    (B : Submodule K (Module.Dual K Wmax)) : Submodule K (F × F) :=
  B.dualCoannihilator.map Wmax.subtype

/-- A dual-feasible pair reconstructs a feasible row space, and the two
annihilator constructions are mutually inverse. -/
theorem feasible_of_dualFeasiblePair {F : Type*} [AddCommGroup F] [Module K F]
    [FiniteDimensional K F]
    {Wmax W0 : Submodule K (F × F)} (hW0 : W0 ≤ Wmax)
    {B : Submodule K (Module.Dual K Wmax)}
    {D : Submodule K (Module.Dual K F)}
    (h : DualFeasiblePair Wmax W0 B D) :
    let W := spaceOfDualPair Wmax B
    W0 ≤ W ∧ W ≤ Wmax ∧ FeasibleProjection K F W ∧
      (W.comap Wmax.subtype).dualAnnihilator = B ∧
      (pi1 W).dualAnnihilator = D := by
  classical
  let W := spaceOfDualPair Wmax B
  have hWmax : W ≤ Wmax := by
    dsimp [W, spaceOfDualPair]
    exact Submodule.map_subtype_le _ _
  have hinj : Function.Injective Wmax.subtype := Submodule.injective_subtype Wmax
  have hWcomap : W.comap Wmax.subtype = B.dualCoannihilator := by
    dsimp [W, spaceOfDualPair]
    exact Submodule.comap_map_eq_of_injective (f := Wmax.subtype) hinj B.dualCoannihilator
  have hBann : (W.comap Wmax.subtype).dualAnnihilator = B := by
    rw [hWcomap]
    exact dualCoannihilator_dualAnnihilator_eq B
  have hW0' : W0.comap Wmax.subtype ≤ B.dualCoannihilator :=
    (le_dualAnnihilator_iff B (W0.comap Wmax.subtype)).mp h.1
  have hW0W : W0 ≤ W := by
    have hmap : W0 = (W0.comap Wmax.subtype).map Wmax.subtype := by
      rw [Submodule.map_comap_subtype, inf_of_le_right hW0]
    rw [hmap]
    dsimp [W, spaceOfDualPair]
    exact Submodule.map_mono hW0'
  have hD : (pi1 W).dualAnnihilator = D := by
    have hM := h.2 none
    have hmap : (W.comap Wmax.subtype).map
        ((projectiveLinearProjection K F none).comp Wmax.subtype) = pi1 W := by
      rw [Submodule.map_comp, Submodule.map_comap_subtype, inf_of_le_right hWmax]
      rfl
    rw [← hBann] at hM
    rw [comap_dualMap_dualAnnihilator, hmap] at hM
    exact hM
  have hfeas : FeasibleProjection K F W := by
    have hconds :
        (W.comap Wmax.subtype).dualAnnihilator ≤
            (W0.comap Wmax.subtype).dualAnnihilator ∧
          ∀ μ : Option K,
            Submodule.comap
                (((projectiveLinearProjection K F μ).comp Wmax.subtype).dualMap)
                (W.comap Wmax.subtype).dualAnnihilator =
              (pi1 W).dualAnnihilator := by
      refine ⟨?_, ?_⟩
      · rw [hBann]
        exact h.1
      · intro μ
        rw [hBann, hD]
        exact h.2 μ
    exact ((feasible_iff_dualAnnihilator_conditions Wmax W0 W hW0 hWmax).mpr hconds).2
  exact ⟨hW0W, hWmax, hfeas, hBann, hD⟩

/-- Existence of a feasible row space containing `W0` is equivalent to
existence of a dual-feasible pair. -/
theorem feasible_exists_iff_dualFeasiblePair {F : Type*} [AddCommGroup F]
    [Module K F] [FiniteDimensional K F]
    (Wmax W0 : Submodule K (F × F)) (hW0 : W0 ≤ Wmax) :
    (∃ W : Submodule K (F × F),
      W0 ≤ W ∧ W ≤ Wmax ∧ FeasibleProjection K F W) ↔
      ∃ B : Submodule K (Module.Dual K Wmax),
        ∃ D : Submodule K (Module.Dual K F), DualFeasiblePair Wmax W0 B D := by
  constructor
  · rintro ⟨W, hW0W, hWmax, hfeas⟩
    exact ⟨_, _, dualFeasiblePair_of_feasible hW0 hW0W hWmax hfeas⟩
  · rintro ⟨B, D, h⟩
    have hs := feasible_of_dualFeasiblePair hW0 h
    exact ⟨spaceOfDualPair Wmax B, hs.1, hs.2.1, hs.2.2.1⟩

/-- Reconstructing from the annihilator of `W` returns `W`. -/
theorem spaceOfDualPair_dualAnnihilator {F : Type*} [AddCommGroup F] [Module K F]
    {Wmax W : Submodule K (F × F)} (hW : W ≤ Wmax) :
    spaceOfDualPair Wmax ((W.comap Wmax.subtype).dualAnnihilator) = W := by
  have hBco : ((W.comap Wmax.subtype).dualAnnihilator).dualCoannihilator =
      W.comap Wmax.subtype :=
    dualAnnihilator_dualCoannihilator_eq _
  change (((W.comap Wmax.subtype).dualAnnihilator).dualCoannihilator).map
      Wmax.subtype = W
  rw [hBco, Submodule.map_comap_subtype, inf_of_le_right hW]

/-- The dimension of the space reconstructed from `B` is the codimension of
`B` in `Dual Wmax`. -/
theorem finrank_spaceOfDualPair {F : Type*} [AddCommGroup F] [Module K F]
    [FiniteDimensional K F] (Wmax : Submodule K (F × F))
    (B : Submodule K (Module.Dual K Wmax)) :
    finrank K (spaceOfDualPair Wmax B) = finrank K Wmax - finrank K B := by
  let W := spaceOfDualPair Wmax B
  have hWmax : W ≤ Wmax := by
    dsimp [W, spaceOfDualPair]
    exact Submodule.map_subtype_le _ _
  have hcomap : W.comap Wmax.subtype = B.dualCoannihilator := by
    dsimp [W, spaceOfDualPair]
    exact Submodule.comap_map_eq_of_injective (f := Wmax.subtype)
      (Submodule.injective_subtype Wmax) B.dualCoannihilator
  have hfin : finrank K W = finrank K (W.comap Wmax.subtype) :=
    (Submodule.comapSubtypeEquivOfLe hWmax).finrank_eq.symm
  rw [hcomap] at hfin
  have hsum := Subspace.finrank_add_finrank_dualCoannihilator_eq (K := K)
    (V := Wmax) B
  change finrank K W = finrank K Wmax - finrank K B
  omega

/-- The row-count objective expressed on the reconstructed dual pair. -/
theorem minRowCount_eq_dualObjective_of_dualFeasiblePair {F : Type*} [AddCommGroup F]
    [Module K F] [FiniteDimensional K F]
    {Wmax W0 : Submodule K (F × F)} (hW0 : W0 ≤ Wmax)
    {B : Submodule K (Module.Dual K Wmax)}
    {D : Submodule K (Module.Dual K F)}
    (h : DualFeasiblePair Wmax W0 B D) (r0 : ℕ) :
    r0 + finrank K (spaceOfDualPair Wmax B) - finrank K W0 =
      r0 + finrank K Wmax - finrank K B - finrank K W0 := by
  have hs := feasible_of_dualFeasiblePair hW0 h
  have hcomap : (spaceOfDualPair Wmax B).comap Wmax.subtype = B.dualCoannihilator := by
    dsimp [spaceOfDualPair]
    exact Submodule.comap_map_eq_of_injective (f := Wmax.subtype)
      (Submodule.injective_subtype Wmax) B.dualCoannihilator
  have hann : ((spaceOfDualPair Wmax B).comap Wmax.subtype).dualAnnihilator = B := by
    rw [hcomap]
    exact dualCoannihilator_dualAnnihilator_eq B
  have hmain := minRowCount_eq_dualObjective (K := K) (r0 := r0)
    (Wmax := Wmax) (W0 := W0) (W := spaceOfDualPair Wmax B) hs.1 hs.2.1
  rw [hann] at hmain
  exact hmain

/-- Minimizing the row count over feasible spaces containing `W0` is equivalent
to maximizing `dim B` over dual-feasible pairs. -/
theorem minRowCount_dualOptimization {F : Type*} [AddCommGroup F] [Module K F]
    [FiniteDimensional K F] (Wmax W0 : Submodule K (F × F)) (hW0 : W0 ≤ Wmax)
    (r0 : ℕ) :
    (∃ W : Submodule K (F × F),
      W0 ≤ W ∧ W ≤ Wmax ∧ FeasibleProjection K F W ∧
        ∀ W' : Submodule K (F × F),
          W0 ≤ W' → W' ≤ Wmax → FeasibleProjection K F W' →
            r0 + finrank K W - finrank K W0 ≤
              r0 + finrank K W' - finrank K W0) ↔
      ∃ B : Submodule K (Module.Dual K Wmax),
        ∃ D : Submodule K (Module.Dual K F), DualFeasiblePair Wmax W0 B D ∧
          ∀ B' : Submodule K (Module.Dual K Wmax),
            ∀ D' : Submodule K (Module.Dual K F), DualFeasiblePair Wmax W0 B' D' →
              finrank K B' ≤ finrank K B := by
  constructor
  · rintro ⟨W, hW0W, hWmax, hfeas, hmin⟩
    let B := (W.comap Wmax.subtype).dualAnnihilator
    let D := (pi1 W).dualAnnihilator
    have hpair : DualFeasiblePair Wmax W0 B D :=
      dualFeasiblePair_of_feasible hW0 hW0W hWmax hfeas
    have hBle : finrank K B ≤ finrank K Wmax := by
      calc
        finrank K B ≤ finrank K (Module.Dual K Wmax) := Submodule.finrank_le B
        _ = finrank K Wmax := Subspace.dual_finrank_eq
    refine ⟨B, D, hpair, ?_⟩
    intro B' D' hpair'
    let W' := spaceOfDualPair Wmax B'
    have hs := feasible_of_dualFeasiblePair hW0 hpair'
    have hmin' := hmin W' hs.1 hs.2.1 hs.2.2.1
    have hWrec : spaceOfDualPair Wmax B = W := by
      dsimp [B]
      exact spaceOfDualPair_dualAnnihilator hWmax
    have hWdim : finrank K W = finrank K Wmax - finrank K B := by
      rw [← hWrec]
      exact finrank_spaceOfDualPair Wmax B
    have hW'dim : finrank K W' = finrank K Wmax - finrank K B' :=
      finrank_spaceOfDualPair Wmax B'
    have hW0b : finrank K W0 ≤ finrank K Wmax - finrank K B := by
      have h := Submodule.finrank_mono hW0W
      simpa [hWdim] using h
    have hW0b' : finrank K W0 ≤ finrank K Wmax - finrank K B' := by
      have h := Submodule.finrank_mono hs.1
      rw [hW'dim] at h
      exact h
    have hB'le : finrank K B' ≤ finrank K Wmax := by
      calc
        finrank K B' ≤ finrank K (Module.Dual K Wmax) := Submodule.finrank_le B'
        _ = finrank K Wmax := Subspace.dual_finrank_eq
    rw [hWdim, hW'dim] at hmin'
    omega
  · rintro ⟨B, D, hpair, hmax⟩
    let W := spaceOfDualPair Wmax B
    have hs := feasible_of_dualFeasiblePair hW0 hpair
    have hBle : finrank K B ≤ finrank K Wmax := by
      calc
        finrank K B ≤ finrank K (Module.Dual K Wmax) := Submodule.finrank_le B
        _ = finrank K Wmax := Subspace.dual_finrank_eq
    refine ⟨W, hs.1, hs.2.1, hs.2.2.1, ?_⟩
    intro W' hW0W' hW'max hfeas'
    have hpair' : DualFeasiblePair Wmax W0
        (W'.comap Wmax.subtype).dualAnnihilator
        (pi1 W').dualAnnihilator :=
      dualFeasiblePair_of_feasible hW0 hW0W' hW'max hfeas'
    have hmax' := hmax _ _ hpair'
    have hWdim : finrank K W = finrank K Wmax - finrank K B :=
      finrank_spaceOfDualPair Wmax B
    have hWrec' : spaceOfDualPair Wmax
        ((W'.comap Wmax.subtype).dualAnnihilator) = W' :=
      spaceOfDualPair_dualAnnihilator hW'max
    have hW'dim : finrank K W' =
        finrank K Wmax -
          finrank K (W'.comap Wmax.subtype).dualAnnihilator := by
      conv_lhs => rw [← hWrec']
      exact finrank_spaceOfDualPair Wmax _
    have hW0b : finrank K W0 ≤ finrank K Wmax - finrank K B := by
      have h := Submodule.finrank_mono hs.1
      rw [hWdim] at h
      exact h
    have hW0b' : finrank K W0 ≤
        finrank K Wmax -
          finrank K (W'.comap Wmax.subtype).dualAnnihilator := by
      have h := Submodule.finrank_mono hW0W'
      rw [hW'dim] at h
      exact h
    have hAnnLeM : finrank K (W'.comap Wmax.subtype).dualAnnihilator ≤
        finrank K Wmax := le_trans hmax' hBle
    rw [hWdim, hW'dim]
    omega

/-- The global minimum row-slot count over all feasible row spaces. -/
noncomputable def globalMinRowCount {F : Type*} [AddCommGroup F] [Module K F]
    [FiniteDimensional K F] (Wmax W0 : Submodule K (F × F)) (r0 : ℕ) : ℕ :=
  sInf {q : ℕ | ∃ W : Submodule K (F × F),
    W0 ≤ W ∧ W ≤ Wmax ∧ FeasibleProjection K F W ∧
      q = r0 + finrank K W - finrank K W0}

/-- The maximum `dim B` over dual-feasible pairs. -/
noncomputable def dualMaxDimension {F : Type*} [AddCommGroup F] [Module K F]
    [FiniteDimensional K F] (Wmax W0 : Submodule K (F × F)) : ℕ :=
  sSup {b : ℕ | ∃ B : Submodule K (Module.Dual K Wmax),
    ∃ D : Submodule K (Module.Dual K F),
      DualFeasiblePair Wmax W0 B D ∧ b = finrank K B}

private lemma sInf_sub_eq_sub_sSup {C : ℕ} {A : Set ℕ}
    (hne : A.Nonempty) (hbdd : BddAbove A) :
    sInf {q : ℕ | ∃ b ∈ A, q = C - b} = C - sSup A := by
  classical
  have hmax : sSup A ∈ A := Nat.sSup_mem hne hbdd
  have hsne : {q : ℕ | ∃ b ∈ A, q = C - b}.Nonempty := by
    rcases hne with ⟨b, hb⟩
    exact ⟨C - b, b, hb, rfl⟩
  apply le_antisymm
  · apply Nat.sInf_le
    exact ⟨sSup A, hmax, rfl⟩
  · rcases Nat.sInf_mem hsne with ⟨b, hb, hq⟩
    rw [hq]
    have hb_le : b ≤ sSup A := le_csSup_of_le hbdd hb le_rfl
    exact Nat.sub_le_sub_left hb_le C

/-- Corollary 3.3 in the finite-dimensional dual model: the global minimum
row-slot count equals the dual maximum-dimension formula. -/
theorem globalMinRowCount_eq_dualMax {F : Type*} [AddCommGroup F] [Module K F]
    [FiniteDimensional K F] (Wmax W0 : Submodule K (F × F)) (hW0 : W0 ≤ Wmax)
    (r0 : ℕ) (hfeas : ∃ W : Submodule K (F × F),
      W0 ≤ W ∧ W ≤ Wmax ∧ FeasibleProjection K F W) :
    globalMinRowCount (K := K) Wmax W0 r0 =
      r0 + finrank K Wmax - finrank K W0 - dualMaxDimension (K := K) Wmax W0 := by
  classical
  let C : ℕ := r0 + finrank K Wmax - finrank K W0
  let A : Set ℕ := {b : ℕ | ∃ B : Submodule K (Module.Dual K Wmax),
    ∃ D : Submodule K (Module.Dual K F),
      DualFeasiblePair Wmax W0 B D ∧ b = finrank K B}
  have hAne : A.Nonempty := by
    rcases hfeas with ⟨W, hW0W, hWmax, hfeasW⟩
    let B := (W.comap Wmax.subtype).dualAnnihilator
    let D := (pi1 W).dualAnnihilator
    have hpair : DualFeasiblePair Wmax W0 B D :=
      dualFeasiblePair_of_feasible hW0 hW0W hWmax hfeasW
    exact ⟨finrank K B, B, D, hpair, rfl⟩
  have hAbdd : BddAbove A := by
    refine ⟨finrank K Wmax, ?_⟩
    rintro b ⟨B, D, hpair, rfl⟩
    calc
      finrank K B ≤ finrank K (Module.Dual K Wmax) := Submodule.finrank_le B
      _ = finrank K Wmax := Subspace.dual_finrank_eq
  have hS_eq :
      {q : ℕ | ∃ W : Submodule K (F × F),
        W0 ≤ W ∧ W ≤ Wmax ∧ FeasibleProjection K F W ∧
          q = r0 + finrank K W - finrank K W0} =
      {q : ℕ | ∃ b ∈ A, q = C - b} := by
    ext q
    constructor
    · rintro ⟨W, hW0W, hWmax, hfeasW, hq⟩
      let B := (W.comap Wmax.subtype).dualAnnihilator
      let D := (pi1 W).dualAnnihilator
      have hpair : DualFeasiblePair Wmax W0 B D :=
        dualFeasiblePair_of_feasible hW0 hW0W hWmax hfeasW
      have hrec : spaceOfDualPair Wmax B = W := by
        dsimp [B]
        exact spaceOfDualPair_dualAnnihilator hWmax
      have hdim : finrank K W = finrank K Wmax - finrank K B := by
        rw [← hrec]
        exact finrank_spaceOfDualPair (K := K) Wmax B
      have hbA : finrank K B ∈ A := ⟨B, D, hpair, rfl⟩
      refine ⟨finrank K B, hbA, ?_⟩
      rw [hq]
      have hb_le : finrank K B ≤ finrank K Wmax := by
        calc
          finrank K B ≤ finrank K (Module.Dual K Wmax) := Submodule.finrank_le B
          _ = finrank K Wmax := Subspace.dual_finrank_eq
      have hw0 : finrank K W0 ≤ finrank K W := Submodule.finrank_mono hW0W
      dsimp [C]
      omega
    · rintro ⟨b, hbA, hq⟩
      rcases hbA with ⟨B, D, hpair, rfl⟩
      let W := spaceOfDualPair Wmax B
      have hs := feasible_of_dualFeasiblePair hW0 hpair
      refine ⟨W, hs.1, hs.2.1, hs.2.2.1, ?_⟩
      have hdim : finrank K W = finrank K Wmax - finrank K B :=
        finrank_spaceOfDualPair (K := K) Wmax B
      have hb_le : finrank K B ≤ finrank K Wmax := by
        calc
          finrank K B ≤ finrank K (Module.Dual K Wmax) := Submodule.finrank_le B
          _ = finrank K Wmax := Subspace.dual_finrank_eq
      have hw0 : finrank K W0 ≤ finrank K W := Submodule.finrank_mono hs.1
      rw [hq]
      dsimp [C]
      omega
  have hsub := sInf_sub_eq_sub_sSup (C := C) hAne hAbdd
  have hdual : dualMaxDimension (K := K) Wmax W0 = sSup A := rfl
  change globalMinRowCount (K := K) Wmax W0 r0 =
    C - dualMaxDimension (K := K) Wmax W0
  calc
    globalMinRowCount (K := K) Wmax W0 r0 =
        sInf {q : ℕ | ∃ W : Submodule K (F × F),
          W0 ≤ W ∧ W ≤ Wmax ∧ FeasibleProjection K F W ∧
            q = r0 + finrank K W - finrank K W0} := rfl
    _ = sInf {q : ℕ | ∃ b ∈ A, q = C - b} := by rw [hS_eq]
    _ = C - sSup A := hsub
    _ = C - dualMaxDimension (K := K) Wmax W0 := by rw [hdual]

end Q1.Section04_KroneckerDynamicProgramming.Subsection02_DualRepresentationAndGeometricReduction.RowSlotObjectiveDual
