import Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.R02_03_01_QuotientFreeRows.Statements
import Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.R02_03_01_QuotientFreeRows.Internal.Auxiliary

/-! R02_03_01_QuotientFreeRows 的正文证明（Quotient）。 -/

namespace Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.QuotientFreeRows

open Module LinearMap Matrix
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion
open Q1.Tools.LinearAlgebra.Subsection02_Subspaces.AttainablePairs
open Q1.Tools.LinearAlgebra.Subsection03_Projections.RowSpaceForm
open Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.SystemModel
open Q1.Section02_EquivalentReformulation.Tools.PairBridge
variable {K : Type*} [Field K]

/-- [Claim 3.2] 夹逼：对任意 `R`，`W₀ ⊆ W ⊆ T_pair` 且 `dim W ≤ dim W₀ + r`。 -/
theorem sandwich {r0 r n k : ℕ} (L0 : Matrix (Fin r0) (Fin n) K)
    (R : Matrix (Fin r) (Fin n) K) (N : Matrix (Fin n) (Fin k) K)
    (A : Matrix (Fin n) (Fin n) K) :
    fixedRowPairSpace L0 N A ≤ compressedPairSpace (Matrix.fromRows L0 R) N A ∧
    compressedPairSpace (Matrix.fromRows L0 R) N A ≤ targetPairSpace N A ∧
    Module.finrank K ↥(compressedPairSpace (Matrix.fromRows L0 R) N A) ≤
      Module.finrank K ↥(fixedRowPairSpace L0 N A) + r := by
  classical
  have hs := Q1.Tools.LinearAlgebra.Subsection02_Subspaces.Sandwich.sandwich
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

example : sandwich_statement := @sandwich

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
    Q1.Tools.LinearAlgebra.Subsection02_Subspaces.Sandwich.sandwich_converse
      (K := K) L0 (rowPairMatrix N A) W' hW0' hWT' hdim'
  refine ⟨R, ?_⟩
  have h := congrArg (fun S => S.map e.toLinearMap) hR
  rw [map_split_compressedPairSpace (K := K) L0 R N A, hW'e] at h
  exact h

/-! ### Section 01 可行性接口：从复化秩条件到投影条件与最小相对维数 -/

example : sandwich_converse_statement := @sandwich_converse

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

example : minFreeRows_eq_minRelativeDim_statement := @minFreeRows_eq_minRelativeDim

end Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.QuotientFreeRows
