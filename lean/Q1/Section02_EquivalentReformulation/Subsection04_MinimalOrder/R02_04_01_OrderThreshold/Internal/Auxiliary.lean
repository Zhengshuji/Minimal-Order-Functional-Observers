import Q1.Section02_EquivalentReformulation.Subsection04_MinimalOrder.R02_04_01_OrderThreshold.Statements

/-! R02_04_01_OrderThreshold 的辅助引理。 -/

namespace Q1.Section02_EquivalentReformulation.Subsection04_MinimalOrder.OrderThreshold

open Matrix Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion
open Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.QuotientFreeRows
open Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.MaxFeasibleSpace
open Q1.Tools.LinearAlgebra.Subsection03_Projections.RowSpaceForm
variable {K : Type*} [Field K]

/-- 02.04.01.4：最小自由行数与判定问题的阈值等价。 -/
theorem tMin_le_iff_freeDEC {p r0 n : ℕ} (C : Matrix (Fin p) (Fin n) K)
    (A : Matrix (Fin n) (Fin n) K) (L0 : Matrix (Fin r0) (Fin n) K) (r : ℕ) :
    freeDEC C A L0 r ↔ tMin C A L0 ≤ (r : WithTop ℕ) := by
  classical
  unfold tMin
  by_cases h : ∃ r, freeDEC C A L0 r
  · rw [dif_pos h]
    constructor
    · intro hr
      exact_mod_cast
        (Q1.Section02_EquivalentReformulation.Tools.MinimalOrder.minFreeRows_le
          C A L0 h hr)
    · intro hle
      have hle' : Q1.Section02_EquivalentReformulation.Tools.MinimalOrder.minFreeRows
          C A L0 h ≤ r := by exact_mod_cast hle
      exact Q1.Section02_EquivalentReformulation.Tools.MinimalOrder.DEC_of_le
        C A L0 hle'
        (Q1.Section02_EquivalentReformulation.Tools.MinimalOrder.DEC_minFreeRows
          C A L0 h)
  · rw [dif_neg h]
    constructor
    · intro hr
      exact False.elim (h ⟨r, hr⟩)
    · intro hle
      simp at hle

/-- 存在可行解时，`WithTop` 版本与自然数版本一致。 -/
theorem targetRelativeDim_eq_coe {p r0 n k : ℕ}
    (C : Matrix (Fin p) (Fin n) K) (A : Matrix (Fin n) (Fin n) K)
    (L0 : Matrix (Fin r0) (Fin n) K) (N : Matrix (Fin n) (Fin k) K)
    (h : ∃ r, freeDEC C A L0 r) :
    targetRelativeDim C A L0 N = (targetRelativeDimNat C A L0 N h : WithTop ℕ) := by
  simp [targetRelativeDim, targetRelativeDimNat, h]

/-- 02.04.01.3：存在可行解时，`m = dim(W_max/W₀)` 本身是可行的自由行数。 -/
theorem targetDim_freeDEC {p r0 n k : ℕ} [IsAlgClosed K]
    (C : Matrix (Fin p) (Fin n) K) (A : Matrix (Fin n) (Fin n) K)
    (L0 : Matrix (Fin r0) (Fin n) K) (N : Matrix (Fin n) (Fin k) K)
    (hN : N.mulVecLin.range = (Matrix.fromRows (C * A) C).mulVecLin.ker)
    (h : ∃ r, freeDEC C A L0 r) :
    freeDEC C A L0 (targetRelativeDimNat C A L0 N h) := by
  classical
  let Wmax := maxFeasiblePairSpace A C N
  let W0 := fixedRowPairSpace L0 N A
  obtain ⟨r, R0, hcond⟩ := h
  have hex : ∃ r, freeDEC C A L0 r := ⟨r, R0, hcond⟩
  let L0R := Matrix.fromRows L0 R0
  have hle0 : rowSpace (L0R * (A * N)) ≤ rowSpace (L0R * N) := by
    simpa [Matrix.mul_assoc] using
      (rawAlgebraic_iff_rowSpace C (C * A) L0R (L0R * A) N hN).mp hcond.1
  have hspec0 : ∀ lam : K, (lam • (L0R * N) - L0R * (A * N)).rank = (L0R * N).rank := by
    intro lam
    have hc := (rawSpectral_iff_compressed C (C * A) L0R (L0R * A) N hN).mp hcond.2 lam
    simpa [Matrix.mul_assoc] using hc
  have hW0W : W0 ≤ Wmax := by
    have hmax : compressedPairSpace L0R N A ≤ Wmax := by
      change pairRowSpace (L0R * N) ((L0R * A) * N) ≤ Wmax
      simpa [Matrix.mul_assoc] using
        (maximal_feasible_space (K := K) A C N hN L0R hle0 hspec0)
    have hs := (sandwich (K := K) L0 R0 N A).1
    exact hs.trans hmax
  have hWT : Wmax ≤ targetPairSpace N A :=
    maxFeasiblePairSpace_le_targetPairSpace A C N
  let m := targetRelativeDimNat C A L0 N hex
  have hdim : Module.finrank K ↥Wmax ≤ Module.finrank K ↥W0 + m := by
    have hle : Module.finrank K ↥W0 ≤ Module.finrank K ↥Wmax := Submodule.finrank_mono hW0W
    change Module.finrank K ↥Wmax ≤ Module.finrank K ↥W0 +
      (Module.finrank K ↥Wmax - Module.finrank K ↥W0)
    rw [Nat.add_comm, Nat.sub_add_cancel hle]
  obtain ⟨R, hR⟩ := sandwich_converse (K := K) L0 N A Wmax hW0W hWT hdim
  let L := Matrix.fromRows L0 R
  have hcomp : compressedPairSpace L N A = Wmax := hR
  have hfeasW := maxFeasiblePairSpace_feasible (K := K) A C N hN
  have hcomp' : Q1.Section02_EquivalentReformulation.Subsection01_Equivalence.SubspaceRepresentation.pairRowSpace
      (L * N) ((L * A) * N) = Wmax := by
    change compressedPairSpace L N A = Wmax
    exact hcomp
  have hrawA : rawAlgebraic C (C * A) L (L * A) := by
    apply (Q1.Section02_EquivalentReformulation.Subsection01_Equivalence.SubspaceRepresentation.condA_via_W
      (K := K) C (C * A) L (L * A) N hN).mpr
    rw [hcomp']
    simpa [Wmax] using hfeasW.1
  have hrawS : rawSpectral C (C * A) L (L * A) := by
    apply (Q1.Section02_EquivalentReformulation.Subsection01_Equivalence.SubspaceRepresentation.condB_via_W
      (K := K) C (C * A) L (L * A) N hN).mpr
    intro lam
    rw [hcomp']
    have hq : Q1.Section02_EquivalentReformulation.Subsection01_Equivalence.SubspaceRepresentation.piLam lam Wmax =
        Q1.Section02_EquivalentReformulation.Subsection01_Equivalence.SubspaceRepresentation.pi1 Wmax := by
      simpa [Wmax] using hfeasW.2 lam
    rw [hq]
  exact ⟨R, hrawA, hrawS⟩

end Q1.Section02_EquivalentReformulation.Subsection04_MinimalOrder.OrderThreshold
