import Q1.Section02_EquivalentReformulation.Subsection04_MinimalOrder.R02_04_01_OrderThreshold.Statements
import Q1.Section02_EquivalentReformulation.Subsection04_MinimalOrder.R02_04_01_OrderThreshold.Internal.Auxiliary

/-! R02_04_01_OrderThreshold 的正文证明（Threshold）。 -/

namespace Q1.Section02_EquivalentReformulation.Subsection04_MinimalOrder.OrderThreshold

open Matrix Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion
open Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.QuotientFreeRows
open Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.MaxFeasibleSpace
open Q1.Tools.LinearAlgebra.Subsection03_Projections.RowSpaceForm
variable {K : Type*} [Field K]

/-- 02.04.01.4：阈值定理，按总行数 `r₀+r` 表述。 -/
theorem qMin_threshold {p r0 n : ℕ} (C : Matrix (Fin p) (Fin n) K)
    (A : Matrix (Fin n) (Fin n) K) (L0 : Matrix (Fin r0) (Fin n) K) (r : ℕ) :
    totalDEC C A L0 (r0 + r) ↔ tMin C A L0 ≤ (r : WithTop ℕ) := by
  have htot : totalDEC C A L0 (r0 + r) ↔ freeDEC C A L0 r := by
    constructor
    · rintro ⟨hq, hr⟩
      simpa [Nat.add_sub_cancel_left] using hr
    · intro hr
      exact ⟨Nat.le_add_right r0 r, by simpa using hr⟩
  rw [htot, tMin_le_iff_freeDEC]

example : qMin_threshold_statement := @qMin_threshold

/-- 02.04.01.2：若存在可行解，最小自由行数不超过 `2ℓ`。 -/
theorem tMin_le_two_ell {p r0 n k : ℕ} (C : Matrix (Fin p) (Fin n) K)
    (A : Matrix (Fin n) (Fin n) K) (L0 : Matrix (Fin r0) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K)
    (hN : N.mulVecLin.range = (Matrix.fromRows (C * A) C).mulVecLin.ker)
    (h : ∃ r, freeDEC C A L0 r) :
    tMin C A L0 ≤
      ((2 * Module.finrank K ↥(rowSpace (A * N)) : ℕ) : WithTop ℕ) := by
  classical
  unfold tMin
  rw [dif_pos h]
  exact_mod_cast
    (Q1.Section02_EquivalentReformulation.Tools.MinimalOrder.minFreeRows_le_two_ell
      C A L0 N hN h)

example : tMin_le_two_ell_statement := @tMin_le_two_ell

/-- 02.04.01.3：`q₀ = r₀ + 2ℓ` 处的饱和性。 -/
theorem DEC_saturation_slot_two_ell {p r0 n k : ℕ}
    (C : Matrix (Fin p) (Fin n) K) (A : Matrix (Fin n) (Fin n) K)
    (L0 : Matrix (Fin r0) (Fin n) K) (N : Matrix (Fin n) (Fin k) K)
    (hN : N.mulVecLin.range = (Matrix.fromRows (C * A) C).mulVecLin.ker)
    {q : ℕ} (hq : r0 + 2 * Module.finrank K ↥(rowSpace (A * N)) ≤ q) :
    totalDEC C A L0 (r0 + 2 * Module.finrank K ↥(rowSpace (A * N))) ↔
      totalDEC C A L0 q := by
  classical
  have hleft : totalDEC C A L0 (r0 + 2 * Module.finrank K ↥(rowSpace (A * N))) ↔
      tMin C A L0 ≤ ((2 * Module.finrank K ↥(rowSpace (A * N)) : ℕ) : WithTop ℕ) :=
    qMin_threshold C A L0 (2 * Module.finrank K ↥(rowSpace (A * N)))
  have hright : totalDEC C A L0 q ↔ tMin C A L0 ≤ ((q - r0 : ℕ) : WithTop ℕ) := by
    have hqeq : r0 + (q - r0) = q := by omega
    have h := qMin_threshold C A L0 (q - r0)
    simpa [hqeq] using h
  rw [hleft, hright]
  by_cases h : ∃ r, freeDEC C A L0 r
  · have hle : tMin C A L0 ≤
        (2 * Module.finrank K ↥(rowSpace (A * N)) : ℕ) := by
      exact_mod_cast (tMin_le_two_ell C A L0 N hN h)
    have hle' : (2 * Module.finrank K ↥(rowSpace (A * N)) : ℕ) ≤ q - r0 := by omega
    have htop : tMin C A L0 ≤ ((q - r0 : ℕ) : WithTop ℕ) :=
      hle.trans (by exact_mod_cast hle')
    exact ⟨fun _ => htop, fun _ => hle⟩
  · have ht : tMin C A L0 = ⊤ := by
      unfold tMin
      rw [dif_neg h]
    have hL : ¬ tMin C A L0 ≤
        ((2 * Module.finrank K ↥(rowSpace (A * N)) : ℕ) : WithTop ℕ) := by
      simp only [ht, top_le_iff]
      change ¬ (((2 * Module.finrank K ↥(rowSpace (A * N)) : ℕ) : WithTop ℕ)) = ⊤
      exact WithTop.coe_ne_top
    have hR : ¬ tMin C A L0 ≤ ((q - r0 : ℕ) : WithTop ℕ) := by
      simp [ht]
    constructor
    · intro hA
      exact False.elim (hL hA)
    · intro hB
      exact False.elim (hR hB)

example : DEC_saturation_slot_two_ell_statement := @DEC_saturation_slot_two_ell

/-- 02.04.01.3：`q₀ = r₀ + m` 处的饱和性。 -/
theorem DEC_saturation_slot_targetDim {p r0 n k : ℕ} [IsAlgClosed K]
    (C : Matrix (Fin p) (Fin n) K) (A : Matrix (Fin n) (Fin n) K)
    (L0 : Matrix (Fin r0) (Fin n) K) (N : Matrix (Fin n) (Fin k) K)
    (hN : N.mulVecLin.range = (Matrix.fromRows (C * A) C).mulVecLin.ker)
    (h : ∃ r, freeDEC C A L0 r) {q : ℕ}
    (hq : r0 + targetRelativeDimNat C A L0 N h ≤ q) :
    totalDEC C A L0 (r0 + targetRelativeDimNat C A L0 N h) ↔ totalDEC C A L0 q := by
  classical
  have hdec := targetDim_freeDEC C A L0 N hN h
  constructor
  · intro _
    refine ⟨by omega, ?_⟩
    have hle : targetRelativeDimNat C A L0 N h ≤ q - r0 := by omega
    exact Q1.Section02_EquivalentReformulation.Tools.MinimalOrder.DEC_of_le
      C A L0 hle hdec
  · intro _
    have hsub : (r0 + targetRelativeDimNat C A L0 N h) - r0 = targetRelativeDimNat C A L0 N h := by omega
    exact ⟨by omega, by simpa [hsub] using hdec⟩

example : DEC_saturation_slot_targetDim_statement := @DEC_saturation_slot_targetDim

end Q1.Section02_EquivalentReformulation.Subsection04_MinimalOrder.OrderThreshold
