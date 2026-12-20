import Q1.Section03_ParametricComplexity.Subsection00_FeasibleOrderLegacy.R03_01_01_MinimalOrderTheorem.Main
import Q1.Tools.RowSpace
import Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.R02_03_01_QuotientFreeRows.Main
import Q1.Section02_EquivalentReformulation.Subsection01_Equivalence.R02_01_02_SubspaceRepresentation.Main
import Q1.Section00_EquivalentReformulation.Subsection01_Compression.R00_01_02_CompressionCriterion.Main
import Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.R02_03_03_MaxFeasibleSpace.Main
import Q1.Section00_EquivalentReformulation.Subsection03_Projections.R00_03_01_RowSpaceForm.Main

/-! 02.04.01：最小阶阈值与结构上界的 Section 02 接口。

证明层复用旧 Section03 的 `DEC`（参数为自由行数）和最小自由行数。
-/

namespace Q1.Section02_EquivalentReformulation.Subsection04_MinimalOrder.OrderThreshold

open Matrix Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion
open Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.QuotientFreeRows
open Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.MaxFeasibleSpace
open Q1.Section00_EquivalentReformulation.Subsection03_Projections.RowSpaceForm

variable {K : Type*} [Field K]

/-- 自由行数为 `r` 的判定（复用旧 Section03 的接口）。 -/
abbrev freeDEC {p r0 n : ℕ} (C : Matrix (Fin p) (Fin n) K)
    (A : Matrix (Fin n) (Fin n) K) (L0 : Matrix (Fin r0) (Fin n) K) (r : ℕ) : Prop :=
  Q1.Section03_ParametricComplexity.Subsection00_FeasibleOrderLegacy.MinimalOrderTheorem.DEC C A L0 r

/-- 总行数为 `q` 的判定；与原问题的 `DEC(q)` 对齐。 -/
def totalDEC {p r0 n : ℕ} (C : Matrix (Fin p) (Fin n) K)
    (A : Matrix (Fin n) (Fin n) K) (L0 : Matrix (Fin r0) (Fin n) K) (q : ℕ) : Prop :=
  ∃ hq : r0 ≤ q, freeDEC C A L0 (q - r0)

/-- 02.04.01.4：最小自由行数，按无解取 `+∞` 的口径写成 `WithTop ℕ`。 -/
noncomputable def tMin {p r0 n : ℕ} (C : Matrix (Fin p) (Fin n) K)
    (A : Matrix (Fin n) (Fin n) K) (L0 : Matrix (Fin r0) (Fin n) K) : WithTop ℕ := by
  classical
  exact
    if h : ∃ r, freeDEC C A L0 r then
      (Q1.Section03_ParametricComplexity.Subsection00_FeasibleOrderLegacy.MinimalOrderTheorem.minFreeRows
        C A L0 h : WithTop ℕ)
    else ⊤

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
        (Q1.Section03_ParametricComplexity.Subsection00_FeasibleOrderLegacy.MinimalOrderTheorem.minFreeRows_le
          C A L0 h hr)
    · intro hle
      have hle' : Q1.Section03_ParametricComplexity.Subsection00_FeasibleOrderLegacy.MinimalOrderTheorem.minFreeRows
          C A L0 h ≤ r := by exact_mod_cast hle
      exact Q1.Section03_ParametricComplexity.Subsection00_FeasibleOrderLegacy.MinimalOrderTheorem.DEC_of_le
        C A L0 hle'
        (Q1.Section03_ParametricComplexity.Subsection00_FeasibleOrderLegacy.MinimalOrderTheorem.DEC_minFreeRows
          C A L0 h)
  · rw [dif_neg h]
    constructor
    · intro hr
      exact False.elim (h ⟨r, hr⟩)
    · intro hle
      simp at hle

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
    (Q1.Section03_ParametricComplexity.Subsection00_FeasibleOrderLegacy.MinimalOrderTheorem.minFreeRows_le_two_ell
      C A L0 N hN h)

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

/-- 02.04.01.1：最大目标维数 `m = dim(W_max / W₀)`，无可行解时取 `+∞`。 -/
noncomputable def targetRelativeDim {p r0 n k : ℕ}
    (C : Matrix (Fin p) (Fin n) K) (A : Matrix (Fin n) (Fin n) K)
    (L0 : Matrix (Fin r0) (Fin n) K) (N : Matrix (Fin n) (Fin k) K) : WithTop ℕ := by
  classical
  exact
    if _h : ∃ r, freeDEC C A L0 r then
      (Q1.Section03_ParametricComplexity.Subsection00_FeasibleOrderLegacy.MinimalOrderTheorem.relativeDim
        (Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.MaxFeasibleSpace.maxFeasiblePairSpace A C N)
        (fixedRowPairSpace L0 N A) : WithTop ℕ)
    else ⊤


/-- 02.04.01.1：在存在可行解时，把目标维数取为自然数版本。 -/
noncomputable def targetRelativeDimNat {p r0 n k : ℕ}
    (C : Matrix (Fin p) (Fin n) K) (A : Matrix (Fin n) (Fin n) K)
    (L0 : Matrix (Fin r0) (Fin n) K) (N : Matrix (Fin n) (Fin k) K)
    (h : ∃ r, freeDEC C A L0 r) : ℕ :=
  Q1.Section03_ParametricComplexity.Subsection00_FeasibleOrderLegacy.MinimalOrderTheorem.relativeDim
    (maxFeasiblePairSpace A C N) (fixedRowPairSpace L0 N A)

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
    exact Q1.Section03_ParametricComplexity.Subsection00_FeasibleOrderLegacy.MinimalOrderTheorem.DEC_of_le
      C A L0 hle hdec
  · intro _
    have hsub : (r0 + targetRelativeDimNat C A L0 N h) - r0 = targetRelativeDimNat C A L0 N h := by omega
    exact ⟨by omega, by simpa [hsub] using hdec⟩

end Q1.Section02_EquivalentReformulation.Subsection04_MinimalOrder.OrderThreshold
