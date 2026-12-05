import Q1.Section00_EquivalentReformulation.Subsection01_Compression.R00_01_02_CompressionCriterion.Definitions
import Q1.Section00_EquivalentReformulation.Subsection01_Compression.R00_01_02_CompressionCriterion.Main

/-!
`Q1/Section02_FeasibilityCertificates/Subsection03_Certificates/R02_03_03_ExactDecision/Definitions.lean`

02.03.03 的接口层：`DEC`（同域）与 `DECℂ`（实设计、复谱）的定义，以及
压缩判据在这两个问题上的组装。主定理（r=0 的 (R0) 判定）尚未迁入。
-/

set_option linter.dupNamespace false

open Matrix

namespace Q1.Section02_FeasibilityCertificates.Subsection03_Certificates.ExactDecision

open Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion

variable {K : Type*} [Field K]

/-- `DEC`（同域）：存在 `r` 个自由行，使 `L = [L0; R]` 满足 (5a)(5b)。 -/
def DEC {p r0 n : ℕ}
    (C : Matrix (Fin p) (Fin n) K) (A : Matrix (Fin n) (Fin n) K)
    (L0 : Matrix (Fin r0) (Fin n) K) (r : ℕ) : Prop :=
  ∃ R : Matrix (Fin r) (Fin n) K,
    let L := Matrix.fromRows L0 R
    rawAlgebraic C (C * A) L (L * A) ∧ rawSpectral C (C * A) L (L * A)

/-- `DEC` 的压缩形式。 -/
theorem DEC_iff_compressed {p r0 n k : ℕ}
    (C : Matrix (Fin p) (Fin n) K) (A : Matrix (Fin n) (Fin n) K)
    (L0 : Matrix (Fin r0) (Fin n) K) (r : ℕ) (N : Matrix (Fin n) (Fin k) K)
    (hN : N.mulVecLin.range = (Matrix.fromRows (C * A) C).mulVecLin.ker) :
    DEC C A L0 r ↔ ∃ R : Matrix (Fin r) (Fin n) K,
      let L := Matrix.fromRows L0 R
      compressedAlgebraic (L * N) (L * A * N) ∧
        compressedSpectral (L * N) (L * A * N) := by
  constructor
  · rintro ⟨R, h1, h2⟩
    refine ⟨R, ?_, ?_⟩
    · exact (rawAlgebraic_iff_compressed C (C * A) (Matrix.fromRows L0 R)
        (Matrix.fromRows L0 R * A) N hN).mp h1
    · exact (rawSpectral_iff_compressed C (C * A) (Matrix.fromRows L0 R)
        (Matrix.fromRows L0 R * A) N hN).mp h2
  · rintro ⟨R, h1, h2⟩
    refine ⟨R, ?_, ?_⟩
    · exact (rawAlgebraic_iff_compressed C (C * A) (Matrix.fromRows L0 R)
        (Matrix.fromRows L0 R * A) N hN).mpr h1
    · exact (rawSpectral_iff_compressed C (C * A) (Matrix.fromRows L0 R)
        (Matrix.fromRows L0 R * A) N hN).mpr h2

/-- `DECℂ`（实设计、复谱）：设计 `R` 为实，秩与谱按 `ℂ` 计算。 -/
def DECℂ {p r0 n : ℕ}
    (C : Matrix (Fin p) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (L0 : Matrix (Fin r0) (Fin n) ℝ) (r : ℕ) : Prop :=
  ∃ R : Matrix (Fin r) (Fin n) ℝ,
    let Cc : Matrix (Fin p) (Fin n) ℂ := C.map (algebraMap ℝ ℂ)
    let Ac : Matrix (Fin n) (Fin n) ℂ := A.map (algebraMap ℝ ℂ)
    let L : Matrix (Fin r0 ⊕ Fin r) (Fin n) ℂ :=
      (Matrix.fromRows L0 R).map (algebraMap ℝ ℂ)
    rawAlgebraic Cc (Cc * Ac) L (L * Ac) ∧ rawSpectral Cc (Cc * Ac) L (L * Ac)

/-- `DECℂ` 的压缩形式（域转移由 `K = ℂ` 上的压缩判据完成）。 -/
theorem DEC_complex_iff_compressed {p r0 n k : ℕ}
    (C : Matrix (Fin p) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (L0 : Matrix (Fin r0) (Fin n) ℝ) (r : ℕ) (N : Matrix (Fin n) (Fin k) ℂ)
    (hN : N.mulVecLin.range =
      (Matrix.fromRows ((C.map (algebraMap ℝ ℂ)) * (A.map (algebraMap ℝ ℂ)))
        (C.map (algebraMap ℝ ℂ))).mulVecLin.ker) :
    DECℂ C A L0 r ↔ ∃ R : Matrix (Fin r) (Fin n) ℝ,
      let _Cc : Matrix (Fin p) (Fin n) ℂ := C.map (algebraMap ℝ ℂ)
      let Ac : Matrix (Fin n) (Fin n) ℂ := A.map (algebraMap ℝ ℂ)
      let L : Matrix (Fin r0 ⊕ Fin r) (Fin n) ℂ :=
        (Matrix.fromRows L0 R).map (algebraMap ℝ ℂ)
      compressedAlgebraic (L * N) (L * Ac * N) ∧
        compressedSpectral (L * N) (L * Ac * N) := by
  unfold DECℂ
  constructor
  · rintro ⟨R, h1, h2⟩
    refine ⟨R, ?_, ?_⟩
    · exact (rawAlgebraic_iff_compressed _ _ _ _ N hN).mp h1
    · exact (rawSpectral_iff_compressed _ _ _ _ N hN).mp h2
  · rintro ⟨R, h1, h2⟩
    refine ⟨R, ?_, ?_⟩
    · exact (rawAlgebraic_iff_compressed _ _ _ _ N hN).mpr h1
    · exact (rawSpectral_iff_compressed _ _ _ _ N hN).mpr h2

end Q1.Section02_FeasibilityCertificates.Subsection03_Certificates.ExactDecision
