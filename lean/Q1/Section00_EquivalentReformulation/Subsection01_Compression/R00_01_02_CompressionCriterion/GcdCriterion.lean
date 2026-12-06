import Q1.Tools.MinorRank
import Q1.Section00_EquivalentReformulation.Subsection01_Compression.R00_01_02_CompressionCriterion.Definitions
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.RingTheory.Polynomial.Content

/-! 00.01.02 Claim 5 / Corollary 3：最大子式族、公共零点与 gcd 判据。 -/

open Matrix Polynomial
open Q1.Section02_FeasibilityCertificates.Subsection03_Certificates.ZeroFreeRows
open scoped BigOperators

namespace Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion

variable {K : Type*} [Field K] [DecidableEq K]

/-- 有限族的多项式 gcd 为非零常数。 -/
def PencilFamilyGcdIsConst {ι : Type*} [Fintype ι] (f : ι → K[X]) : Prop :=
  ∃ c : K, c ≠ 0 ∧ Finset.univ.gcd f = Polynomial.C c

/-- 有限族在 `K` 中没有公共零点。 -/
def PencilNoCommonRoot {ι : Type*} (f : ι → K[X]) : Prop :=
  ∀ z : K, ∃ i, (f i).eval z ≠ 0

/-- 常数 gcd ⇒ 无公共零点。 -/
theorem pencilNoCommonRoot_of_gcd_isConst {ι : Type*} [Fintype ι] {f : ι → K[X]}
    (h : PencilFamilyGcdIsConst f) : PencilNoCommonRoot f := by
  classical
  intro z
  by_contra hcon
  push Not at hcon
  obtain ⟨c, hc, hgcd⟩ := h
  obtain ⟨g, hg⟩ := Finset.gcd_eq_sum_mul (Finset.univ : Finset ι) f
  have hsum : (∑ a, f a * g a) = Polynomial.C c := hg.symm.trans hgcd
  have hzero : (∑ a, (f a).eval z * (g a).eval z) = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [hcon a, zero_mul]
  have heval := congrArg (fun p : K[X] => p.eval z) hsum
  rw [Polynomial.eval_finsetSum, Polynomial.eval_C] at heval
  simp only [Polynomial.eval_mul] at heval
  rw [hzero] at heval
  exact hc heval.symm

/-- 无公共零点 ⇒ 常数 gcd（代数闭域）。 -/
theorem pencilGcd_isConst_of_noCommonRoot [IsAlgClosed K] {ι : Type*} [Fintype ι]
    {f : ι → K[X]} (h : PencilNoCommonRoot f) : PencilFamilyGcdIsConst f := by
  classical
  set d : K[X] := Finset.univ.gcd f with hd
  have hdvd : ∀ a, d ∣ f a := fun a => Finset.gcd_dvd (Finset.mem_univ a)
  have hdne : d ≠ 0 := by
    intro h0
    obtain ⟨i, hi⟩ := h 0
    have hfi : f i = 0 := by
      have := (Finset.gcd_eq_zero_iff.mp h0) i (Finset.mem_univ i)
      simpa using this
    exact hi (by rw [hfi, Polynomial.eval_zero])
  have hdeg : d.natDegree = 0 := by
    by_contra hne
    have hpos : 0 < d.natDegree := Nat.pos_of_ne_zero hne
    have hdegpos : d.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hdne]
      exact_mod_cast hpos.ne'
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root d hdegpos
    obtain ⟨i, hi⟩ := h z
    obtain ⟨q, hq⟩ := hdvd i
    apply hi
    rw [hq, Polynomial.eval_mul, hz, zero_mul]
  have hdC : d = Polynomial.C (d.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
  have hcoeff : d.coeff 0 ≠ 0 := by
    have hlc : d.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hdne
    rwa [← Polynomial.coeff_natDegree, hdeg] at hlc
  exact ⟨d.coeff 0, hcoeff, by rw [← hd]; exact hdC⟩

/-- 代数闭域上，常数 gcd ↔ 无公共零点。 -/
theorem pencilGcd_isConst_iff_noCommonRoot [IsAlgClosed K] {ι : Type*} [Fintype ι]
    (f : ι → K[X]) : PencilFamilyGcdIsConst f ↔ PencilNoCommonRoot f :=
  ⟨pencilNoCommonRoot_of_gcd_isConst, pencilGcd_isConst_of_noCommonRoot⟩


/-! ## 最大子式族与谱条件 -/

/-- 铅笔多项式矩阵 `λH - H_A`。 -/
noncomputable def pencilMatrix {q k : ℕ} (H HA : Matrix (Fin q) (Fin k) K) :
    Matrix (Fin q) (Fin k) K[X] :=
  fun i j => Polynomial.X * Polynomial.C (H i j) - Polynomial.C (HA i j)

/-- 铅笔在 `λ` 处求值回到 `λH - H_A`。 -/
lemma eval_pencilMatrix {q k : ℕ} (H HA : Matrix (Fin q) (Fin k) K) (lam : K) :
    (pencilMatrix H HA).map (Polynomial.eval lam) = lam • H - HA := by
  ext i j
  simp [pencilMatrix, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C]
  ring

/-- 最大 `ω×ω` 子式的索引：行嵌入与列嵌入。 -/
abbrev MinorIndex (q k ω : ℕ) := (Fin ω → Fin q) × (Fin ω → Fin k)

/-- 铅笔的最大 `ω×ω` 子式族。 -/
noncomputable def pencilMinorFamily {q k : ℕ} (ω : ℕ) (H HA : Matrix (Fin q) (Fin k) K) :
    MinorIndex q k ω → K[X] :=
  fun e => maximalMinor (pencilMatrix H HA) e.1 e.2

/-- 由 `H_A = F H` 得 `rank (λH - H_A) ≤ rank H`。 -/
lemma rank_pencil_le {q k : ℕ} (H HA : Matrix (Fin q) (Fin k) K)
    (F : Matrix (Fin q) (Fin q) K) (hF : HA = F * H) (lam : K) :
    (lam • H - HA).rank ≤ H.rank := by
  subst hF
  have h : lam • H - F * H = (lam • (1 : Matrix (Fin q) (Fin q) K) - F) * H := by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
  rw [h]
  exact Matrix.rank_mul_le_right _ _

/-- **Claim 5（无公共零点形式）**：在 `(5a)` 与 `rank H = ω` 下，
谱条件等价于全部 `ω` 阶子式没有公共零点。 -/
theorem spectral_iff_noCommonRoot_minors {q k ω : ℕ}
    (H HA : Matrix (Fin q) (Fin k) K) (hω : H.rank = ω)
    (hfac : ∃ F : Matrix (Fin q) (Fin q) K, HA = F * H) :
    SpectralCondition H HA ↔ PencilNoCommonRoot (pencilMinorFamily ω H HA) := by
  constructor
  · intro h lam
    have hrank : (lam • H - HA).rank = ω := by
      rw [← hω]
      exact h lam
    obtain ⟨F, hF⟩ := hfac
    have hle : (lam • H - HA).rank ≤ ω := by
      simpa [hω] using rank_pencil_le H HA F hF lam
    obtain ⟨ρ, κ, hdet⟩ :=
      (rank_eq_iff_exists_det_submatrix_ne_zero (M := lam • H - HA) hle).mp hrank
    refine ⟨(ρ, κ), ?_⟩
    rw [pencilMinorFamily, eval_maximalMinor, eval_pencilMatrix]
    exact hdet
  · intro h lam
    obtain ⟨F, hF⟩ := hfac
    have hle : (lam • H - HA).rank ≤ ω := by
      simpa [hω] using rank_pencil_le H HA F hF lam
    rw [hω]
    rw [rank_eq_iff_exists_det_submatrix_ne_zero (M := lam • H - HA) hle]
    rcases h lam with ⟨⟨ρ, κ⟩, hdet⟩
    refine ⟨ρ, κ, ?_⟩
    rw [pencilMinorFamily, eval_maximalMinor, eval_pencilMatrix] at hdet
    exact hdet

/-- **Claim 5 / Corollary 3（gcd 形式）**：代数闭域上，
谱条件等价于全部 `ω` 阶子式的 gcd 为非零常数。 -/
theorem claim5_gcd_criterion [IsAlgClosed K] {q k ω : ℕ}
    (H HA : Matrix (Fin q) (Fin k) K) (hω : H.rank = ω)
    (hfac : ∃ F : Matrix (Fin q) (Fin q) K, HA = F * H) :
    SpectralCondition H HA ↔ PencilFamilyGcdIsConst (pencilMinorFamily ω H HA) :=
  (spectral_iff_noCommonRoot_minors H HA hω hfac).trans
    (pencilGcd_isConst_iff_noCommonRoot (pencilMinorFamily ω H HA)).symm

end Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion
