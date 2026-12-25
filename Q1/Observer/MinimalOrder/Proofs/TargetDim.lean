import Architect
import Q1.Observer.MinimalOrder.Statements
import Q1.Observer.Subspace.Proofs.MaxFeasible
import Q1.Observer.MinimalOrder.Proofs.UpperBound
import Q1.Observer.MinimalOrder.Proofs.Threshold
import Q1.ControlTheory.Observability.Maximal
import Q1.LinearAlgebra.ComplexificationPair

/-!
# 02.04.01 最大目标维数的饱和阈值

先把 `W_max` 写成可观测块矩阵在公共行对映射下的像，再从复化/可行子空间
的包含关系恢复自然数阈值 `m` 的可行性。
-/

namespace Q1.Observer.MinimalOrder

open Module Matrix
open Q1.LinearAlgebra.RowPair
open Q1.LinearAlgebra.RowCore
open Q1.LinearAlgebra.Compression
open Q1.Observer.Model
open Q1.Observer.Subspace
open Q1.ControlTheory.Observability

/-- 最大候选行对空间等于可观测块矩阵直接生成的压缩行对空间。 -/
theorem maxFeasiblePairSpace_eq_observabilityRowsPair {K : Type*} [Field K] {p n k : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin p) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K) :
    maxFeasiblePairSpace (K := K) A C N =
      pairRowSpace (observabilityRows A C * N) (observabilityRows A C * A * N) := by
  have hobs : Q1.ControlTheory.Observability.Maximal.matrixObservable A C =
      observableRowSpace A C := by
    rw [Q1.ControlTheory.Observability.Maximal.matrixObservable_eq_finite_rowSpan,
      observableRowSpace_eq_iSup]
  unfold maxFeasiblePairSpace Q1.ControlTheory.Observability.Maximal.matrixObservablePairs
  rw [hobs]
  have h := Q1.ControlTheory.Observability.Maximal.pairRowSpace_eq_observablePair_map
    (K := K) (observabilityRows A C) A N
  -- `rowSpace (observabilityRows A C) = observableRowSpace A C` is definitional.
  simpa [observableRowSpace, Matrix.mul_assoc] using h.symm

/-- 实最大候选空间复化后正是复矩阵的最大候选空间。 -/
theorem maxFeasiblePairSpace_complexify {p n k : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (N : Matrix (Fin n) (Fin k) ℝ) :
    maxFeasiblePairSpace (K := ℂ) (complexify A) (complexify C) (complexify N) =
      (Q1.LinearAlgebra.Complexification.complexifySubmodule
        (maxFeasiblePairSpace (K := ℝ) A C N)).map
        (Q1.LinearAlgebra.Complexification.rowPairComplexEquiv (ι := Fin k)).toLinearMap := by
  classical
  let Robs := observabilityRows A C
  let e := Q1.LinearAlgebra.Complexification.rowPairComplexEquiv (ι := Fin k)
  have hobs := Q1.Observer.Model.complexify_observabilityRows A C
  rw [maxFeasiblePairSpace_eq_observabilityRowsPair (K := ℂ) (complexify A) (complexify C)
        (complexify N),
    maxFeasiblePairSpace_eq_observabilityRowsPair (K := ℝ) A C N]
  rw [← hobs]
  have hH : complexify Robs * complexify N = complexify (Robs * N) :=
    (complexify_mul Robs N).symm
  have hA1 : complexify Robs * complexify A = complexify (Robs * A) :=
    (complexify_mul Robs A).symm
  have hHA : complexify Robs * complexify A * complexify N =
      complexify (Robs * A * N) := by
    rw [hA1, ← complexify_mul (Robs * A) N]
  rw [hH, hHA]
  exact (Q1.LinearAlgebra.Complexification.map_complexifySubmodule_pairRowSpace
    (q := Fin n × Fin p) (k := Fin k) (Robs * N) (Robs * A * N)).symm

/-- 实 `ValidRows` 实现出的压缩行对空间包含于实最大候选空间。 -/
theorem validRows_le_maxFeasible {n p r0 k r : ℕ} (D : SystemData n p r0)
    (N : Matrix (Fin n) (Fin k) ℝ)
    (hN : N.mulVecLin.range = (Matrix.fromRows (D.C * D.A) D.C).mulVecLin.ker)
    (R : Matrix (Fin r) (Fin n) ℝ) (hR : ValidRows D r R) :
    compressedPairSpace (Matrix.fromRows D.L0 R) N D.A ≤
      maxFeasiblePairSpace (K := ℝ) D.A D.C N := by
  classical
  let L := Matrix.fromRows D.L0 R
  let H := L * N
  let HA := L * D.A * N
  let Lc := complexify L
  let Ac := complexify D.A
  let Nc := complexify N
  let Hc := Lc * Nc
  let HAc := Lc * Ac * Nc
  let W := pairRowSpace H HA
  let Wc := pairRowSpace Hc HAc
  let e := Q1.LinearAlgebra.Complexification.rowPairComplexEquiv (ι := Fin k)
  have hcond := (validRows_iff_compressed_complex D N hN R).mp hR
  have hcond' : compressedAlgebraic Hc HAc ∧ compressedSpectral Hc HAc := by
    simpa [Hc, HAc, Lc, Ac, Nc, L] using hcond
  have hHc : Hc = complexify H := by
    change complexify L * complexify N = complexify (L * N)
    exact (complexify_mul L N).symm
  have hHAc : HAc = complexify HA := by
    change (complexify L * complexify D.A) * complexify N = complexify (L * D.A * N)
    rw [complexify_mul (L * D.A) N, complexify_mul L D.A]
  have hWc_eq : Wc = pairRowSpace (complexify H) (complexify HA) := by
    simp [Wc, hHc, hHAc]
  have hWc_map : Wc = (Q1.LinearAlgebra.Complexification.complexifySubmodule W).map
      e.toLinearMap := by
    rw [hWc_eq]
    exact (Q1.LinearAlgebra.Complexification.map_complexifySubmodule_pairRowSpace
      (q := Fin r0 ⊕ Fin r) (k := Fin k) H HA).symm
  have hfrom : Matrix.fromRows (complexify D.L0) (complexify R) = Lc := by
    simpa [L, Lc] using (complexify_fromRows D.L0 R).symm
  have hFeasC : FeasibleSubspace (K := ℂ) (complexify D.L0) (complexify N)
      (complexify D.A) Wc := by
    refine ⟨r, complexify R, ?_, ?_, ?_⟩
    · simpa [Wc, Hc, HAc, Lc, Ac, Nc, compressedPairSpace, hfrom] using rfl
    · simpa [hfrom, Hc, HAc, Lc, Ac, Nc] using hcond'.1
    · simpa [hfrom, Hc, HAc, Lc, Ac, Nc] using hcond'.2
  have hNc : Nc.mulVecLin.range =
      (Matrix.fromRows (complexify D.C * complexify D.A) (complexify D.C)).mulVecLin.ker :=
    Q1.Observer.Subspace.complexify_kernel_range D N hN
  have hleC : rowSpace (Lc * (Ac * Nc)) ≤ rowSpace (Lc * Nc) := by
    have h := (compressedAlgebraic_iff_rowSpace Hc HAc).mp hcond'.1
    simpa [Hc, HAc, Lc, Ac, Nc, Matrix.mul_assoc] using h
  have hspecC : ∀ lam : ℂ,
      (lam • (Lc * Nc) - Lc * (Ac * Nc)).rank = (Lc * Nc).rank := by
    intro lam
    have h := hcond'.2 lam
    simpa [Hc, HAc, Lc, Ac, Nc, pencil, Matrix.mul_assoc] using h
  have hmaxC := maximal_feasible_space (K := ℂ) (complexify D.A) (complexify D.C)
    (complexify N) hNc Lc hleC hspecC
  have hWc_le : Wc ≤ maxFeasiblePairSpace (K := ℂ)
      (complexify D.A) (complexify D.C) (complexify N) := by
    simpa [Wc, Hc, HAc, Matrix.mul_assoc] using hmaxC
  have hmax_eq := maxFeasiblePairSpace_complexify D.A D.C N
  rw [hWc_map, hmax_eq] at hWc_le
  have hsubC : Q1.LinearAlgebra.Complexification.complexifySubmodule W ≤
      Q1.LinearAlgebra.Complexification.complexifySubmodule
        (maxFeasiblePairSpace (K := ℝ) D.A D.C N) := by
    intro x hx
    have hxmap : e.toLinearMap x ∈
        (Q1.LinearAlgebra.Complexification.complexifySubmodule W).map e.toLinearMap :=
      ⟨x, hx, rfl⟩
    have hmem := hWc_le hxmap
    obtain ⟨y, hy, heq⟩ := Submodule.mem_map.mp hmem
    have hyx : y = x := e.injective heq
    simpa [hyx] using hy
  have hWle : W ≤ maxFeasiblePairSpace (K := ℝ) D.A D.C N := by
    intro x hx
    have hmem := hsubC (show
      ((x, (0 : (Fin k → ℝ) × (Fin k → ℝ))) :
        Q1.LinearAlgebra.Complexification ((Fin k → ℝ) × (Fin k → ℝ)))
        ∈ Q1.LinearAlgebra.Complexification.complexifySubmodule W from ⟨hx, W.zero_mem⟩)
    exact hmem.1
  simpa [W, H, HA, L, compressedPairSpace] using hWle

/-- 存在可行设计时，`tMin ≤ m = dim(W_max/W₀)`。 -/
theorem tMin_le_targetRelativeDimNat {n p r0 k : ℕ} (D : SystemData n p r0)
    (N : Matrix (Fin n) (Fin k) ℝ)
    (hN : N.mulVecLin.range = (Matrix.fromRows (D.C * D.A) D.C).mulVecLin.ker)
    (h : ∃ q, Feasible D q) :
    tMin D ≤ (targetRelativeDimNat D N h : WithTop ℕ) := by
  classical
  have hFeas : Feasible D (firstFeasible D h) := feasible_firstFeasible D h
  obtain ⟨R, hR⟩ := hFeas.2
  let L := Matrix.fromRows D.L0 R
  let H := L * N
  let HA := L * D.A * N
  let W := pairRowSpace H HA
  let W0 := fixedRowPairSpace (K := ℝ) D.L0 N D.A
  let Wmax := maxFeasiblePairSpace (K := ℝ) D.A D.C N
  have hWle : W ≤ Wmax := by
    have h := validRows_le_maxFeasible D N hN R hR
    simpa [W, Wmax, H, HA, L, compressedPairSpace] using h
  have hW0W : W0 ≤ W := by
    have h := (sandwich (K := ℝ) D.L0 R N D.A).1
    simpa [W0, W, H, HA, L, compressedPairSpace] using h
  have hW0Wmax : W0 ≤ Wmax := hW0W.trans hWle
  let t := relativeDimension (K := ℝ) W0 W
  have htle : t ≤ targetRelativeDimNat D N h := by
    have hfin0 : Module.finrank ℝ ↥W0 ≤ Module.finrank ℝ ↥W :=
      Submodule.finrank_mono hW0W
    have hfin1 : Module.finrank ℝ ↥W ≤ Module.finrank ℝ ↥Wmax :=
      Submodule.finrank_mono hWle
    change t ≤ relativeDimension (K := ℝ) W0 Wmax
    dsimp [t, relativeDimension]
    omega
  have htS : t ∈ {t : ℕ | ∃ (r : ℕ) (R : Matrix (Fin r) (Fin n) ℝ),
      ValidRows D r R ∧ relativeDimension (K := ℝ)
          (fixedRowPairSpace (K := ℝ) D.L0 N D.A)
          (compressedPairSpace (K := ℝ) (Matrix.fromRows D.L0 R) N D.A) = t} := by
    refine ⟨firstFeasible D h - r0, R, hR, ?_⟩
    rfl
  have hminle : minRelativeDim D N ≤ (t : WithTop ℕ) :=
    minOfNatSet_le ⟨t, htS⟩ htS
  rw [show tMin D = minRelativeDim D N from minFreeRows_eq_minRelativeDim D N hN]
  exact hminle.trans (by exact_mod_cast htle)

/-- 02.04.01 §3.3：`q₀ = r₀ + m` 处的饱和性。 -/
@[blueprint "minimal.saturationTarget"
  (title := /-- 02.04.01 §3.3 饱和阈值（m） -/)
  (statement := /-- 存在可行设计时，对 $q\ge r_0+m$ 有 $\mathrm{DEC}(r_0+m)\iff\mathrm{DEC}(q)$，其中 $m=\dim(W_{\max}/W_0)$。 -/)
  (proof := /-- 任意可行自由块的压缩空间都包含于 $W_{\max}$，故 tMin ≤ m；由阈值定理得到 r₀+m 可行，再由饱和性向上延伸。 -/)
  (hasProof := true) (latexEnv := "claim")]
theorem DEC_saturation_slot_targetDim {n p r0 k : ℕ}
    (D : SystemData n p r0) (N : Matrix (Fin n) (Fin k) ℝ)
    (hN : N.mulVecLin.range = (Matrix.fromRows (D.C * D.A) D.C).mulVecLin.ker)
    (h : ∃ q, Feasible D q) {q : ℕ}
    (hq : r0 + targetRelativeDimNat D N h ≤ q) :
    Feasible D (r0 + targetRelativeDimNat D N h) ↔ Feasible D q := by
  classical
  have hle : tMin D ≤ (targetRelativeDimNat D N h : WithTop ℕ) :=
    tMin_le_targetRelativeDimNat D N hN h
  have hDecM : Feasible D (r0 + targetRelativeDimNat D N h) :=
    (qMin_threshold D (targetRelativeDimNat D N h)).mpr hle
  constructor
  · intro _
    exact Q1.Observer.Search.DEC_saturation D hDecM.1 hDecM hq
  · intro _
    exact hDecM

example : DEC_saturation_slot_targetDim_statement := @DEC_saturation_slot_targetDim

end Q1.Observer.MinimalOrder
