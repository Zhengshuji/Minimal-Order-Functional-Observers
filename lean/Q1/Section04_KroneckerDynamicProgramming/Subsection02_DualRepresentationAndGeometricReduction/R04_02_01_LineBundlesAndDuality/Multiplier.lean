import Mathlib

set_option maxHeartbeats 2000000

/-!
# Multiplier representation in the dehomogenized section model

This file formalizes the finite-dimensional coefficient model of the section
spaces `S_d = H^0(O(d))` on `P^1`.  A section of `O(d)` is represented by its
`d + 1` coefficients with respect to `X^d, X^{d-1}, ..., Y^d`; in the affine
coordinate `t = X / Y` this is a polynomial of degree at most `d`.  The maps
`appendZero` and `mulX` are multiplication by `Y` and `X` respectively.

The main result is the multiplier representation of 04.02.01 Proposition 3.10:
a pair of compatible maps between consecutive section spaces is multiplication
by a unique section of the difference bundle.
-/

namespace Q1.Section04_KroneckerDynamicProgramming.Subsection02_DualRepresentationAndGeometricReduction.LineBundlesAndDuality

open Module

variable {K : Type*} [Field K]

/-- Dehomogenized coefficient model for `d`-forms in two homogeneous
variables. -/
abbrev homogeneousPoly (d : ℕ) : Type _ := Fin (d + 1) → K

/-- The section space `S_d` in the dehomogenized model. -/
abbrev S (d : ℕ) : Type _ := homogeneousPoly (K := K) d

/-- Shifted section space `S_{d-1}`, represented by `d` coefficients; this is
the zero space when `d = 0`. -/
abbrev Sprev (d : ℕ) : Type _ := Fin d → K

theorem finrank_homogeneousPoly (d : ℕ) :
    finrank K (homogeneousPoly (K := K) d) = d + 1 := by
  simp [homogeneousPoly]

/-- Multiplication by `Y` (the affine identity) from `S_{d-1}` to `S_d`. -/
noncomputable def appendZero (d : ℕ) : (Fin d → K) →ₗ[K] (Fin (d + 1) → K) where
  toFun v i := if h : i.val < d then v ⟨i.val, h⟩ else 0
  map_add' v w := by
    ext i
    by_cases h : i.val < d <;> simp [h]
  map_smul' c v := by
    ext i
    by_cases h : i.val < d <;> simp [h]

/-- Multiplication by `X` (the affine coordinate `t`) from `S_{d-1}` to `S_d`. -/
noncomputable def mulX (d : ℕ) : (Fin d → K) →ₗ[K] (Fin (d + 1) → K) where
  toFun v := Fin.cases 0 v
  map_add' v w := by
    ext i
    induction i using Fin.cases with
    | zero => simp
    | succ j => simp
  map_smul' c v := by
    ext i
    induction i using Fin.cases with
    | zero => simp
    | succ j => simp

/-- Forget the top coefficient: `S_d → S_{d-1}`. -/
noncomputable def dropLast (d : ℕ) : (Fin (d + 1) → K) →ₗ[K] (Fin d → K) where
  toFun v i := v (Fin.castSucc i)
  map_add' v w := by ext i; rfl
  map_smul' c v := by ext i; rfl

@[simp] theorem appendZero_apply_castSucc (d : ℕ) (v : Fin d → K) (i : Fin d) :
    appendZero d v (Fin.castSucc i) = v i := by
  simp [appendZero]

@[simp] theorem appendZero_apply_last (d : ℕ) (v : Fin d → K) :
    appendZero d v (Fin.last d) = 0 := by
  simp [appendZero]

@[simp] theorem mulX_apply_zero (d : ℕ) (v : Fin d → K) :
    mulX d v 0 = 0 := by
  simp [mulX]

@[simp] theorem mulX_apply_succ (d : ℕ) (v : Fin d → K) (i : Fin d) :
    mulX d v (Fin.succ i) = v i := by
  simp [mulX, Fin.succ]

@[simp] theorem dropLast_apply (d : ℕ) (v : Fin (d + 1) → K) (i : Fin d) :
    dropLast d v i = v (Fin.castSucc i) := rfl

@[simp] theorem dropLast_appendZero (d : ℕ) (v : Fin d → K) :
    dropLast d (appendZero d v) = v := by
  ext i
  simp

theorem appendZero_injective (d : ℕ) :
    Function.Injective (appendZero (K := K) d) := by
  intro v w h
  have := congrArg (dropLast d) h
  simpa using this

@[simp] theorem appendZero_basis (d : ℕ) (j : Fin d) :
    appendZero d (Pi.single j (1 : K) : Fin d → K) =
      (Pi.single (Fin.castSucc j) (1 : K) : Fin (d + 1) → K) := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp [appendZero]
  · intro i'
    by_cases h : i' = j
    · subst h
      simp [appendZero]
    · have h' : Fin.castSucc i' ≠ Fin.castSucc j := by
        intro hh
        exact h (Fin.castSucc_injective d hh)
      simp [appendZero, h, h']

@[simp] theorem mulX_basis (d : ℕ) (j : Fin d) :
    mulX d (Pi.single j (1 : K) : Fin d → K) =
      (Pi.single (Fin.succ j) (1 : K) : Fin (d + 1) → K) := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp [mulX]
  · intro i'
    by_cases h : i' = j
    · subst h
      simp [mulX]
    · have h' : Fin.succ i' ≠ Fin.succ j := by
        intro hh
        exact h (Fin.succ_injective d hh)
      simp [mulX, h, h']

/-- The shifted coefficient vector of a section, truncated to degree `d`. -/
def shift (d : ℕ) (f : Fin (d + 1) → K) (j : ℕ) : Fin (d + 1) → K :=
  fun k => if h : j ≤ k.val then f ⟨k.val - j, by omega⟩ else 0

@[simp] theorem shift_zero (d : ℕ) (f : Fin (d + 1) → K) :
    shift d f 0 = f := by
  ext k
  simp [shift]

@[simp] theorem shift_of_zero (d j : ℕ) :
    shift d (0 : Fin (d + 1) → K) j = 0 := by
  ext k
  simp [shift]

theorem shift_last (d : ℕ) (f : Fin (d + 1) → K) {j : ℕ} (hj : j ≤ d) :
    shift d f j (Fin.last d) = f ⟨d - j, by omega⟩ := by
  simp [shift, Fin.last, hj]

/-- Truncated multiplication by a coefficient vector of `S_d`, from `S_a` to
`S_d`. -/
noncomputable def mulTrunc (a d : ℕ) (f : Fin (d + 1) → K) :
    (Fin (a + 1) → K) →ₗ[K] (Fin (d + 1) → K) :=
  (Pi.basisFun K (Fin (a + 1))).constr K (fun j =>
    shift d f j.val)

@[simp] theorem mulTrunc_basis (a d : ℕ) (f : Fin (d + 1) → K)
    (j : Fin (a + 1)) :
    mulTrunc a d f (Pi.single j 1) = shift d f j.val := by
  rw [← Pi.basisFun_apply]
  simp [mulTrunc]

/-- Truncated multiplication by `f` from `S_{a-1}` to `S_{d-1}`. -/
noncomputable def mulTruncPrev (a d : ℕ) (f : Fin (d + 1) → K) :
    (Fin a → K) →ₗ[K] (Fin d → K) :=
  (Pi.basisFun K (Fin a)).constr K (fun j =>
    fun k : Fin d => if h : j.val ≤ k.val then
      f ⟨k.val - j.val, by omega⟩ else 0)

@[simp] theorem mulTruncPrev_basis (a d : ℕ) (f : Fin (d + 1) → K)
    (j : Fin a) :
    mulTruncPrev a d f (Pi.single j 1) =
      fun k : Fin d => if h : j.val ≤ k.val then
        f ⟨k.val - j.val, by omega⟩ else 0 := by
  rw [← Pi.basisFun_apply]
  simp [mulTruncPrev]

/-- Extend a section of `S_{d-a}` by zero coefficients up to degree `d`. -/
def extendF (a d : ℕ) (f : Fin (d - a + 1) → K) : Fin (d + 1) → K :=
  fun k => if h : k.val ≤ d - a then
    f ⟨k.val, Nat.lt_succ_of_le h⟩ else 0

/-- Multiplication by a section `f ∈ S_{d-a}` from `S_a` to `S_d`. -/
noncomputable def sectionMul (a d : ℕ) (f : Fin (d - a + 1) → K) :
    (Fin (a + 1) → K) →ₗ[K] (Fin (d + 1) → K) :=
  mulTrunc a d (extendF a d f)

/-- Multiplication by a section `f ∈ S_{d-a}` from `S_{a-1}` to `S_{d-1}`. -/
noncomputable def sectionMulPrev (a d : ℕ) (f : Fin (d - a + 1) → K) :
    (Fin a → K) →ₗ[K] (Fin d → K) :=
  mulTruncPrev a d (extendF a d f)

@[simp] theorem sectionMul_basis (a d : ℕ) (f : Fin (d - a + 1) → K)
    (j : Fin (a + 1)) :
    sectionMul a d f (Pi.single j 1) =
      shift d (extendF a d f) j.val := by
  simp [sectionMul]

@[simp] theorem sectionMulPrev_basis (a d : ℕ) (f : Fin (d - a + 1) → K)
    (j : Fin a) :
    sectionMulPrev a d f (Pi.single j 1) =
      fun k : Fin d => if h : j.val ≤ k.val then
        extendF a d f ⟨k.val - j.val, by omega⟩ else 0 := by
  simp [sectionMulPrev]

theorem mulX_dropLast_shift (d j : ℕ) (f : Fin (d + 1) → K) :
    mulX d (dropLast d (shift d f j)) = shift d f (j + 1) := by
  ext k
  refine Fin.cases ?_ ?_ k
  · simp [mulX, shift]
  · intro i
    by_cases h : j ≤ i.val
    · have h' : j + 1 ≤ i.val + 1 := by omega
      simp [mulX_apply_succ, dropLast_apply, shift, h, h', Fin.val_succ]
    · have h' : ¬ j + 1 ≤ i.val + 1 := by omega
      simp [mulX_apply_succ, dropLast_apply, shift, h, h', Fin.val_succ]

/-- The basis action of a compatible pair of maps is determined by the image of
the constant section. -/
private theorem multiplier_shift {a d : ℕ}
    (T0 : (Fin (a + 1) → K) →ₗ[K] (Fin (d + 1) → K))
    (T1 : (Fin a → K) →ₗ[K] (Fin d → K))
    (hX : ∀ u : Fin a → K, T0 (mulX a u) = mulX d (T1 u))
    (hY : ∀ u : Fin a → K, T0 (appendZero a u) = appendZero d (T1 u)) :
    ∀ j : Fin (a + 1),
      T0 (Pi.basisFun K (Fin (a + 1)) j) =
        shift d (T0 (Pi.basisFun K (Fin (a + 1)) 0)) j.val := by
  intro j
  let ffull : Fin (d + 1) → K := T0 (Pi.basisFun K (Fin (a + 1)) 0)
  induction j using Fin.induction with
  | zero =>
      simp [ffull]
  | succ i ih =>
      let u : Fin a → K := Pi.basisFun K (Fin a) i
      have hYb : appendZero a u = Pi.basisFun K (Fin (a + 1)) (Fin.castSucc i) := by
        simpa [u] using appendZero_basis a i
      have hXb : mulX a u = Pi.basisFun K (Fin (a + 1)) (Fin.succ i) := by
        simpa [u] using mulX_basis a i
      have hY' := hY u
      rw [hYb] at hY'
      have hT1u : T1 u = dropLast d (T0 (Pi.basisFun K (Fin (a + 1)) (Fin.castSucc i))) := by
        have hdrop := congrArg (dropLast d) hY'
        rw [dropLast_appendZero] at hdrop
        exact hdrop.symm
      rw [← hXb, hX, hT1u, ih]
      have := mulX_dropLast_shift d i.val ffull
      simpa [ffull, Fin.val_succ] using this

/-- The top coefficient vanishes for the first `a` basis elements. -/
private theorem multiplier_top_zero {a d : ℕ}
    (T0 : (Fin (a + 1) → K) →ₗ[K] (Fin (d + 1) → K))
    (T1 : (Fin a → K) →ₗ[K] (Fin d → K))
    (hX : ∀ u : Fin a → K, T0 (mulX a u) = mulX d (T1 u))
    (hY : ∀ u : Fin a → K, T0 (appendZero a u) = appendZero d (T1 u))
    (j : Fin a) :
    shift d (T0 (Pi.basisFun K (Fin (a + 1)) 0)) j.val (Fin.last d) = 0 := by
  let ffull : Fin (d + 1) → K := T0 (Pi.basisFun K (Fin (a + 1)) 0)
  have hmain := multiplier_shift T0 T1 hX hY (Fin.castSucc j)
  have hYj : T0 (Pi.basisFun K (Fin (a + 1)) (Fin.castSucc j)) =
      appendZero d (T1 (Pi.basisFun K (Fin a) j)) := by
    simpa [appendZero_basis] using hY (Pi.basisFun K (Fin a) j)
  have hEq : shift d ffull j.val = appendZero d (T1 (Pi.basisFun K (Fin a) j)) := by
    exact hmain.symm.trans hYj
  have := congrFun hEq (Fin.last d)
  simpa [ffull, appendZero] using this

/-- For `d < a`, compatibility forces the image of the constant section to
vanish. -/
private theorem multiplier_ffull_zero {a d : ℕ} (hlt : d < a)
    (T0 : (Fin (a + 1) → K) →ₗ[K] (Fin (d + 1) → K))
    (T1 : (Fin a → K) →ₗ[K] (Fin d → K))
    (hX : ∀ u : Fin a → K, T0 (mulX a u) = mulX d (T1 u))
    (hY : ∀ u : Fin a → K, T0 (appendZero a u) = appendZero d (T1 u)) :
    T0 (Pi.basisFun K (Fin (a + 1)) 0) = 0 := by
  let ffull : Fin (d + 1) → K := T0 (Pi.basisFun K (Fin (a + 1)) 0)
  have hzero : ∀ k : Fin (d + 1), ffull k = 0 := by
    intro k
    let j : Fin a := ⟨d - k.val, by
      have hk : k.val ≤ d := Nat.le_of_lt_succ k.isLt
      omega⟩
    have htop := multiplier_top_zero T0 T1 hX hY j
    have hk : k.val ≤ d := Nat.le_of_lt_succ k.isLt
    have hsub : d - j.val = k.val := by
      dsimp [j]
      exact Nat.sub_sub_self hk
    have htop' : ffull ⟨d - j.val, by omega⟩ = 0 := by
      simpa [ffull, shift_last, j, hlt.le] using htop
    simpa [hsub, ffull] using htop'
  ext k
  simpa [ffull] using hzero k

/-- For `a ≤ d`, the image of the constant section is supported up to degree
`d - a`. -/
private theorem multiplier_ffull_support {a d : ℕ} (hda : a ≤ d)
    (T0 : (Fin (a + 1) → K) →ₗ[K] (Fin (d + 1) → K))
    (T1 : (Fin a → K) →ₗ[K] (Fin d → K))
    (hX : ∀ u : Fin a → K, T0 (mulX a u) = mulX d (T1 u))
    (hY : ∀ u : Fin a → K, T0 (appendZero a u) = appendZero d (T1 u)) :
    ∀ k : Fin (d + 1), d - a < k.val →
      T0 (Pi.basisFun K (Fin (a + 1)) 0) k = 0 := by
  intro k hk
  let ffull : Fin (d + 1) → K := T0 (Pi.basisFun K (Fin (a + 1)) 0)
  let j : Fin a := ⟨d - k.val, by
    have hk' : k.val ≤ d := Nat.le_of_lt_succ k.isLt
    omega⟩
  have htop := multiplier_top_zero T0 T1 hX hY j
  have hk' : k.val ≤ d := Nat.le_of_lt_succ k.isLt
  have hsub : d - j.val = k.val := by
    dsimp [j]
    exact Nat.sub_sub_self hk'
  have htop' : ffull ⟨d - j.val, by omega⟩ = 0 := by
    have hjle : j.val ≤ d := by
      dsimp [j]
      omega
    simpa [ffull, shift_last, hjle] using htop
  simpa [hsub, ffull] using htop'

theorem multiplier_unique {a d : ℕ} (hda : a ≤ d)
    {f g : Fin (d - a + 1) → K}
    (h : sectionMul a d f = sectionMul a d g) : f = g := by
  have h0 : extendF a d f = extendF a d g := by
    have := congrArg (fun T : (Fin (a + 1) → K) →ₗ[K] (Fin (d + 1) → K) =>
      T (Pi.basisFun K (Fin (a + 1)) 0)) h
    simpa [sectionMul, shift_zero] using this
  ext k
  have hk := congrFun h0 ⟨k.val, by omega⟩
  simpa [extendF, Nat.le_of_lt_succ k.isLt] using hk

/-- Proposition 3.10: compatible maps are multiplication by a unique section. -/
theorem multiplier_of_compatible {a d : ℕ} (hda : a ≤ d)
    (T0 : (Fin (a + 1) → K) →ₗ[K] (Fin (d + 1) → K))
    (T1 : (Fin a → K) →ₗ[K] (Fin d → K))
    (hX : ∀ u : Fin a → K, T0 (mulX a u) = mulX d (T1 u))
    (hY : ∀ u : Fin a → K, T0 (appendZero a u) = appendZero d (T1 u)) :
    ∃! f : Fin (d - a + 1) → K,
      T0 = sectionMul a d f ∧ T1 = sectionMulPrev a d f := by
  let ffull : Fin (d + 1) → K := T0 (Pi.basisFun K (Fin (a + 1)) 0)
  let f : Fin (d - a + 1) → K := fun k => ffull ⟨k.val, by omega⟩
  have hsupp := multiplier_ffull_support hda T0 T1 hX hY
  have hext : extendF a d f = ffull := by
    ext k
    by_cases hk : k.val ≤ d - a
    · simp [extendF, f, hk]
    · have hk' : d - a < k.val := lt_of_not_ge hk
      have hzero := hsupp k hk'
      have hzero' : T0 (Pi.single (0 : Fin (a + 1)) (1 : K) : Fin (a + 1) → K) k = 0 := by
        simpa [ffull] using hzero
      simp [extendF, hk, ffull, hzero']
  have hmain := multiplier_shift T0 T1 hX hY
  have hf_single : ffull = T0 (Pi.single (0 : Fin (a + 1)) (1 : K) : Fin (a + 1) → K) := by
    simp [ffull]
  have hT0 : T0 = sectionMul a d f := by
    apply (Pi.basisFun K (Fin (a + 1))).ext
    intro j
    rw [hmain j]
    simp only [Pi.basisFun_apply]
    rw [sectionMul_basis, hext, hf_single]
  have hT1 : T1 = sectionMulPrev a d f := by
    apply (Pi.basisFun K (Fin a)).ext
    intro j
    rw [Pi.basisFun_apply]
    have hYj : T0 (appendZero a (Pi.single j (1 : K) : Fin a → K)) =
        appendZero d (T1 (Pi.single j (1 : K) : Fin a → K)) :=
      hY (Pi.single j (1 : K) : Fin a → K)
    rw [hT0, appendZero_basis] at hYj
    have hdrop := congrArg (dropLast d) hYj
    rw [dropLast_appendZero, sectionMul_basis, hext] at hdrop
    rw [sectionMulPrev_basis, hext]
    rw [← hdrop]
    ext k
    rfl
  refine ⟨f, ⟨hT0, hT1⟩, ?_⟩
  intro g hg
  have hfg : sectionMul a d f = sectionMul a d g := hT0.symm.trans hg.1
  exact (multiplier_unique (a := a) (d := d) (f := f) (g := g) hda hfg).symm

/-- If `d < a`, there is no nonzero multiplier and both maps vanish. -/
theorem compatible_maps_zero_of_degree_lt {a d : ℕ} (hlt : d < a)
    (T0 : (Fin (a + 1) → K) →ₗ[K] (Fin (d + 1) → K))
    (T1 : (Fin a → K) →ₗ[K] (Fin d → K))
    (hX : ∀ u : Fin a → K, T0 (mulX a u) = mulX d (T1 u))
    (hY : ∀ u : Fin a → K, T0 (appendZero a u) = appendZero d (T1 u)) :
    T0 = 0 ∧ T1 = 0 := by
  have hffull := multiplier_ffull_zero hlt T0 T1 hX hY
  have hmain := multiplier_shift T0 T1 hX hY
  have hT0 : T0 = 0 := by
    apply (Pi.basisFun K (Fin (a + 1))).ext
    intro j
    have hj := hmain j
    have hff : T0 (Pi.basisFun K (Fin (a + 1)) 0) = 0 := hffull
    have hff' : T0 (Pi.single (0 : Fin (a + 1)) (1 : K) : Fin (a + 1) → K) = 0 := by
      simpa [Pi.basisFun_apply] using hff
    simpa [hff', shift] using hj
  have hT1 : T1 = 0 := by
    apply (Pi.basisFun K (Fin a)).ext
    intro j
    let u : Fin a → K := Pi.basisFun K (Fin a) j
    have hYj := hY u
    have hleft : T0 (appendZero a u) = 0 := by rw [hT0]; rfl
    have hzero : appendZero d (T1 u) = 0 := by
      simpa [hleft] using hYj.symm
    have : T1 u = 0 := by
      apply appendZero_injective d
      simpa using hzero
    simpa [u] using this
  exact ⟨hT0, hT1⟩

/-- Multiplication by a linear form `ℓ ∈ S_1` in the dehomogenized model. -/
noncomputable def mulLinearForm (d : ℕ) (ell : Fin 2 → K) :
    (Fin d → K) →ₗ[K] (Fin (d + 1) → K) :=
  ell 0 • mulX d + ell 1 • appendZero d

end Q1.Section04_KroneckerDynamicProgramming.Subsection02_DualRepresentationAndGeometricReduction.LineBundlesAndDuality
