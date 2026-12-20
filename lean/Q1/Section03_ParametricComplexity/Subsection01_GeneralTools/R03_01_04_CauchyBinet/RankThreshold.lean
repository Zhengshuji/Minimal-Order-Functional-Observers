import Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.R03_01_04_CauchyBinet.Interface
import Q1.Tools.MinorRank
import Q1.Tools.BasisExtraction

open Matrix Polynomial
open scoped BigOperators

namespace Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.CauchyBinet

open Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.CauchyBinet.GramKernel
open Q1.Section02_FeasibilityCertificates.Subsection03_Certificates.ZeroFreeRows

/-- A matrix of rank at least `ω` has a nonzero `ω × ω` minor with injective
row and column embeddings. -/
theorem exists_injective_minor_of_rank_ge {q l ω : ℕ}
    (A : Matrix (Fin q) (Fin l) ℝ) (h : ω ≤ A.rank) :
    ∃ (ρ : Fin ω → Fin q) (κ : Fin ω → Fin l),
      Function.Injective ρ ∧ Function.Injective κ ∧
        (A.submatrix ρ κ).det ≠ 0 := by
  classical
  let r := A.rank
  have hfin : Module.finrank ℝ (Submodule.span ℝ (Set.range A.col)) = r := by
    rw [← Matrix.rank_eq_finrank_span_cols]
  obtain ⟨κr, hκrInj, hκrLI⟩ :=
    exists_injective_linearIndependent (v := A.col) hfin
  let κ : Fin ω → Fin l := fun j => κr (Fin.castLE h j)
  have hκInj : Function.Injective κ :=
    hκrInj.comp (Fin.castLE_injective h)
  have hκLI : LinearIndependent ℝ (A.col ∘ κ) :=
    hκrLI.comp (Fin.castLE h) (Fin.castLE_injective h)
  let B : Matrix (Fin q) (Fin ω) ℝ := A.submatrix id κ
  have hBcol : B.col = A.col ∘ κ := rfl
  have hBrank : B.rank = ω := by
    rw [Matrix.rank_eq_finrank_span_cols, hBcol]
    simpa using finrank_span_eq_card hκLI
  obtain ⟨ρ, κ', hρInj, hκ'Inj, hdet⟩ :=
    exists_det_submatrix_ne_zero_of_rank B hBrank
  refine ⟨ρ, κ ∘ κ', hρInj, hκInj.comp hκ'Inj, ?_⟩
  simpa [B, Matrix.submatrix_submatrix, Function.comp_def] using hdet

/-- The image of an injective map `Fin ω → Fin q`, as an `ω`-element subset. -/
noncomputable def imagePowerset {q ω : ℕ} (ρ : Fin ω → Fin q)
    (hρ : Function.Injective ρ) : Set.powersetCard (Fin q) ω :=
  ⟨Finset.univ.image ρ, by
    rw [Set.powersetCard.mem_iff, Finset.card_image_of_injective Finset.univ hρ,
      Finset.card_univ]
    simp⟩

/-- The equivalence between `Fin ω` and the image of an injective map. -/
noncomputable def imageEquiv {q ω : ℕ} (ρ : Fin ω → Fin q)
    (hρ : Function.Injective ρ) :
    Fin ω ≃ ↥((imagePowerset ρ hρ : Finset (Fin q))) := by
  refine Equiv.ofBijective (fun i => ⟨ρ i, ?_⟩) ?_
  · simp [imagePowerset]
  · refine ⟨fun i j h => hρ (Subtype.ext_iff.mp h), ?_⟩
    rintro ⟨x, hx⟩
    obtain ⟨i, hi⟩ := Finset.mem_image.mp hx
    exact ⟨i, Subtype.ext hi.2⟩

/-- The permutation reordering an injective map into the increasing enumeration of
its image. -/
noncomputable def permPowerset {q ω : ℕ} (ρ : Fin ω → Fin q)
    (hρ : Function.Injective ρ) : Equiv.Perm (Fin ω) :=
  (imageEquiv ρ hρ).trans
    (Finset.orderIsoOfFin (imagePowerset ρ hρ : Finset (Fin q))
      (Set.powersetCard.card_eq (imagePowerset ρ hρ))).symm.toEquiv

theorem rowEmb_permPowerset {q ω : ℕ} (ρ : Fin ω → Fin q)
    (hρ : Function.Injective ρ) (i : Fin ω) :
    rowEmb (imagePowerset ρ hρ) (permPowerset ρ hρ i) = ρ i := by
  rw [rowEmb, ← Finset.coe_orderIsoOfFin_apply]
  have h : (Finset.orderIsoOfFin (imagePowerset ρ hρ : Finset (Fin q))
      (Set.powersetCard.card_eq (imagePowerset ρ hρ))) (permPowerset ρ hρ i) =
      imageEquiv ρ hρ i := by
    unfold permPowerset
    rw [Equiv.trans_apply]
    exact OrderIso.apply_symm_apply _ _
  rw [h]
  rfl

theorem colEmb_permPowerset {l ω : ℕ} (κ : Fin ω → Fin l)
    (hκ : Function.Injective κ) (j : Fin ω) :
    colEmb (imagePowerset κ hκ) (permPowerset κ hκ j) = κ j := by
  rw [colEmb, ← Finset.coe_orderIsoOfFin_apply]
  have h : (Finset.orderIsoOfFin (imagePowerset κ hκ : Finset (Fin l))
      (Set.powersetCard.card_eq (imagePowerset κ hκ))) (permPowerset κ hκ j) =
      imageEquiv κ hκ j := by
    unfold permPowerset
    rw [Equiv.trans_apply]
    exact OrderIso.apply_symm_apply _ _
  rw [h]
  rfl

/-- Determinant under simultaneous row/column permutations. -/
theorem det_submatrix_perm {R : Type*} [CommRing R] {ω : ℕ}
    (σ τ : Equiv.Perm (Fin ω)) (M : Matrix (Fin ω) (Fin ω) R) :
    (M.submatrix σ τ).det =
      (Equiv.Perm.sign σ : R) * (Equiv.Perm.sign τ : R) * M.det := by
  have h : M.submatrix σ τ = (M.submatrix σ id).submatrix id τ := by
    rw [Matrix.submatrix_submatrix]
    rfl
  rw [h, Matrix.det_permute', Matrix.det_permute]
  ring

/-- Any injective nonzero minor yields a nonzero minor indexed by increasing
enumerations of the row and column images. -/
theorem exists_canonical_minor_of_injective_minor {q l ω : ℕ}
    (A : Matrix (Fin q) (Fin l) ℝ)
    (ρ : Fin ω → Fin q) (hρ : Function.Injective ρ)
    (κ : Fin ω → Fin l) (hκ : Function.Injective κ)
    (hdet : (A.submatrix ρ κ).det ≠ 0) :
    (A.submatrix (rowEmb (imagePowerset ρ hρ))
      (colEmb (imagePowerset κ hκ))).det ≠ 0 := by
  let σ : Equiv.Perm (Fin ω) := permPowerset ρ hρ
  let τ : Equiv.Perm (Fin ω) := permPowerset κ hκ
  have hsub : A.submatrix ρ κ =
      (A.submatrix (rowEmb (imagePowerset ρ hρ))
        (colEmb (imagePowerset κ hκ))).submatrix σ τ := by
    ext i j
    show A (ρ i) (κ j) = A (rowEmb (imagePowerset ρ hρ) (σ i))
      (colEmb (imagePowerset κ hκ) (τ j))
    rw [rowEmb_permPowerset ρ hρ i, colEmb_permPowerset κ hκ j]
  intro hzero
  have hleft : (A.submatrix ρ κ).det = 0 := by
    rw [hsub, det_submatrix_perm σ τ, hzero, mul_zero]
  exact hdet hleft

/-- A nonzero canonical `ω × ω` minor forces rank at least `ω`. -/
theorem rank_ge_of_canonical_minor {q l ω : ℕ}
    (A : Matrix (Fin q) (Fin l) ℝ)
    (I : Set.powersetCard (Fin q) ω) (J : Set.powersetCard (Fin l) ω)
    (h : (A.submatrix (rowEmb I) (colEmb J)).det ≠ 0) : ω ≤ A.rank :=
  rank_le_of_det_maximalMinor_ne_zero A (rowEmb I) (colEmb J) h

/-- On a constant real matrix, the Gram-kernel squared-minor sum is positive
exactly at rank threshold `ω`. -/
theorem minorSquareSum_rankThreshold {q l : ℕ} (ω : ℕ)
    (A : Matrix (Fin q) (Fin l) ℝ) :
    0 < GramKernel ω (A.map Polynomial.C) 0 0 ↔ ω ≤ A.rank := by
  classical
  set K : ℝ := GramKernel ω (A.map Polynomial.C) 0 0 with hK
  have hsq : K = ∑ I : Set.powersetCard (Fin q) ω,
      ∑ J : Set.powersetCard (Fin l) ω,
        ((Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.CauchyBinet.GramKernel.maximalMinor
            (A.map Polynomial.C) (rowEmb I) (colEmb J)).eval 0) ^ 2 := by
    rw [hK]
    simpa [GramKernel] using gramKernelEval_self_eq_sum_sq ω (A.map Polynomial.C) 0
  have hnonneg : 0 ≤ K := by
    rw [hsq]
    exact Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun J _ => sq_nonneg _
  have heval : ∀ (I : Set.powersetCard (Fin q) ω)
      (J : Set.powersetCard (Fin l) ω),
      (Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.CauchyBinet.GramKernel.maximalMinor
          (A.map Polynomial.C) (rowEmb I) (colEmb J)).eval 0 =
        (A.submatrix (rowEmb I) (colEmb J)).det := by
    intro I J
    rw [Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.CauchyBinet.GramKernel.eval_maximalMinor]
    have h : (A.map Polynomial.C).map (Polynomial.eval 0) = A := by
      ext i j
      simp
    rw [h]
  have hzero : K = 0 ↔ ∀ (I : Set.powersetCard (Fin q) ω)
      (J : Set.powersetCard (Fin l) ω),
        (A.submatrix (rowEmb I) (colEmb J)).det = 0 := by
    rw [hK]
    rw [show GramKernel ω (A.map Polynomial.C) 0 0 =
        Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.CauchyBinet.GramKernel.gramKernelEval
          ω (A.map Polynomial.C) 0 0 from rfl]
    rw [Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.CauchyBinet.GramKernel.gramKernelEval_self_eq_zero_iff]
    constructor
    · intro h I J
      have h' := h I J
      rwa [heval I J] at h'
    · intro h I J
      rw [heval I J]
      exact h I J
  have hzeroRank : K = 0 ↔ ¬ ω ≤ A.rank := by
    rw [hzero]
    constructor
    · intro h hrank
      obtain ⟨ρ, κ, hρ, hκ, hdet⟩ := exists_injective_minor_of_rank_ge A hrank
      exact (exists_canonical_minor_of_injective_minor A ρ hρ κ hκ hdet)
        (h _ _)
    · intro hnot I J
      by_contra hne
      exact hnot (rank_ge_of_canonical_minor A I J hne)
  constructor
  · intro hpos
    by_contra hnot
    have hK0 : K = 0 := hzeroRank.mpr hnot
    have hpos0 : K = 0 := by
      rw [hK0]
    linarith
  · intro hrank
    have hne : K ≠ 0 := by
      intro hK0
      exact (hzeroRank.mp hK0) hrank
    exact lt_of_le_of_ne hnonneg (Ne.symm hne)

end Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.CauchyBinet
