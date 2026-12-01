import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
`Q1/Core/LinearAlgebra/RankIdentity.lean`

The rank identity of the compression step, in abstract and matrix form:

  finrank (range (f.prod g)) = finrank (range f) + finrank (map g (ker f)),

  rank [P; M] = rank P + rank (M * N),   for `N` whose columns span `ker P`.

This is the formal counterpart of `00.01.01` (结论 1) and the first reuse target
for `00.01.02`, `00.02.*` and the Paper I/II/V branches.  The hypothesis is
"span", not "basis": injectivity of `N` is not needed for the identity, so the
formal statement is slightly more general than the paper's wording.
-/

open Matrix

namespace Q1.Core.LinearAlgebra

variable {K : Type*} [Field K]

/-- `(α ⊕ β → K) ≃ₗ[K] (α → K) × (β → K)`, the index split behind `fromRows`. -/
noncomputable def sumArrowEquivProd (α β : Type*) :
    ((α ⊕ β) → K) ≃ₗ[K] ((α → K) × (β → K)) where
  toFun v := (fun a => v (Sum.inl a), fun b => v (Sum.inr b))
  invFun x := Sum.elim x.1 x.2
  left_inv v := by funext i; cases i <;> rfl
  right_inv x := by rcases x with ⟨u, v⟩; rfl
  map_add' u v := by apply Prod.ext <;> funext i <;> rfl
  map_smul' c v := by apply Prod.ext <;> funext i <;> rfl

/-- The restriction of `g` to `ker f`. -/
def restrictToKer {E F G : Type*} [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] [AddCommGroup G] [Module K G]
    (f : E →ₗ[K] F) (g : E →ₗ[K] G) : (LinearMap.ker f) →ₗ[K] G :=
  g.comp (LinearMap.ker f).subtype

/-- Its range is the image of `ker f` under `g`. -/
theorem range_restrictToKer {E F G : Type*} [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] [AddCommGroup G] [Module K G]
    (f : E →ₗ[K] F) (g : E →ₗ[K] G) :
    LinearMap.range (restrictToKer f g) = Submodule.map g (LinearMap.ker f) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(x : E), x.2, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩

/-- The kernel of the restriction is the intersection of the two kernels. -/
def kerRestrictEquiv {E F G : Type*} [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] [AddCommGroup G] [Module K G]
    (f : E →ₗ[K] F) (g : E →ₗ[K] G) :
    ↥(LinearMap.ker (restrictToKer f g)) ≃ₗ[K]
      ↥(LinearMap.ker f ⊓ LinearMap.ker g) where
  toFun x :=
    ⟨(x : E),
      ⟨(x : ↥(LinearMap.ker f)).2, by
        have hx : restrictToKer f g x = 0 := x.2
        simpa [restrictToKer] using hx⟩⟩
  invFun y :=
    ⟨⟨(y : E), y.2.1⟩, by
      have hy : g (y : E) = 0 := y.2.2
      simpa [restrictToKer] using hy⟩
  map_add' a b := by ext; rfl
  map_smul' c a := by ext; rfl
  left_inv x := by ext; rfl
  right_inv y := by ext; rfl

/-- Abstract form: `finrank (range (f.prod g)) = finrank (range f) + finrank (g (ker f))`. -/
theorem finrank_range_prod {E F G : Type*} [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] [AddCommGroup G] [Module K G]
    [FiniteDimensional K E] (f : E →ₗ[K] F) (g : E →ₗ[K] G) :
    Module.finrank K ↥(LinearMap.range (f.prod g)) =
      Module.finrank K ↥(LinearMap.range f) +
        Module.finrank K ↥(Submodule.map g (LinearMap.ker f)) := by
  have hker : LinearMap.ker (f.prod g) = LinearMap.ker f ⊓ LinearMap.ker g := by
    ext x
    simp [LinearMap.mem_ker, Submodule.mem_inf]
  have h1 : Module.finrank K E =
      Module.finrank K ↥(LinearMap.range (f.prod g)) +
        Module.finrank K ↥(LinearMap.ker f ⊓ LinearMap.ker g) := by
    rw [← hker]
    exact (LinearMap.finrank_range_add_finrank_ker (f := f.prod g)).symm
  have h2 : Module.finrank K E =
      Module.finrank K ↥(LinearMap.range f) + Module.finrank K ↥(LinearMap.ker f) :=
    (LinearMap.finrank_range_add_finrank_ker (f := f)).symm
  have h3 : Module.finrank K ↥(LinearMap.ker f) =
      Module.finrank K ↥(Submodule.map g (LinearMap.ker f)) +
        Module.finrank K ↥(LinearMap.ker f ⊓ LinearMap.ker g) := by
    rw [← range_restrictToKer f g, ← (kerRestrictEquiv f g).finrank_eq]
    exact (LinearMap.finrank_range_add_finrank_ker (f := restrictToKer f g)).symm
  omega

/-- Matrix form of the rank identity, with `g = M` and the image written as a finrank. -/
theorem rank_fromRows_add_map {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (P : Matrix m n K) (M : Matrix p n K) :
    (Matrix.fromRows P M).rank =
      P.rank + Module.finrank K ↥(Submodule.map M.mulVecLin P.mulVecLin.ker) := by
  classical
  let e := sumArrowEquivProd (K := K) m p
  have hpair :
      e.toLinearMap.comp (Matrix.fromRows P M).mulVecLin =
        P.mulVecLin.prod M.mulVecLin := by
    refine LinearMap.ext ?_
    intro v
    apply Prod.ext <;> funext i <;>
      simp [e, sumArrowEquivProd, Matrix.fromRows_apply_inl,
        Matrix.fromRows_apply_inr, Matrix.mulVec]
  have hrange :
      (P.mulVecLin.prod M.mulVecLin).range =
        Submodule.map e.toLinearMap (Matrix.fromRows P M).mulVecLin.range := by
    rw [← hpair, LinearMap.range_comp]
  calc (Matrix.fromRows P M).rank
      = Module.finrank K ↥(Matrix.fromRows P M).mulVecLin.range := rfl
    _ = Module.finrank K ↥(P.mulVecLin.prod M.mulVecLin).range := by
        rw [hrange, LinearEquiv.finrank_map_eq]
    _ = P.rank + Module.finrank K ↥(Submodule.map M.mulVecLin P.mulVecLin.ker) := by
        simpa [Matrix.rank] using finrank_range_prod P.mulVecLin M.mulVecLin

/-- If `N`'s columns span `ker P`, then `N.mulVecLin.range = ker P.mulVecLin`. -/
theorem range_mulVecLin_eq_ker_of_forall {m n r : Type*} [Fintype m] [Fintype n]
    [Fintype r] (P : Matrix m n K) (N : Matrix n r K)
    (hN : ∀ v : n → K, P.mulVec v = 0 ↔ ∃ w, N.mulVec w = v) :
    N.mulVecLin.range = P.mulVecLin.ker := by
  ext v
  simp only [LinearMap.mem_range, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  exact (hN v).symm

/-- **The rank identity**: for `N` whose columns span `ker P`,
`rank [P; M] = rank P + rank (M * N)`. -/
theorem rank_fromRows_eq_rank_add_rank_mul {m n p r : Type*}
    [Fintype m] [Fintype n] [Fintype p] [Fintype r]
    (P : Matrix m n K) (M : Matrix p n K) (N : Matrix n r K)
    (hN : N.mulVecLin.range = P.mulVecLin.ker) :
    (Matrix.fromRows P M).rank = P.rank + (M * N).rank := by
  classical
  rw [rank_fromRows_add_map]
  congr 1
  have hrange :
      (M * N).mulVecLin.range = Submodule.map M.mulVecLin P.mulVecLin.ker := by
    rw [Matrix.mulVecLin_mul, LinearMap.range_comp, hN]
  have hrank : (M * N).rank = Module.finrank K ↥((M * N).mulVecLin.range) := rfl
  rw [hrank, hrange]

end Q1.Core.LinearAlgebra
