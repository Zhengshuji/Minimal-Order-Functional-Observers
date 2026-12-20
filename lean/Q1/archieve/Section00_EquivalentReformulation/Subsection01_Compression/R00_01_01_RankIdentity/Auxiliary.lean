import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
`Q1/Section00_EquivalentReformulation/Subsection01_Compression/R00_01_01_RankIdentity/Auxiliary.lean`

00.01.01（秩恒等式）的辅助层：抽象秩–零化度形式

  finrank (range (f.prod g)) = finrank (range f) + finrank (map g (ker f)),

以及 `fromRows` 所用的索引分裂。矩阵形式在 `Main.lean`。
-/

namespace Q1.Section00_EquivalentReformulation.Subsection01_Compression.RankIdentity

variable {K : Type*} [Field K]

/-- `(α ⊕ β → K) ≃ₗ[K] (α → K) × (β → K)`，`fromRows` 背后的索引分裂。 -/
noncomputable def sumArrowEquivProd (α β : Type*) :
    ((α ⊕ β) → K) ≃ₗ[K] ((α → K) × (β → K)) where
  toFun v := (fun a => v (Sum.inl a), fun b => v (Sum.inr b))
  invFun x := Sum.elim x.1 x.2
  left_inv v := by funext i; cases i <;> rfl
  right_inv x := by rcases x with ⟨u, v⟩; rfl
  map_add' u v := by apply Prod.ext <;> funext i <;> rfl
  map_smul' c v := by apply Prod.ext <;> funext i <;> rfl

/-- 把 `g` 限制到 `ker f`。 -/
def restrictToKer {E F G : Type*} [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] [AddCommGroup G] [Module K G]
    (f : E →ₗ[K] F) (g : E →ₗ[K] G) : (LinearMap.ker f) →ₗ[K] G :=
  g.comp (LinearMap.ker f).subtype

/-- 限制的像就是 `g (ker f)`。 -/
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

/-- 限制的核是两个核的交。 -/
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

/-- 配对映射 `x ↦ (f x, g x)` -/
abbrev pairMap {E F G : Type*} [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] [AddCommGroup G] [Module K G]
    (f : E →ₗ[K] F) (g : E →ₗ[K] G) : E →ₗ[K] F × G := f.prod g

/-- 公共核 `ker f ⊓ ker g` -/
abbrev commonKer {E F G : Type*} [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] [AddCommGroup G] [Module K G]
    (f : E →ₗ[K] F) (g : E →ₗ[K] G) : Submodule K E := LinearMap.ker f ⊓ LinearMap.ker g

/-- 配对映射的核是公共核；对应旧工程的 `ker_pairMap` -/
theorem ker_pairMap {E F G : Type*} [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] [AddCommGroup G] [Module K G]
    (f : E →ₗ[K] F) (g : E →ₗ[K] G) :
    LinearMap.ker (pairMap f g) = commonKer f g := by
  ext x
  simp [pairMap, commonKer, LinearMap.mem_ker, Submodule.mem_inf]

/-- 抽象形式：`finrank (range (f.prod g)) = finrank (range f) + finrank (g (ker f))`。 -/
theorem finrank_range_prod {E F G : Type*} [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] [AddCommGroup G] [Module K G]
    [FiniteDimensional K E] (f : E →ₗ[K] F) (g : E →ₗ[K] G) :
    Module.finrank K ↥(LinearMap.range (f.prod g)) =
      Module.finrank K ↥(LinearMap.range f) +
        Module.finrank K ↥(Submodule.map g (LinearMap.ker f)) := by
  have hker : LinearMap.ker (f.prod g) = LinearMap.ker f ⊓ LinearMap.ker g :=
    ker_pairMap f g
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


/--
[Claim 1] 中间式 `rank [P;M] = rank P + dim (M (ker P))`（00.01.01）。
-/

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

/--
[Lemma] 逐点张成到 `range = ker` 的桥（00.01.01）。
-/

theorem range_mulVecLin_eq_ker_of_forall {m n r : Type*} [Fintype m] [Fintype n]
    [Fintype r] (P : Matrix m n K) (N : Matrix n r K)
    (hN : ∀ v : n → K, P.mulVec v = 0 ↔ ∃ w, N.mulVec w = v) :
    N.mulVecLin.range = P.mulVecLin.ker := by
  ext v
  simp only [LinearMap.mem_range, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  exact (hN v).symm

end Q1.Section00_EquivalentReformulation.Subsection01_Compression.RankIdentity
