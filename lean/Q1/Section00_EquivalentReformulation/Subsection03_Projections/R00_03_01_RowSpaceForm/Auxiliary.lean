import Q1.Tools.RowSpace

/-!
`Q1/Section00_EquivalentReformulation/Subsection03_Projections/R00_03_01_RowSpaceForm/Auxiliary.lean`

00.03.01 的辅助层：乘积空间上的三个投影 `π₁, π₂, π_λ`，行对子空间
`W = span {(H i, H_A i)}`，以及投影的像就是相应的行空间。
-/

namespace Q1.Section00_EquivalentReformulation.Subsection03_Projections.RowSpaceForm

open Module LinearMap
open Matrix
open Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion

variable {K : Type*} [Field K]

/-- [Definition] 乘积空间的第一投影。 -/
def pi1 {F G : Type*} [AddCommGroup F] [Module K F] [AddCommGroup G] [Module K G]
    (W : Submodule K (F × G)) : Submodule K F :=
  W.map (LinearMap.fst K F G)

/-- [Definition] 乘积空间的第二投影。 -/
def pi2 {F G : Type*} [AddCommGroup F] [Module K F] [AddCommGroup G] [Module K G]
    (W : Submodule K (F × G)) : Submodule K G :=
  W.map (LinearMap.snd K F G)

/-- [Definition] 方向 `λ` 的投影 `(h, g) ↦ λ h − g`。 -/
def piLam {F : Type*} [AddCommGroup F] [Module K F]
    (lam : K) (W : Submodule K (F × F)) : Submodule K F :=
  W.map (lam • LinearMap.fst K F F - LinearMap.snd K F F)

/-- [Definition] 行对子空间 `W = span {(H i, H_A i)}`，即 `row [H  H_A]` 的乘积形式。 -/
def pairRowSpace {q k : Type*} [Fintype q] [Fintype k]
    (H HA : Matrix q k K) : Submodule K ((k → K) × (k → K)) :=
  Submodule.span K (Set.range (fun i : q => (H i, HA i)))

/-- [Lemma] `π₁(W) = row H`。 -/
theorem pi1_pairRowSpace {q k : Type*} [Fintype q] [Fintype k]
    (H HA : Matrix q k K) :
    pi1 (pairRowSpace H HA) = rowSpace H := by
  have hset : LinearMap.fst K (k → K) (k → K) ''
      Set.range (fun i : q => (H i, HA i)) = Set.range (fun i : q => H i) := by
    ext x
    constructor
    · rintro ⟨p, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨(H i, HA i), ⟨i, rfl⟩, rfl⟩
  rw [pairRowSpace, pi1, Submodule.map_span, hset, rowSpace]

/-- [Lemma] `π₂(W) = row H_A`。 -/
theorem pi2_pairRowSpace {q k : Type*} [Fintype q] [Fintype k]
    (H HA : Matrix q k K) :
    pi2 (pairRowSpace H HA) = rowSpace HA := by
  have hset : LinearMap.snd K (k → K) (k → K) ''
      Set.range (fun i : q => (H i, HA i)) = Set.range (fun i : q => HA i) := by
    ext x
    constructor
    · rintro ⟨p, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨(H i, HA i), ⟨i, rfl⟩, rfl⟩
  rw [pairRowSpace, pi2, Submodule.map_span, hset, rowSpace]

/-- [Lemma] `π_λ(W) = row (λH − H_A)`。 -/
theorem piLam_pairRowSpace {q k : Type*} [Fintype q] [Fintype k]
    (H HA : Matrix q k K) (lam : K) :
    piLam lam (pairRowSpace H HA) = rowSpace (lam • H - HA) := by
  have hset : (lam • LinearMap.fst K (k → K) (k → K)
        - LinearMap.snd K (k → K) (k → K)) ''
      Set.range (fun i : q => (H i, HA i)) = Set.range (fun i : q => (lam • H - HA) i) := by
    ext x
    constructor
    · rintro ⟨p, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, by ext j; simp [Matrix.sub_apply, Matrix.smul_apply]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨(H i, HA i), ⟨i, rfl⟩, by ext j; simp [Matrix.sub_apply, Matrix.smul_apply]⟩
  rw [pairRowSpace, piLam, Submodule.map_span, hset, rowSpace]


/-- `λ=0` 的投影就是第二投影。 -/
theorem piLam_zero {F : Type*} [AddCommGroup F] [Module K F]
    (W : Submodule K (F × F)) : piLam (0 : K) W = pi2 W := by
  simp [piLam, pi2]

end Q1.Section00_EquivalentReformulation.Subsection03_Projections.RowSpaceForm
