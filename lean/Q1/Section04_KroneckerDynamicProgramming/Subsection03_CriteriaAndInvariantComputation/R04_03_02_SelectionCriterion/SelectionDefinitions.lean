import Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.R04_03_02_SelectionCriterion.PinnedRado
import Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.R04_03_02_SelectionCriterion.HallTight

/-!
# Selection definitions for a finite subspace family

These definitions package the fixed-subspace-family versions of the objects in
04.03.02: independent representatives, pointwise Hall conditions, and tight
sets.  The instantiation of an actual allowed-section family remains the
geometric bridge of 04.03.01/04.03.02.
-/

namespace Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.SelectionCriterion

open Module

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [Fintype ι] [DecidableEq ι] [FiniteDimensional K V]

/-- A family of representatives, one from each subspace. -/
def independentRepresentative (E : ι → Submodule K V) (v : ι → V) : Prop :=
  (∀ i, v i ∈ E i) ∧ LinearIndependent K v

/-- Rado's characterization: independent representatives exist exactly when
all finite Hall inequalities hold. -/
theorem exists_independentRepresentative_iff_hall (E : ι → Submodule K V) :
    (∃ v : ι → V, independentRepresentative E v) ↔
      ∀ J : Finset ι, J.card ≤ finrank K ↥(J.sup E) := by
  simpa [independentRepresentative] using rado_iff E

/-- A set is tight when its summed subspaces have exactly its cardinality as
dimension. -/
def tightSet (E : ι → Submodule K V) (J : Finset ι) : Prop :=
  finrank K ↥(J.sup E) = J.card

theorem tightSet_union (E : ι → Submodule K V)
    (hHall : ∀ J : Finset ι, J.card ≤ finrank K ↥(J.sup E))
    {A B : Finset ι} (hA : tightSet E A) (hB : tightSet E B) :
    tightSet E (A ∪ B) :=
  tight_union E hHall hA hB

theorem tightSet_inter (E : ι → Submodule K V)
    (hHall : ∀ J : Finset ι, J.card ≤ finrank K ↥(J.sup E))
    {A B : Finset ι} (hA : tightSet E A) (hB : tightSet E B) :
    tightSet E (A ∩ B) :=
  tight_inter E hHall hA hB

/-- Pointwise Hall condition for a family of evaluation maps. -/
def pointwiseHall {X S : Type*} [AddCommGroup S] [Module K S]
    (ev : X → ι → S →ₗ[K] V) : Prop :=
  ∀ z : X, ∀ J : Finset ι, J.card ≤
    finrank K ↥(J.sup (fun i => (ev z i).range))

theorem exists_pointwise_independentRepresentative_iff_pointwiseHall
    {X S : Type*} [AddCommGroup S] [Module K S]
    (ev : X → ι → S →ₗ[K] V) :
    (∀ z : X, ∃ c : ι → S,
      LinearIndependent K (fun i => ev z i (c i))) ↔ pointwiseHall ev := by
  constructor
  · intro h z
    exact (exists_coeff_at_point_iff_hall (K := K) (ev z)).mp (h z)
  · intro h z
    exact (exists_coeff_at_point_iff_hall (K := K) (ev z)).mpr (h z)

end Q1.Section04_KroneckerDynamicProgramming.Subsection03_CriteriaAndInvariantComputation.SelectionCriterion
