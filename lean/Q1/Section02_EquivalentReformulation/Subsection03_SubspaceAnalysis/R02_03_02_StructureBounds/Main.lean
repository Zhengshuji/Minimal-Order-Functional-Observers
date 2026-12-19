import Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.R02_03_01_QuotientFreeRows.Main
import Q1.Section00_EquivalentReformulation.Subsection03_Projections.R00_03_02_StructureBound.Main

/-!
02.03.02（结构约束与维数界）的 Section 02 接口。

设 `W = ρ(row L)` 可行（见 `QuotientFreeRows.FeasibleSubspace`），`ω = dim π₁(W)`，
`S = row(A*N)`。本文件给出：

* `finrank_bounds`：`ω + 1 ≤ dim W ≤ 2ω`；
* `U_subset_S`：`π₁(W) = π₂(W) = U ⊆ S`；
* `W_subset_inter`：`W ⊆ T_pair ∩ (S × S)`。

本文件只做接口，不修改旧文件。
-/

namespace Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.StructureBounds

open Module LinearMap Matrix
open Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion
open Q1.Section00_EquivalentReformulation.Subsection03_Projections.RowSpaceForm
open Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.QuotientFreeRows

variable {K : Type*} [Field K]

/-- [Claim 3.1] 可行 `W` 的维数上下界：`ω + 1 ≤ dim W ≤ 2ω`，其中 `ω = dim π₁(W)`。 -/
theorem finrank_bounds [IsAlgClosed K] {r0 n k : ℕ}
    (L0 : Matrix (Fin r0) (Fin n) K) (N : Matrix (Fin n) (Fin k) K)
    (A : Matrix (Fin n) (Fin n) K)
    (W : Submodule K ((Fin k → K) × (Fin k → K)))
    (hW : FeasibleSubspace L0 N A W)
    (hω : 0 < Module.finrank K ↥(pi1 W)) :
    Module.finrank K ↥(pi1 W) + 1 ≤ Module.finrank K ↥W ∧
      Module.finrank K ↥W ≤ 2 * Module.finrank K ↥(pi1 W) :=
  Q1.Section00_EquivalentReformulation.Subsection03_Projections.StructureBound.structure_bound
    (F := Fin k → K) hW.2.2.1 hω hW.2.2.2

/-- [Claim 3.2] 若 `W` 可行，则 `π₁(W) = π₂(W) = U ⊆ S = row(A*N)`。 -/
theorem U_subset_S {r0 n k : ℕ} (L0 : Matrix (Fin r0) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K) (A : Matrix (Fin n) (Fin n) K)
    (W : Submodule K ((Fin k → K) × (Fin k → K)))
    (hW : FeasibleSubspace L0 N A W) :
    pi1 W = pi2 W ∧ pi1 W ≤ rowSpace (A * N) ∧ pi2 W ≤ rowSpace (A * N) := by
  have hle : pi2 W ≤ pi1 W := hW.2.2.1
  have hspec : ∀ lam : K,
      Module.finrank K ↥(piLam lam W) = Module.finrank K ↥(pi1 W) := hW.2.2.2
  have h12 : pi1 W = pi2 W := by
    apply pi1_eq_pi2_of_spectral hle
    simpa [piLam_zero] using hspec 0
  have hpi2 : pi2 W ≤ rowSpace (A * N) := by
    have h := Submodule.map_mono (f := LinearMap.snd K (Fin k → K) (Fin k → K)) hW.2.1
    change pi2 W ≤ pi2 (targetPairSpace N A) at h
    rw [show targetPairSpace N A = pairRowSpace N (A * N) from rfl, pi2_pairRowSpace] at h
    exact h
  exact ⟨h12, by rw [h12]; exact hpi2, hpi2⟩

/-- [Corollary 3.3] 若 `W` 可行，则 `W ⊆ T_pair ∩ (S × S)`。 -/
theorem W_subset_inter {r0 n k : ℕ} (L0 : Matrix (Fin r0) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K) (A : Matrix (Fin n) (Fin n) K)
    (W : Submodule K ((Fin k → K) × (Fin k → K)))
    (hW : FeasibleSubspace L0 N A W) :
    W ≤ targetPairSpace N A ⊓
      (rowSpace (A * N)).prod (rowSpace (A * N)) := by
  refine le_inf hW.2.1 ?_
  have hU := U_subset_S L0 N A W hW
  have hprod : W ≤ (pi1 W).prod (pi2 W) := by
    rintro ⟨x, y⟩ hxy
    exact ⟨(Submodule.mem_map).mpr ⟨(x, y), hxy, rfl⟩,
      (Submodule.mem_map).mpr ⟨(x, y), hxy, rfl⟩⟩
  have hmono : (pi1 W).prod (pi2 W) ≤
      (rowSpace (A * N)).prod (rowSpace (A * N)) :=
    Submodule.prod_mono hU.2.1 hU.2.2
  exact hprod.trans hmono

end Q1.Section02_EquivalentReformulation.Subsection03_SubspaceAnalysis.StructureBounds
