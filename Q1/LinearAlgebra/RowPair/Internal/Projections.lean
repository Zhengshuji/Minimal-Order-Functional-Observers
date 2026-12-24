import Q1.LinearAlgebra.RowPair.Definitions
import Q1.LinearAlgebra.RowCore.Basic

/-! 行对投影的辅助引理。 -/

namespace Q1.LinearAlgebra.RowPair

open Module LinearMap
open Matrix
open Q1.LinearAlgebra.RowCore

variable {K : Type*} [Field K]
variable {F : Type*} [AddCommGroup F] [Module K F]

/-- `π₁(W) = row H`。 -/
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

/-- `π₂(W) = row H_A`。 -/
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

/-- `π_λ(W) = row (λH − H_A)`。 -/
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

/-- 子空间包含与维数相等推出相等。 -/
theorem eq_of_le_of_finrank_eq {U₁ U₂ : Submodule K F} [FiniteDimensional K F]
    (h : U₂ ≤ U₁) (hd : finrank K ↥U₂ = finrank K ↥U₁) : U₁ = U₂ :=
  (Submodule.eq_of_le_of_finrank_eq h hd).symm

/-- `π₂(W) ⊆ π₁(W)` 且零频率维数相等时，`π₁(W) = π₂(W)`。 -/
theorem pi1_eq_pi2_of_le_of_finrank_eq {F : Type*} [AddCommGroup F] [Module K F]
    [FiniteDimensional K F] {W : Submodule K (F × F)} (hle : pi2 W ≤ pi1 W)
    (h : finrank K ↥(pi2 W) = finrank K ↥(pi1 W)) : pi1 W = pi2 W :=
  eq_of_le_of_finrank_eq hle h

/-- 由代数包含与零频率维数相等得到 `π₁(W) = π₂(W)`。 -/
theorem pi1_eq_pi2_of_spectral {F : Type*} [AddCommGroup F] [Module K F]
    [FiniteDimensional K F] {W : Submodule K (F × F)}
    (hle : pi2 W ≤ pi1 W)
    (h0 : finrank K ↥(piLam (0 : K) W) = finrank K ↥(pi1 W)) :
    pi1 W = pi2 W := by
  have h0' : finrank K ↥(pi2 W) = finrank K ↥(pi1 W) := by
    rwa [piLam_zero] at h0
  exact pi1_eq_pi2_of_le_of_finrank_eq hle h0'

end Q1.LinearAlgebra.RowPair
