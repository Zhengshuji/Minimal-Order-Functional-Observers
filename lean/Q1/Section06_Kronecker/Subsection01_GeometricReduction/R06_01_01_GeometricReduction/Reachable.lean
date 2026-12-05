import Mathlib

namespace Q1.Section06_Kronecker.Subsection01_GeometricReduction.Reachable

variable {K : Type*} [Field K]
variable {V X : Type*} [AddCommGroup V] [Module K V] [AddCommGroup X] [Module K X]

/-- 可达子空间：`Σ_i C^i(im D)`。 -/
def reachable (C : V →ₗ[K] V) (D : X →ₗ[K] V) : Submodule K V :=
  ⨆ n : ℕ, (LinearMap.range D).map (C ^ n)

lemma map_pow_zero (C : V →ₗ[K] V) (D : X →ₗ[K] V) :
    Submodule.map (C ^ 0) (LinearMap.range D) = LinearMap.range D := by
  rw [pow_zero]
  exact Submodule.map_id _

lemma range_le_reachable (C : V →ₗ[K] V) (D : X →ₗ[K] V) :
    LinearMap.range D ≤ reachable C D := by
  rw [← map_pow_zero C D]
  exact le_iSup (fun n => (LinearMap.range D).map (C ^ n)) 0

lemma reachable_invariant (C : V →ₗ[K] V) (D : X →ₗ[K] V) :
    Submodule.map C (reachable C D) ≤ reachable C D := by
  rw [reachable, Submodule.map_iSup]
  refine iSup_le ?_
  intro n
  calc Submodule.map C (Submodule.map (C ^ n) (LinearMap.range D))
      = Submodule.map (C * C ^ n) (LinearMap.range D) := by
          rw [← Submodule.map_comp, Module.End.mul_eq_comp]
    _ = Submodule.map (C ^ (n + 1)) (LinearMap.range D) := by rw [pow_succ']
    _ ≤ reachable C D := le_iSup (fun n => (LinearMap.range D).map (C ^ n)) (n + 1)

/-- 可达子空间是包含 `im D` 的最小 `C`-不变子空间。 -/
lemma reachable_le_of_invariant (C : V →ₗ[K] V) (D : X →ₗ[K] V)
    {S : Submodule K V} (hD : LinearMap.range D ≤ S) (hC : Submodule.map C S ≤ S) :
    reachable C D ≤ S := by
  rw [reachable]
  refine iSup_le ?_
  intro n
  induction n with
  | zero =>
      rw [map_pow_zero]
      exact hD
  | succ n ih =>
      calc Submodule.map (C ^ (n + 1)) (LinearMap.range D)
          = Submodule.map C (Submodule.map (C ^ n) (LinearMap.range D)) := by
              rw [pow_succ', Module.End.mul_eq_comp, Submodule.map_comp]
        _ ≤ Submodule.map C S := Submodule.map_mono ih
        _ ≤ S := hC

end Q1.Section06_Kronecker.Subsection01_GeometricReduction.Reachable
