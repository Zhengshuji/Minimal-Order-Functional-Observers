import Mathlib

namespace Q1.Section04_KroneckerDynamicProgramming.Subsection01_KroneckerDecomposition.KroneckerDecomposition.Reachable

variable {K : Type*} [Field K]
variable {V X : Type*} [AddCommGroup V] [Module K V] [AddCommGroup X] [Module K X]
variable [FiniteDimensional K V] [IsAlgClosed K]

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

/-- PBH 硬方向：若可达子空间不是全空间，则存在 μ 使 range(μI-C) ⊔ range D ≠ ⊤。 -/
theorem exists_range_ne_top_of_reachable_ne_top (C : V →ₗ[K] V) (D : X →ₗ[K] V)
    (hR : reachable C D ≠ ⊤) :
    ∃ μ : K, LinearMap.range (μ • (1 : V →ₗ[K] V) - C) ⊔ LinearMap.range D ≠ ⊤ := by
  classical
  set R : Submodule K V := reachable C D with hRdef
  haveI hnt : Nontrivial (V ⧸ R) := (Submodule.Quotient.nontrivial_iff).mpr hR
  have hC : Submodule.map C R ≤ R := reachable_invariant C D
  have hle : R ≤ Submodule.comap C R := (Submodule.map_le_iff_le_comap).mp hC
  let Cbar : V ⧸ R →ₗ[K] V ⧸ R := Submodule.mapQ R R C hle
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue Cbar.dualMap
  obtain ⟨φbar, hφbar_mem, hφbar_ne⟩ := hμ.exists_hasEigenvector
  have hφbar_eq : Cbar.dualMap φbar = μ • φbar := by
    simpa using hφbar_mem
  let φ : Module.Dual K V := φbar.comp R.mkQ
  have hφC : ∀ x : V, φ (C x) = μ * φ x := by
    intro x
    have h1 : R.mkQ (C x) = Cbar (R.mkQ x) := by
      simp [Cbar, Submodule.mapQ_apply]
    calc φ (C x) = φbar (R.mkQ (C x)) := rfl
      _ = φbar (Cbar (R.mkQ x)) := by rw [h1]
      _ = (Cbar.dualMap φbar) (R.mkQ x) := by rw [LinearMap.dualMap_apply]
      _ = (μ • φbar) (R.mkQ x) := by rw [hφbar_eq]
      _ = μ * φbar (R.mkQ x) := by simp
      _ = μ * φ x := rfl
  have hφR : ∀ x ∈ R, φ x = 0 := by
    intro x hx
    have hx0 : R.mkQ x = 0 := by
      rw [Submodule.mkQ_apply]
      exact (Submodule.Quotient.mk_eq_zero (p := R)).mpr hx
    simp [φ, hx0]
  refine ⟨μ, ?_⟩
  intro htop
  have hzero : Submodule.map (μ • (1 : V →ₗ[K] V) - C) ⊤ ⊔ LinearMap.range D
      ≤ LinearMap.ker φ := by
    apply sup_le
    · rw [Submodule.map_top]
      rintro _ ⟨x, rfl⟩
      show φ ((μ • (1 : V →ₗ[K] V) - C) x) = 0
      have hx : φ ((μ • (1 : V →ₗ[K] V) - C) x) = μ * φ x - φ (C x) := by
        simp
      rw [hx, hφC x]
      ring
    · rintro _ ⟨k, rfl⟩
      exact hφR _ (range_le_reachable C D ⟨k, rfl⟩)
  have hker : LinearMap.ker φ = ⊤ := top_le_iff.mp (by
    rw [← htop]
    simpa [Submodule.map_top] using hzero)
  have hφ0 : φ = 0 := LinearMap.ker_eq_top.mp hker
  have hφbar0 : φbar = 0 := by
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := R.mkQ_surjective y
    have hx0 : φ x = 0 := by rw [hφ0]; rfl
    simpa [φ] using hx0
  exact hφbar_ne hφbar0

/-- 迭代可达子空间：`R_0=⊥`，`R_{n+1}=im D ⊔ C(R_n)`。 -/
def reachableIter (C : V →ₗ[K] V) (D : X →ₗ[K] V) : ℕ → Submodule K V
  | 0 => ⊥
  | n + 1 => LinearMap.range D ⊔ Submodule.map C (reachableIter C D n)

lemma reachableIter_succ (C : V →ₗ[K] V) (D : X →ₗ[K] V) (n : ℕ) :
    reachableIter C D (n + 1)
      = LinearMap.range D ⊔ Submodule.map C (reachableIter C D n) := rfl

lemma reachableIter_le_reachable (C : V →ₗ[K] V) (D : X →ₗ[K] V) (n : ℕ) :
    reachableIter C D n ≤ reachable C D := by
  induction n with
  | zero => exact bot_le
  | succ n ih =>
      rw [reachableIter_succ]
      apply sup_le
      · exact range_le_reachable C D
      · exact le_trans (Submodule.map_mono ih) (reachable_invariant C D)

lemma map_pow_range_le_iter (C : V →ₗ[K] V) (D : X →ₗ[K] V) (n : ℕ) :
    Submodule.map (C ^ n) (LinearMap.range D) ≤ reachableIter C D (n + 1) := by
  induction n with
  | zero =>
      rw [map_pow_zero]
      exact le_sup_left
  | succ n ih =>
      rw [pow_succ', Module.End.mul_eq_comp, Submodule.map_comp]
      calc Submodule.map C (Submodule.map (C ^ n) (LinearMap.range D))
          ≤ Submodule.map C (reachableIter C D (n + 1)) := Submodule.map_mono ih
        _ ≤ reachableIter C D (n + 2) := le_sup_right

lemma reachable_le_iSup_iter (C : V →ₗ[K] V) (D : X →ₗ[K] V) :
    reachable C D ≤ ⨆ n, reachableIter C D n := by
  rw [reachable]
  refine iSup_le ?_
  intro n
  exact le_trans (map_pow_range_le_iter C D n)
    (le_iSup (fun n => reachableIter C D n) (n + 1))

theorem reachable_eq_iSup_iter (C : V →ₗ[K] V) (D : X →ₗ[K] V) :
    reachable C D = ⨆ n, reachableIter C D n := by
  apply le_antisymm
  · exact reachable_le_iSup_iter C D
  · refine iSup_le ?_
    intro n
    exact reachableIter_le_reachable C D n

end Q1.Section04_KroneckerDynamicProgramming.Subsection01_KroneckerDecomposition.KroneckerDecomposition.Reachable
