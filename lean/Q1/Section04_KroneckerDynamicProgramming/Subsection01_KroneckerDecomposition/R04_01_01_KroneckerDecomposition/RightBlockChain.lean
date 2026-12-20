import Mathlib

namespace Q1.Section04_KroneckerDynamicProgramming.Subsection01_KroneckerDecomposition.KroneckerDecomposition.RightBlockChain

variable {K : Type*} [Field K]
variable {W U : Type*} [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U]

/-- 右块候选链：`K_0 = 0`，`K_{n+1} = A^{-1}(B K_n)`。 -/
def rightKernelChain (A B : W →ₗ[K] U) : ℕ → Submodule K W
  | 0 => ⊥
  | n + 1 => Submodule.comap A (Submodule.map B (rightKernelChain A B n))

/-- 链单调递增，且 `A K_n ⊆ B K_n`。 -/
theorem rightKernelChain_succ_props (A B : W →ₗ[K] U) :
    ∀ n, rightKernelChain A B n ≤ rightKernelChain A B (n + 1) ∧
      Submodule.map A (rightKernelChain A B n) ≤ Submodule.map B (rightKernelChain A B n) := by
  intro n
  induction n with
  | zero =>
      constructor
      · exact bot_le
      · simp [rightKernelChain]
  | succ n ih =>
      obtain ⟨hmono, _hmap⟩ := ih
      have hmap' : Submodule.map A (rightKernelChain A B (n + 1))
          ≤ Submodule.map B (rightKernelChain A B (n + 1)) := by
        rw [rightKernelChain]
        calc Submodule.map A (Submodule.comap A (Submodule.map B (rightKernelChain A B n)))
            ≤ Submodule.map B (rightKernelChain A B n) :=
              Submodule.map_comap_le A (Submodule.map B (rightKernelChain A B n))
          _ ≤ Submodule.map B (rightKernelChain A B (n + 1)) := Submodule.map_mono hmono
      have hmono' : rightKernelChain A B (n + 1) ≤ rightKernelChain A B (n + 2) := by
        intro x hx
        change A x ∈ Submodule.map B (rightKernelChain A B (n + 1))
        exact hmap' ⟨x, hx, rfl⟩
      exact ⟨hmono', hmap'⟩

/-- 链单调（对任意指标）。 -/
theorem rightKernelChain_mono (A B : W →ₗ[K] U) : Monotone (rightKernelChain A B) := by
  intro m n hmn
  induction hmn with
  | refl => exact le_rfl
  | step h ih => exact le_trans ih (rightKernelChain_succ_props A B _).1


/-- 一旦某一步稳定（K_N = K_{N+1}），链从 N 起恒定。 -/
theorem rightKernelChain_eq_of_stable (A B : W →ₗ[K] U) {N : ℕ}
    (h : rightKernelChain A B N = rightKernelChain A B (N + 1)) :
    ∀ n, N ≤ n → rightKernelChain A B n = rightKernelChain A B N := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
      have hstep : rightKernelChain A B (k + 1) = rightKernelChain A B (N + 1) := by
        rw [rightKernelChain, rightKernelChain, ih, h]
      rw [hstep, ← h]


/-- A K_{n+1} = B K_n ∩ A(W)。 -/
theorem rightKernelChain_map_succ (A B : W →ₗ[K] U) (n : ℕ) :
    Submodule.map A (rightKernelChain A B (n + 1))
      = Submodule.map B (rightKernelChain A B n) ⊓ LinearMap.range A := by
  rw [rightKernelChain, Submodule.map_comap_eq, inf_comm]


/-- A K_{n+1} ⊆ B K_n。 -/
theorem rightKernelChain_map_le (A B : W →ₗ[K] U) (n : ℕ) :
    Submodule.map A (rightKernelChain A B (n + 1)) ≤ Submodule.map B (rightKernelChain A B n) := by
  rw [rightKernelChain_map_succ]
  exact inf_le_left


/-- 右块候选空间的稳定极限（iSup，无需先选稳定步）。 -/
def rightKernelLimit (A B : W →ₗ[K] U) : Submodule K W := ⨆ n, rightKernelChain A B n

theorem rightKernelChain_le_limit (A B : W →ₗ[K] U) (n : ℕ) :
    rightKernelChain A B n ≤ rightKernelLimit A B :=
  le_iSup (fun n => rightKernelChain A B n) n

/-- 若链在第 N 步稳定，则稳定极限就是 K_N。 -/
theorem rightKernelLimit_eq_of_stable (A B : W →ₗ[K] U) {N : ℕ}
    (h : rightKernelChain A B N = rightKernelChain A B (N + 1)) :
    rightKernelLimit A B = rightKernelChain A B N := by
  apply le_antisymm
  · apply iSup_le
    intro n
    by_cases hn : n ≤ N
    · exact rightKernelChain_mono A B hn
    · push_neg at hn
      rw [rightKernelChain_eq_of_stable A B h n (le_of_lt hn)]
  · exact rightKernelChain_le_limit A B N

end Q1.Section04_KroneckerDynamicProgramming.Subsection01_KroneckerDecomposition.KroneckerDecomposition.RightBlockChain
