import Mathlib
import Q1.Section06_Kronecker.Subsection01_GeometricReduction.R06_01_01_GeometricReduction.RightBlockChain

namespace Q1.Section06_Kronecker.Subsection01_GeometricReduction.SectionBridge

open Q1.Section06_Kronecker.Subsection01_GeometricReduction.RightBlockChain

variable {K : Type*} [Field K]
variable {W U : Type*} [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U]

/-- `A` 看作到其值域的满射。 -/
def codA (A : W →ₗ[K] U) : W →ₗ[K] (LinearMap.range A) :=
  A.codRestrict (LinearMap.range A) (fun x => ⟨x, rfl⟩)

lemma codA_surjective (A : W →ₗ[K] U) : Function.Surjective (codA A) := by
  intro y
  obtain ⟨x, hx⟩ := y.2
  refine ⟨x, ?_⟩
  ext
  exact hx

/-- `A` 的线性截面 `S`：`A ∘ S = id`（在值域上）。 -/
noncomputable def secA (A : W →ₗ[K] U) : LinearMap.range A →ₗ[K] W :=
  Classical.choose (LinearMap.exists_rightInverse_of_surjective (codA A)
    (LinearMap.range_eq_top.mpr (codA_surjective A)))

lemma secA_spec (A : W →ₗ[K] U) : (codA A).comp (secA A) = LinearMap.id :=
  Classical.choose_spec (LinearMap.exists_rightInverse_of_surjective (codA A)
    (LinearMap.range_eq_top.mpr (codA_surjective A)))

lemma A_secA (A : W →ₗ[K] U) (v : LinearMap.range A) : A (secA A v) = v.val := by
  have h := LinearMap.congr_fun (secA_spec A) v
  exact congrArg Subtype.val h

/-- 分解用的核分量 `w - S(A w)`。 -/
noncomputable def kernelPart (A : W →ₗ[K] U) (w : W) : W := w - secA A (codA A w)

lemma kernelPart_mem (A : W →ₗ[K] U) (w : W) : kernelPart A w ∈ LinearMap.ker A := by
  rw [LinearMap.mem_ker]
  have h : A (secA A (codA A w)) = (codA A w).val := A_secA A (codA A w)
  have hw : (codA A w).val = A w := rfl
  show A (w - secA A (codA A w)) = 0
  rw [map_sub, h, hw, sub_self]

noncomputable def C (A B : W →ₗ[K] U) (hB : LinearMap.range B ≤ LinearMap.range A) :
    LinearMap.range A →ₗ[K] LinearMap.range A :=
  (B.comp (secA A)).codRestrict (LinearMap.range A) (fun v => hB ⟨secA A v, rfl⟩)

/-- `D = B|_ker A : ker A → range A`。 -/
noncomputable def D (A B : W →ₗ[K] U) (hB : LinearMap.range B ≤ LinearMap.range A) :
    LinearMap.ker A →ₗ[K] LinearMap.range A :=
  (B.comp (LinearMap.ker A).subtype).codRestrict (LinearMap.range A)
    (fun k => hB ⟨k.val, rfl⟩)

/-- 分解恒等式：`B w = D(w − S(A w)) + C(A w)`。 -/
theorem B_eq_D_add_C (A B : W →ₗ[K] U) (hB : LinearMap.range B ≤ LinearMap.range A) (w : W) :
    B w = (D A B hB ⟨kernelPart A w, kernelPart_mem A w⟩).val
      + (C A B hB (codA A w)).val := by
  have hw : w = kernelPart A w + secA A (codA A w) := by
    simp [kernelPart]
  conv_lhs => rw [hw]
  rw [map_add]
  simp [D, C]

/-- `A K_{n+1} = B K_n`（作为 `U` 的子空间）。 -/
theorem map_A_chain_succ (A B : W →ₗ[K] U) (hB : LinearMap.range B ≤ LinearMap.range A) (n : ℕ) :
    Submodule.map A (rightKernelChain A B (n + 1))
      = Submodule.map B (rightKernelChain A B n) := by
  rw [rightKernelChain, Submodule.map_comap_eq]
  exact inf_eq_right.mpr (le_trans (LinearMap.map_le_range) hB)

end Q1.Section06_Kronecker.Subsection01_GeometricReduction.SectionBridge
