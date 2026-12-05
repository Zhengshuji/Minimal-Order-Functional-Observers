import Mathlib

namespace Q1.Section06_Kronecker.Subsection01_GeometricReduction.SectionBridge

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

end Q1.Section06_Kronecker.Subsection01_GeometricReduction.SectionBridge
