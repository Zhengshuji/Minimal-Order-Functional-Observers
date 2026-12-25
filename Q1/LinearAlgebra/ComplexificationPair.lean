import Mathlib
import Q1.LinearAlgebra.Complexification
import Q1.LinearAlgebra.RowPair.Definitions

/-!
# 实行对子空间的复化

把实向量空间的复化 `(ι → ℝ) × (ι → ℝ)` 送到复向量空间 `ι → ℂ`，并证明
复化行对子空间等于复矩阵的行对子空间。这样，实行对空间的相等关系可以
逐频率提升到复谱投影。
-/

namespace Q1.LinearAlgebra.Complexification

open Module LinearMap
open Q1.LinearAlgebra.RowPair

variable {ι : Type*}

/-- 复行对的类型别名，固定使用标准直积模结构。 -/
abbrev ComplexRowPair (ι : Type*) := (ι → ℂ) × (ι → ℂ)

instance (priority := 10000) {ι : Type*} : Module ℂ (ComplexRowPair ι) :=
  Prod.instModule

/-- 复化 `ι → ℝ` 到 `ι → ℂ` 的线性等价：`(x, y) ↦ x + i y`。 -/
noncomputable def complexifyPi : Complexification (ι → ℝ) ≃ₗ[ℂ] (ι → ℂ) where
  toFun p i := (p.1 i : ℂ) + Complex.I * (p.2 i : ℂ)
  invFun z := (fun i => (z i).re, fun i => (z i).im)
  left_inv p := by
    ext i <;> simp
  right_inv z := by
    ext i
    apply Complex.ext <;> simp
  map_add' p q := by
    ext i
    simp
    ring
  map_smul' c p := by
    ext i
    apply Complex.ext <;>
      simp [Complexification.smul_fst, Complexification.smul_snd,
        Complex.mul_re, Complex.mul_im] <;> ring

@[simp] theorem complexifyPi_apply (p : Complexification (ι → ℝ)) (i : ι) :
    complexifyPi p i = (p.1 i : ℂ) + Complex.I * (p.2 i : ℂ) := rfl

@[simp] theorem complexifyPi_symm_apply (z : ι → ℂ) :
    (complexifyPi (ι := ι)).symm z = (fun i => (z i).re, fun i => (z i).im) := rfl

/-- 复化行对到复行对的线性等价：
`((h₁,h₂),(g₁,g₂)) ↦ (h₁ + i g₁, h₂ + i g₂)`。 -/
noncomputable def rowPairComplexEquiv :
    Complexification ((ι → ℝ) × (ι → ℝ)) ≃ₗ[ℂ] ComplexRowPair ι where
  toFun p := (complexifyPi (p.1.1, p.2.1), complexifyPi (p.1.2, p.2.2))
  invFun z :=
    ((fun i => (z.1 i).re, fun i => (z.2 i).re),
     (fun i => (z.1 i).im, fun i => (z.2 i).im))
  left_inv p := by
    apply Prod.ext <;> ext i <;> simp
  right_inv z := by
    apply Prod.ext <;> ext i <;> apply Complex.ext <;> simp
  map_add' p q := by
    apply Prod.ext <;> ext i <;> simp <;> ring
  map_smul' c p := by
    apply Prod.ext <;> ext i <;> apply Complex.ext <;>
      simp [Complexification.smul_fst, Complexification.smul_snd,
        Complex.mul_re, Complex.mul_im] <;> ring

@[simp] theorem rowPairComplexEquiv_apply (p : Complexification ((ι → ℝ) × (ι → ℝ))) :
    rowPairComplexEquiv p =
      (complexifyPi (p.1.1, p.2.1), complexifyPi (p.1.2, p.2.2)) := rfl

/-- 复化行对子空间在 `rowPairComplexEquiv` 下的像，恰是复矩阵的行对子空间。 -/
theorem map_complexifySubmodule_pairRowSpace {q k : Type*} [Fintype q] [Fintype k]
    (H HA : Matrix q k ℝ) :
    (Complexification.complexifySubmodule (pairRowSpace H HA)).map
        (rowPairComplexEquiv (ι := k)).toLinearMap
      = pairRowSpace (H.map (algebraMap ℝ ℂ)) (HA.map (algebraMap ℝ ℂ)) := by
  rw [complexifySubmodule_eq_span, Submodule.map_span]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro z ⟨x, hx, rfl⟩
    obtain ⟨w, hw, rfl⟩ := hx
    exact Submodule.span_induction
      (s := Set.range (fun i : q => (H i, HA i)))
      (p := fun y _ => rowPairComplexEquiv (ι := k) ((y, 0)) ∈
        pairRowSpace (H.map (algebraMap ℝ ℂ)) (HA.map (algebraMap ℝ ℂ)))
      (fun y hy => by
        obtain ⟨i, rfl⟩ := hy
        exact Submodule.subset_span ⟨i, by
          apply Prod.ext <;> ext j <;> simp [rowPairComplexEquiv, complexifyPi]⟩)
      (by
        convert Submodule.zero_mem
          (pairRowSpace (H.map (algebraMap ℝ ℂ)) (HA.map (algebraMap ℝ ℂ))) using 1 <;>
          ext i <;> simp [rowPairComplexEquiv])
      (by
        intro y z hy hz ihy ihz
        convert Submodule.add_mem _ ihy ihz using 1 <;>
          ext i <;> simp [rowPairComplexEquiv])
      (by
        intro a y hy ihy
        convert Submodule.smul_mem _ (a : ℂ) ihy using 1 <;>
          ext i <;> simp [rowPairComplexEquiv, complexifyPi, Pi.smul_apply, smul_eq_mul])
      hw
  · rw [pairRowSpace, Submodule.span_le]
    rintro z ⟨i, rfl⟩
    exact Submodule.subset_span ⟨((H i, HA i), 0),
      ⟨(H i, HA i), Submodule.subset_span ⟨i, rfl⟩, rfl⟩, by
        apply Prod.ext <;> ext j <;> simp [rowPairComplexEquiv, complexifyPi]⟩

end Q1.LinearAlgebra.Complexification
