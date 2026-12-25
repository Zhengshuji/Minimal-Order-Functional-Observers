import Mathlib
import Q1.LinearAlgebra.Complexification.Definitions

/-!
# 实行对空间复化：定义层

只包含 `complexifyProdEquiv`、`complexifyProdLinear` 与 `pairComplex` 的定义，
供陈述文件导入；关于投影与维数的证明放在 `Q1.LinearAlgebra.RealPairComplex`。
-/

namespace Q1.LinearAlgebra.RealPairComplex

open Module LinearMap

variable {E F : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F]

open Q1.LinearAlgebra

/-- 实线性映射的复化：`(x + iy) ↦ f x + i f y`。 -/
def complexifyLinear (f : E →ₗ[ℝ] F) : Complexification E →ₗ[ℂ] Complexification F where
  toFun p := (f p.1, f p.2)
  map_add' p q := by ext <;> simp
  map_smul' c p := by
    ext <;> simp [Complexification.smul_fst, Complexification.smul_snd,
      map_sub, map_add, map_smul]

section ComplexPair

/-- 目标直积使用标准直积模结构。 -/
local instance complexPairModule : Module ℂ (Complexification E × Complexification F) :=
  Prod.instModule

/-- 复化与直积相容：`(E × F)ℂ ≃ Eℂ × Fℂ`，只重排四个实坐标。 -/
def complexifyProdEquiv :
    Complexification (E × F) ≃ₗ[ℂ] (Complexification E × Complexification F) where
  toFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  invFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c p := by
    ext <;> simp [Complexification.smul_fst, Complexification.smul_snd]

/-- 显式使用标准直积模结构的重排线性映射。 -/
def complexifyProdLinear : @LinearMap ℂ ℂ _ _ (RingHom.id ℂ)
    (Complexification (E × F)) (Complexification E × Complexification F)
    _ _ (Complexification.instModuleComplexProd) (Prod.instModule) where
  toFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  map_add' _ _ := rfl
  map_smul' _ _ := by
    ext <;> simp [Complexification.smul_fst, Complexification.smul_snd]

/-- 实行对空间 `W` 的复化，重排到标准直积结构。 -/
def pairComplex (W : Submodule ℝ (E × E)) :
    @Submodule ℂ (Complexification E × Complexification E) _ _ Prod.instModule :=
  @Submodule.map ℂ ℂ (Complexification (E × E))
    (Complexification E × Complexification E) _ _ _ _
    (Complexification.instModuleComplexProd) Prod.instModule
    (RingHom.id ℂ) _
    (complexifyProdLinear (E := E) (F := E))
    (Complexification.complexifySubmodule W)

end ComplexPair

end Q1.LinearAlgebra.RealPairComplex
