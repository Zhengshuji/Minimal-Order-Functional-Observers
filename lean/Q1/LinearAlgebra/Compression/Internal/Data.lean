import Q1.LinearAlgebra.Compression.Definitions

/-!
# 核空间基矩阵的性质

一个矩阵 `N` 的列张成 `ker P` 且 `N` 的列线性无关，即 §3.2 的核空间基。
-/

namespace Q1.LinearAlgebra.Compression

open Matrix

variable {K : Type*} [Field K]

theorem kernelBasisMatrix_mulVecLin {m n : Type*} [Fintype m] [Fintype n]
    (P : Matrix m n K) :
    (kernelBasisMatrix P).mulVecLin =
      (LinearMap.ker P.mulVecLin).subtype.comp
        ((Module.finBasis K (LinearMap.ker P.mulVecLin)).equivFun.symm.toLinearMap) := by
  classical
  let b := Module.finBasis K (LinearMap.ker P.mulVecLin)
  apply LinearMap.ext
  intro c
  ext i
  change (kernelBasisMatrix P *ᵥ c) i = (b.equivFun.symm c : n → K) i
  simp [kernelBasisMatrix, b, Matrix.mulVec, b.equivFun_symm_apply, dotProduct, mul_comm]

theorem kernelBasisMatrix_range {m n : Type*} [Fintype m] [Fintype n]
    (P : Matrix m n K) :
    (kernelBasisMatrix P).mulVecLin.range = P.mulVecLin.ker := by
  classical
  rw [kernelBasisMatrix_mulVecLin, LinearMap.range_comp]
  have hsurj : Function.Surjective
      ((Module.finBasis K (LinearMap.ker P.mulVecLin)).equivFun.symm :
        (Fin (Module.finrank K (LinearMap.ker P.mulVecLin)) → K) →
          LinearMap.ker P.mulVecLin) :=
    (Module.finBasis K (LinearMap.ker P.mulVecLin)).equivFun.symm.surjective
  rw [LinearMap.range_eq_top.mpr hsurj, Submodule.map_top, Submodule.range_subtype]

theorem kernelBasisMatrix_injective {m n : Type*} [Fintype m] [Fintype n]
    (P : Matrix m n K) :
    Function.Injective (kernelBasisMatrix P).mulVecLin := by
  classical
  rw [kernelBasisMatrix_mulVecLin]
  intro c d h
  have h' : (Module.finBasis K (LinearMap.ker P.mulVecLin)).equivFun.symm c =
      (Module.finBasis K (LinearMap.ker P.mulVecLin)).equivFun.symm d :=
    Subtype.val_injective h
  exact (Module.finBasis K (LinearMap.ker P.mulVecLin)).equivFun.symm.injective h'

end Q1.LinearAlgebra.Compression
