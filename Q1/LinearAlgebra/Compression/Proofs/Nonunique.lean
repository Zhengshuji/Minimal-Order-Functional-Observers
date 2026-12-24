import Architect
import Q1.LinearAlgebra.Compression.Statements
import Q1.LinearAlgebra.RowCore.Basic

/-! 02.01.01 §3.10 提升的非唯一性。 -/

namespace Q1.LinearAlgebra.Compression

open Matrix
open Q1.LinearAlgebra.RowCore

/-- 02.01.01.10：两个内逆可以给出不同的恢复矩阵。 -/
@[blueprint "compression.nonunique"
  (title := /-- 02.01.01 §3.10 提升的非唯一性 -/)
  (statement := /-- 存在矩阵 $B,Y$ 与两个不同的内逆 $G_1,G_2$，使 $Y$ 的行空间包含于 $B$ 的行空间，两组恢复公式都成立，但 $YG_1\ne YG_2$。 -/)
  (proof := /-- 取 $B=\operatorname{diag}(1,0)$、$Y=[1,0]$；两个内逆在右上角分别取 $0$ 与 $1$，其余位置按内逆条件取相同值即可。 -/)
  (hasProof := true) (latexEnv := "remark")]
theorem lift_nonunique : lift_nonunique_statement := by
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
  let G₁ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
  let G₂ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 0]
  let Y : Matrix (Fin 1) (Fin 2) ℂ := !![1, 0]
  have hle : rowSpace Y ≤ rowSpace B := by
    have hY : Y = (!![1, 0] : Matrix (Fin 1) (Fin 2) ℂ) * B := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Y, B, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hY]
    exact rowSpace_mul_le _ _
  refine ⟨B, G₁, G₂, Y, ?_, ?_, hle, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, G₁, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, G₂, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Y, G₁, B, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Y, G₂, B, Matrix.mul_apply, Fin.sum_univ_two]
  · intro h
    have hval := congrFun (congrFun h 0) 1
    simp [Y, G₁, G₂, Matrix.mul_apply, Fin.sum_univ_two] at hval

example : lift_nonunique_statement := @lift_nonunique

end Q1.LinearAlgebra.Compression
