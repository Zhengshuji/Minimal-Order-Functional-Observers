import Architect
import Q1.Observer.Model.Internal.RowSpace

namespace Q1.Observer.Model

open Matrix
open Q1.LinearAlgebra.RowCore
variable {K : Type*} [Field K]

/-- 实数秩条件与复化矩阵上的原始秩条件相同（代数部分）。 -/
@[blueprint "observer.algebraicLift"
  (title := /-- 01.01.01 §3.2 代数条件换域 -/)
  (statement := /-- 对有限行实矩阵，条件 (5a) 等价于用复矩阵乘积 $L_{\mathbb C}A_{\mathbb C},C_{\mathbb C}A_{\mathbb C}$ 计算同一秩等式。 -/)
  (proof := /-- 复化保持有限和与乘法，逐项展开两个乘积再代入。 -/)
  (hasProof := true) (latexEnv := "theorem")]
theorem rankConditionA_iff_complex {p n : ℕ} {qType : Type*} [Fintype qType]
    (C : Matrix (Fin p) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (L : Matrix qType (Fin n) ℝ) :
    rankConditionA C A L ↔
      rawAlgebraic (complexify C) (complexify C * complexify A)
        (complexify L) (complexify L * complexify A) := by
  unfold rankConditionA
  rw [complexify_mul C A, complexify_mul L A]

-- 01.01.01.2 · 用原定理检查独立陈述的完整类型。
example : rankConditionA_iff_complex_statement := @rankConditionA_iff_complex

/-- 实数秩条件与复化矩阵上的原始秩条件相同（谱部分）。 -/
@[blueprint "observer.spectralLift"
  (title := /-- 01.01.01 §3.2 谱条件换域 -/)
  (statement := /-- 条件 (5b) 等价于先复化再相乘所得的谱条件，频率遍历整个 $\mathbb C$。 -/)
  (proof := /-- 对每个频率用复化与矩阵乘法交换，保留全称量词。 -/)
  (hasProof := true) (latexEnv := "theorem")]
theorem rankConditionB_iff_complex {p n : ℕ} {qType : Type*} [Fintype qType]
    (C : Matrix (Fin p) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (L : Matrix qType (Fin n) ℝ) :
    rankConditionB C A L ↔
      rawSpectral (complexify C) (complexify C * complexify A)
        (complexify L) (complexify L * complexify A) := by
  unfold rankConditionB
  rw [complexify_mul C A, complexify_mul L A]

-- 01.01.01.2 · 用原定理检查独立陈述的完整类型。
example : rankConditionB_iff_complex_statement := @rankConditionB_iff_complex

end Q1.Observer.Model
