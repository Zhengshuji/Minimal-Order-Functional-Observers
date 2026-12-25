import Q1.Complexity.Rational.Definitions

/-!
# 02.05.02 系统结构数据：定义层

给定有理系统矩阵 `A, C, L₀`，把 02.05.01 的规范工具应用到观测矩阵、
核基和行基，定义出 `N、AN、H₀、H_{A,0}、M_pair、B_S、B_T、B_O、W₀、W_max`
等系统结构数据。这里只放接口定义；位长估计与复杂度在证明层。
-/

namespace Q1.Complexity.Rational.Systems

open Matrix
open Q1.Complexity.Rational
open Q1.Complexity.InputEncoding
open Q1.LinearAlgebra.RowCore
open scoped BigOperators

variable {n p r0 : ℕ}

/-- 观测矩阵块 `[C;CA]`，行按 `Fin (p+p)` 重排。 -/
noncomputable def observationBlock (A : Matrix (Fin n) (Fin n) ℚ)
    (C : Matrix (Fin p) (Fin n) ℚ) :
    Matrix (Fin (p + p)) (Fin n) ℚ :=
  Matrix.reindex finSumFinEquiv (Equiv.refl (Fin n)) (Matrix.fromRows C (C * A))

/-- `N` 的列数：观测块核空间的维数。 -/
noncomputable def observationKernelDim (A : Matrix (Fin n) (Fin n) ℚ)
    (C : Matrix (Fin p) (Fin n) ℚ) : ℕ :=
  Module.finrank ℚ ↥(LinearMap.ker (observationBlock A C).mulVecLin)

/-- `N = KernelBasis([C;CA])`。 -/
noncomputable def observationKernel (A : Matrix (Fin n) (Fin n) ℚ)
    (C : Matrix (Fin p) (Fin n) ℚ) :
    Matrix (Fin n) (Fin (observationKernelDim A C)) ℚ :=
  kernelBasis (observationBlock A C)

/-- `AN`。 -/
noncomputable def observationKernelShift (A : Matrix (Fin n) (Fin n) ℚ)
    (C : Matrix (Fin p) (Fin n) ℚ) :
    Matrix (Fin n) (Fin (observationKernelDim A C)) ℚ :=
  A * observationKernel A C

/-- `H₀ = L₀ N`。 -/
noncomputable def observationKernelH0 (A : Matrix (Fin n) (Fin n) ℚ)
    (C : Matrix (Fin p) (Fin n) ℚ) (L0 : Matrix (Fin r0) (Fin n) ℚ) :
    Matrix (Fin r0) (Fin (observationKernelDim A C)) ℚ :=
  L0 * observationKernel A C

/-- `H_{A,0} = L₀ A N`。 -/
noncomputable def observationKernelHA0 (A : Matrix (Fin n) (Fin n) ℚ)
    (C : Matrix (Fin p) (Fin n) ℚ) (L0 : Matrix (Fin r0) (Fin n) ℚ) :
    Matrix (Fin r0) (Fin (observationKernelDim A C)) ℚ :=
  L0 * observationKernelShift A C

/-- `M_pair = [N  AN]`，列按标准 `Fin (2r)` 重排。 -/
noncomputable def observationPairMatrix (A : Matrix (Fin n) (Fin n) ℚ)
    (C : Matrix (Fin p) (Fin n) ℚ) :
    Matrix (Fin n) (Fin (observationKernelDim A C + observationKernelDim A C)) ℚ :=
  Matrix.reindex (Equiv.refl (Fin n)) finSumFinEquiv
    (Matrix.fromCols (observationKernel A C) (observationKernelShift A C))

/-- `M_pair` 的广义逆 `M_pair⁻`。 -/
noncomputable def observationPairInverse (A : Matrix (Fin n) (Fin n) ℚ)
    (C : Matrix (Fin p) (Fin n) ℚ) :
    Matrix (Fin (observationKernelDim A C + observationKernelDim A C)) (Fin n) ℚ :=
  innerInverse (observationPairMatrix A C)

/-- `B_S = RowBasis(AN)`，即 `S = row(AN)` 的行基。 -/
noncomputable def observationS (A : Matrix (Fin n) (Fin n) ℚ)
    (C : Matrix (Fin p) (Fin n) ℚ) :=
  rowBasis (observationKernelShift A C)

/-- `B_T = RowBasis(M_pair)`，即 `T_pair = row(M_pair)` 的行基。 -/
noncomputable def observationT (A : Matrix (Fin n) (Fin n) ℚ)
    (C : Matrix (Fin p) (Fin n) ℚ) :=
  rowBasis (observationPairMatrix A C)

/-- 观测矩阵 `O = [C;CA;…;CA^{n-1}]`，行指标为 `(次数, 输出行)`。 -/
noncomputable def observationMatrix (A : Matrix (Fin n) (Fin n) ℚ)
    (C : Matrix (Fin p) (Fin n) ℚ) : Matrix (Fin n × Fin p) (Fin n) ℚ :=
  fun i j => (C * A ^ (i.1 : ℕ)) i.2 j

/-- `B_O = RowBasis(O)`。 -/
noncomputable def observationPolynomialBasis (A : Matrix (Fin n) (Fin n) ℚ)
    (C : Matrix (Fin p) (Fin n) ℚ) :=
  rowBasis (observationMatrix A C)

/-- `W₀` 的行基：取 `row(L₀ M_pair)` 的行基。 -/
noncomputable def observationW0 (A : Matrix (Fin n) (Fin n) ℚ)
    (C : Matrix (Fin p) (Fin n) ℚ) (L0 : Matrix (Fin r0) (Fin n) ℚ) :=
  rowBasis (L0 * observationPairMatrix A C)

/-- `W_max` 的行基：取 `row(B_O M_pair)` 的行基。 -/
noncomputable def observationWmax (A : Matrix (Fin n) (Fin n) ℚ)
    (C : Matrix (Fin p) (Fin n) ℚ) :=
  rowBasis ((observationPolynomialBasis A C) * observationPairMatrix A C)

/-- 系统结构数据组 `D_sys`。各字段默认取上面定义的规范矩阵。 -/
structure SystemData (A : Matrix (Fin n) (Fin n) ℚ)
    (C : Matrix (Fin p) (Fin n) ℚ) (L0 : Matrix (Fin r0) (Fin n) ℚ) where
  N : Matrix (Fin n) (Fin (observationKernelDim A C)) ℚ := observationKernel A C
  AN : Matrix (Fin n) (Fin (observationKernelDim A C)) ℚ := observationKernelShift A C
  H0 : Matrix (Fin r0) (Fin (observationKernelDim A C)) ℚ := observationKernelH0 A C L0
  HA0 : Matrix (Fin r0) (Fin (observationKernelDim A C)) ℚ := observationKernelHA0 A C L0
  Mpair : Matrix (Fin n)
      (Fin (observationKernelDim A C + observationKernelDim A C)) ℚ :=
    observationPairMatrix A C
  MpairInv : Matrix (Fin (observationKernelDim A C + observationKernelDim A C))
      (Fin n) ℚ := observationPairInverse A C
  BS : Matrix (Fin (Module.finrank ℚ ↥(rowSpace (observationKernelShift A C))))
      (Fin (observationKernelDim A C)) ℚ := observationS A C
  BT : Matrix (Fin (Module.finrank ℚ ↥(rowSpace (observationPairMatrix A C))))
      (Fin (observationKernelDim A C + observationKernelDim A C)) ℚ := observationT A C
  BO : Matrix (Fin (Module.finrank ℚ ↥(rowSpace (observationMatrix A C)))) (Fin n) ℚ :=
    observationPolynomialBasis A C
  W0 : Matrix (Fin (Module.finrank ℚ ↥(rowSpace (L0 * observationPairMatrix A C))))
      (Fin (observationKernelDim A C + observationKernelDim A C)) ℚ :=
    observationW0 A C L0
  Wmax : Matrix (Fin (Module.finrank ℚ ↥(rowSpace
      (observationPolynomialBasis A C * observationPairMatrix A C))))
      (Fin (observationKernelDim A C + observationKernelDim A C)) ℚ :=
    observationWmax A C

/-- `D_sys` 的默认实例。 -/
@[blueprint "def.systemData"
  (title := /-- 02.05.02 §3.1 系统结构数据 -/)
  (statement := /-- 给定有理系统矩阵 $A,C,L_0$，令 $N=\operatorname{KernelBasis}([C;CA])$，并定义 $AN$、$H_0=L_0N$、$H_{A,0}=L_0AN$、$M_{\mathrm{pair}}=[N\ AN]$、$M_{\mathrm{pair}}^{-}$、$B_S=\operatorname{RowBasis}(AN)$、$B_T=\operatorname{RowBasis}(M_{\mathrm{pair}})$、$B_O=\operatorname{RowBasis}(O)$、$W_0$ 与 $W_{\max}$；将这些矩阵组成的系统结构数据记为 $D_{\mathrm{sys}}$。 -/)
  (hasProof := false) (latexEnv := "definition")]
noncomputable def systemData (A : Matrix (Fin n) (Fin n) ℚ)
    (C : Matrix (Fin p) (Fin n) ℚ) (L0 : Matrix (Fin r0) (Fin n) ℚ) :
    SystemData A C L0 := {}

end Q1.Complexity.Rational.Systems
