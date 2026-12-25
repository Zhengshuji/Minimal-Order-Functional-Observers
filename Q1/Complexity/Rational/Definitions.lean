import Mathlib
import Q1.Complexity.InputEncoding.Definitions
import Q1.LinearAlgebra.RowCore.Definitions

/-!
# Section 02.05 有理线性代数：公共定义

这是 `02.05` 位复杂度理论包的基础层。先放有理矩阵的行分母、逐行清分母等
公共对象；构造工具的实现与复杂度证明随后分批加入。
-/

namespace Q1.Complexity.Rational

open Matrix
open Q1.Complexity.InputEncoding
open Q1.LinearAlgebra.RowCore
open scoped BigOperators

/-- 第 `i` 行所有分母的最小公倍数。 -/
noncomputable def rowDen {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ) (i : Fin m) : ℕ :=
  Finset.univ.lcm (fun j : Fin n => (M i j).den)

/-- 逐行清分母：第 `i` 行乘以 `rowDen M i` 后的整数矩阵。 -/
noncomputable def rowClear {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ) :
    Matrix (Fin m) (Fin n) ℤ :=
  fun i j => (M i j).num * ((rowDen M i / (M i j).den : ℕ) : ℤ)

/-! ### 规范工具的部分实现

以下是九个规范工具中不依赖复杂消元构造的五个：行基、核基、和空间基、
交空间基与线性方程求解。`RankFactor`、`InnerInverse`、`BasisExtension`、
`QuotientBasis` 的构造和复杂度界在后续批次补齐。
-/

variable {K : Type*} [Field K]

/-- 行空间的基准矩阵：从原矩阵的行向量中选取行空间的一组基。 -/
@[blueprint "def.rationalRowBasis"
  (title := /-- 02.05.01 §3.1 行基 -/)
  (statement := /-- 对任一矩阵，取行空间的一组有限基，把每个基向量按行排成矩阵。 -/)
  (hasProof := false) (latexEnv := "definition")]
noncomputable def rowBasis {m : Type*} [Fintype m] {n : ℕ} (M : Matrix m (Fin n) K) :
    Matrix (Fin (Module.finrank K ↥(rowSpace M))) (Fin n) K :=
  let f := Classical.choose
    (Submodule.exists_fun_fin_finrank_span_eq (K := K)
      (Set.range (fun i : m => M i)))
  fun i => f i

/-- 核空间的基准矩阵：取核的一组有限基，把每个基向量排成一列。 -/
@[blueprint "def.rationalKernelBasis"
  (title := /-- 02.05.01 §3.1 核基 -/)
  (statement := /-- 对任一矩阵，取核空间的一组有限基，把每个基向量排成一列。 -/)
  (hasProof := false) (latexEnv := "definition")]
noncomputable def kernelBasis {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) :
    Matrix (Fin n) (Fin (Module.finrank K ↥(LinearMap.ker M.mulVecLin))) K :=
  fun i j => (Module.finBasis K ↥(LinearMap.ker M.mulVecLin) j).1 i

/-- 两个矩阵行空间之和的行基：直接对纵向拼接 `[A;B]` 取行基。 -/
@[blueprint "def.rationalSumBasis"
  (title := /-- 02.05.01 §3.1 和空间基 -/)
  (statement := /-- 对纵向拼接的矩阵取行空间基，得到两个矩阵行空间之和的一组行基。 -/)
  (hasProof := false) (latexEnv := "definition")]
noncomputable def sumBasis {mA mB n : ℕ}
    (A : Matrix (Fin mA) (Fin n) K) (B : Matrix (Fin mB) (Fin n) K) :=
  rowBasis (Matrix.fromRows A B)

/-- 两个矩阵行空间之交的行基。 -/
@[blueprint "def.rationalIntersectionBasis"
  (title := /-- 02.05.01 §3.1 交空间基 -/)
  (statement := /-- 取两个矩阵行空间之交的一组有限基，将其基向量按行排成矩阵。 -/)
  (hasProof := false) (latexEnv := "definition")]
noncomputable def intersectionBasis {mA mB n : ℕ}
    (A : Matrix (Fin mA) (Fin n) K) (B : Matrix (Fin mB) (Fin n) K) :
    Matrix (Fin (Module.finrank K ↥(rowSpace A ⊓ rowSpace B))) (Fin n) K :=
  fun i => (Module.finBasis K ↥(rowSpace A ⊓ rowSpace B) i).1

/-- 秩分解工具的显式选择：`H = X B`，其中 `B` 是行空间基，`X` 是
由行空间包含关系在 `Classical.choose` 下选取的系数矩阵。 -/
@[blueprint "def.rationalRankFactor"
  (title := /-- 02.05.01 §3.1 秩分解 -/)
  (statement := /-- 定义秩分解工具的 Lean 接口：以行基为第二因子，在存在左因子时选取一个，否则返回零因子；其正确性由后续命题证明。 -/)
  (hasProof := false) (latexEnv := "definition")]
noncomputable def rankFactor {q : Type*} [Fintype q] [DecidableEq q] {k : ℕ}
    (H : Matrix q (Fin k) K) :
    Matrix q (Fin (Module.finrank K ↥(rowSpace H))) K ×
    Matrix (Fin (Module.finrank K ↥(rowSpace H))) (Fin k) K := by
  classical
  let B : Matrix (Fin (Module.finrank K ↥(rowSpace H))) (Fin k) K := rowBasis H
  exact if h : ∃ X : Matrix q (Fin (Module.finrank K ↥(rowSpace H))) K,
      H = X * B then
    (Classical.choose h, B)
  else
    (0, B)

/-- 行满秩矩阵的基扩张工具：在存在可逆行满秩扩张时选取一个，否则取零矩阵。
具体的存在性与可逆性在证明层验证。 -/
@[blueprint "def.rationalBasisExtension"
  (title := /-- 02.05.01 §3.1 基扩张 -/)
  (statement := /-- 定义基扩张工具的 Lean 接口：在存在前 r 行等于给定 R 的可逆矩阵时选取一个，否则返回零矩阵。 -/)
  (hasProof := false) (latexEnv := "definition")]
noncomputable def basisExtension {r n : ℕ} (R : Matrix (Fin r) (Fin n) K)
    (hrn : r ≤ n) : Matrix (Fin n) (Fin n) K := by
  classical
  exact if h : ∃ B : Matrix (Fin n) (Fin n) K,
      B.det ≠ 0 ∧ ∀ i : Fin r, B (Fin.castLE hrn i) = R i then
    Classical.choose h
  else
    0

/-- 广义逆工具：在存在 `M G M = M` 的解时选择一个，否则取零矩阵。 -/
@[blueprint "def.rationalInnerInverse"
  (title := /-- 02.05.01 §3.1 广义逆 -/)
  (statement := /-- 定义广义逆工具的 Lean 接口：在存在满足 MGM=M 的矩阵时选取一个，否则返回零矩阵。 -/)
  (hasProof := false) (latexEnv := "definition")]
noncomputable def innerInverse {q k : ℕ} (M : Matrix (Fin q) (Fin k) K) :
    Matrix (Fin k) (Fin q) K := by
  classical
  exact if h : ∃ G : Matrix (Fin k) (Fin q) K, M * G * M = M then
    Classical.choose h
  else
    0

/-- 商空间基工具：在存在一组属于 `W` 且与 `W₀` 互补的向量时选取该矩阵，
否则取零矩阵。存在性与互补性在证明层验证。 -/
@[blueprint "def.rationalQuotientBasis"
  (title := /-- 02.05.01 §3.1 商空间基 -/)
  (statement := /-- 定义商空间基工具的 Lean 接口：在存在 W 内与 W₀ 互补的向量组时选取一个，否则返回零矩阵。 -/)
  (hasProof := false) (latexEnv := "definition")]
noncomputable def quotientBasis {n : ℕ} (W0 W : Submodule K (Fin n → K)) :
    Matrix (Fin (Module.finrank K ↥W - Module.finrank K ↥W0)) (Fin n) K := by
  classical
  exact if h : ∃ D : Matrix (Fin (Module.finrank K ↥W - Module.finrank K ↥W0))
      (Fin n) K,
      (∀ i, D i ∈ W) ∧
      Submodule.span K (Set.range D) ⊔ W0 = W ∧
      Submodule.span K (Set.range D) ⊓ W0 = ⊥ then
    Classical.choose h
  else
    0

/-- 线性方程 `A x = b` 的一个解；无解时返回 `none`。 -/
@[blueprint "def.rationalSolveLinear"
  (title := /-- 02.05.01 §3.1 线性方程工具 -/)
  (statement := /-- 对线性方程 Ax=b，有解时返回一个解，无解时返回 none。 -/)
  (hasProof := false) (latexEnv := "definition")]
noncomputable def solveLinear {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) : Option (Fin n → K) :=
  by
    classical
    exact if h : ∃ x : Fin n → K, A.mulVec x = b then
      some (Classical.choose h)
    else
      none

end Q1.Complexity.Rational
