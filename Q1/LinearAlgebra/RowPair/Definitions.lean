import Architect
import Q1.LinearAlgebra.RowCore.Definitions

/-!
# 02.01.02 子空间表示与投影条件：定义

行对映射 `ρ(u) = (uN, uAN)`、行对子空间、压缩行对空间 `W` 与投影
`π₁, π₂, π_λ, π_∞`。
-/

namespace Q1.LinearAlgebra.RowPair

open Matrix

variable {K : Type*} [Field K]

/-- 行对映射 `ρ(u) = (u N, u A N)`。 -/
@[blueprint "def.pairRowMap"
  (title := /-- 02.01.02 §3.1 行对映射 -/)
  (statement := /-- 定义线性映射 $\rho(u)=(uN,uAN)$。 -/)
  (hasProof := false) (latexEnv := "definition")]
def pairRowMap {n k : Type*} [Fintype n] [Fintype k]
    (N : Matrix n k K) (A : Matrix n n K) :
    (n → K) →ₗ[K] ((k → K) × (k → K)) :=
  (Matrix.vecMulLinear N).prod (Matrix.vecMulLinear (A * N))

/-- 行对子空间 `T_pair = row [H, A N]`（乘积坐标）。 -/
@[blueprint "def.pairRowSpace"
  (title := /-- 02.01.02 §3.2 行对子空间 -/)
  (statement := /-- 定义 $\mathcal T_{\mathrm{pair}}$ 为行对 $(H,H_A)$ 的各行所张成的子空间。 -/)
  (hasProof := false) (latexEnv := "definition")]
abbrev pairRowSpace {q k : Type*} [Fintype q] [Fintype k]
    (H HA : Matrix q k K) : Submodule K ((k → K) × (k → K)) :=
  Submodule.span K (Set.range (fun i : q => (H i, HA i)))

/-- 行对子空间 `T_pair` 的 `N, A` 形式。 -/
@[blueprint "def.pairSpace"
  (title := /-- 02.01.02 §3.2 行对空间 -/)
  (statement := /-- 定义 $\mathcal T_{\mathrm{pair}}=\operatorname{row}[N,AN]$。 -/)
  (hasProof := false) (latexEnv := "definition")]
abbrev pairSpace {n k : Type*} [Fintype n] [Fintype k]
    (N : Matrix n k K) (A : Matrix n n K) : Submodule K ((k → K) × (k → K)) :=
  pairRowSpace N (A * N)

/-- 第一投影 `π₁`。 -/
@[blueprint "def.pi1"
  (title := /-- 02.01.02 §3.3 第一投影 -/)
  (statement := /-- 对行对空间 $W$，定义 $\pi_1(W)$ 为 $(h,g)\mapsto h$ 的像。 -/)
  (hasProof := false) (latexEnv := "definition")]
def pi1 {F G : Type*} [AddCommGroup F] [Module K F] [AddCommGroup G] [Module K G]
    (W : Submodule K (F × G)) : Submodule K F :=
  W.map (LinearMap.fst K F G)

/-- 第二投影 `π₂`。 -/
@[blueprint "def.pi2"
  (title := /-- 02.01.02 §3.3 第二投影 -/)
  (statement := /-- 对行对空间 $W$，定义 $\pi_2(W)$ 为 $(h,g)\mapsto g$ 的像。 -/)
  (hasProof := false) (latexEnv := "definition")]
def pi2 {F G : Type*} [AddCommGroup F] [Module K F] [AddCommGroup G] [Module K G]
    (W : Submodule K (F × G)) : Submodule K G :=
  W.map (LinearMap.snd K F G)

/-- 方向 `λ` 的投影 `π_λ(h,g) = λ h - g`。 -/
@[blueprint "def.piLam"
  (title := /-- 02.01.02 §3.3 频率投影 -/)
  (statement := /-- 对 $(h,g)$ 与 $\lambda$，定义 $\pi_\lambda(W)$ 为 $(h,g)\mapsto\lambda h-g$ 的像。 -/)
  (hasProof := false) (latexEnv := "definition")]
def piLam {F : Type*} [AddCommGroup F] [Module K F]
    (lam : K) (W : Submodule K (F × F)) : Submodule K F :=
  W.map (lam • LinearMap.fst K F F - LinearMap.snd K F F)

/-- 无穷远投影 `π_∞ := π₁`。 -/
@[blueprint "def.piInf"
  (title := /-- 02.01.02 §3.3 无穷远投影 -/)
  (statement := /-- 约定 $\pi_\infty=\pi_1$。 -/)
  (hasProof := false) (latexEnv := "definition")]
abbrev piInf {F G : Type*} [AddCommGroup F] [Module K F] [AddCommGroup G] [Module K G]
    (W : Submodule K (F × G)) : Submodule K F :=
  pi1 W

/-- 压缩行对空间 `W = row(ρ(L)) = row [L N, L A N]`。 -/
@[blueprint "def.compressedPairSpace"
  (title := /-- 02.01.02 §3.2 压缩行对空间 -/)
  (statement := /-- 定义 $W=\operatorname{row}(\rho(L))=\operatorname{row}[LN,LAN]$。 -/)
  (hasProof := false) (latexEnv := "definition")]
def compressedPairSpace {q n k : Type*} [Fintype q] [Fintype n] [Fintype k]
    (L : Matrix q n K) (N : Matrix n k K) (A : Matrix n n K) :
    Submodule K ((k → K) × (k → K)) :=
  pairRowSpace (L * N) ((L * A) * N)

/-- `U = π₁(W)`。 -/
@[blueprint "def.projectionU"
  (title := /-- 02.01.02 §3.4 投影空间 -/)
  (statement := /-- 定义 $U=\pi_1(W)$。 -/)
  (hasProof := false) (latexEnv := "definition")]
def projectionU {q n k : Type*} [Fintype q] [Fintype n] [Fintype k]
    (L : Matrix q n K) (N : Matrix n k K) (A : Matrix n n K) :
    Submodule K (k → K) :=
  pi1 (compressedPairSpace L N A)

end Q1.LinearAlgebra.RowPair
