import Mathlib

/-!
## 数学记号对照

| 纸面 | Lean | 说明 |
|---|---|---|
| $\operatorname{bits}$ | `bitsInt`, `bitsRat`, `bitsMatrix`, `bitsMatrixInt`, `bitsFamily`, `bitsCommonDen`, `bitsPoly`, `bitsPolyInt` | 按数据类型分别定义 |
| $\operatorname{Bits}$ | `BitsInt`, `BitsRat`, `BitsMatrix`, `BitsMatrixInt`, `BitsFamily`, `BitsCommonDen`, `BitsPoly`, `BitsPolyInt` | 按数据类型分别定义 |
| $\mathcal L=\operatorname{bits}(A;C;L_0)$ | `inputBits A C L0` | 有理输入总位长 |
| $\mathcal L_{\mathrm{in}}=\operatorname{Bits}(A;C;L_0)$ | `inputMaxBits A C L0` | 有理输入最大分量位长 |
| $\operatorname{Add},\operatorname{Sub},\operatorname{Mul},\operatorname{Div}$ | `costAdd`, `costSub`, `costMul`, `costDiv` | Lean 取具体尺度 `a+b`, `a+b`, `a*b`, `a*b`；它们是接口的一种选取，不是可替换参数的通用模型 |

约定：`bitsInt` 用 `Nat.size` 实现 $\lceil\log_2(|z|+1)\rceil$；`bitsCommonDen`/`BitsCommonDen` 对任意整数 $d$ 定义，不强制 $d>0$。八类 `Bits≤bits` 中单个引理各自处理一类，`maxBits_le_sumBits` 只合取其中四类。
-/

namespace Q1.Complexity.InputEncoding

open Polynomial

/-- 整数总位长：`bits z = ⌈log₂(|z|+1)⌉`，在 Lean 中用 `Nat.size` 表示。 -/
def bitsInt (z : ℤ) : ℕ := z.natAbs.size

/-- 整数的最大分量位长与总位长相同。 -/
def BitsInt (z : ℤ) : ℕ := bitsInt z

/-- 既约有理数的总位长：分子与分母位长之和。 -/
def bitsRat (q : ℚ) : ℕ := bitsInt q.num + q.den.size

/-- 既约有理数的最大分量位长：分子、分母位长的最大值。 -/
def BitsRat (q : ℚ) : ℕ := max (bitsInt q.num) q.den.size

/-- 有理矩阵按条目求和的位长。空矩阵取 `0`。 -/
def bitsMatrix {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ) : ℕ :=
  ∑ i : Fin m, ∑ j : Fin n, bitsRat (M i j)

/-- 有理矩阵按条目的最大位长。空矩阵取 `0`。 -/
def BitsMatrix {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ) : ℕ :=
  Finset.univ.sup (fun i : Fin m =>
    Finset.univ.sup (fun j : Fin n => BitsRat (M i j)))

/-- 整数矩阵按条目求和的位长。 -/
def bitsMatrixInt {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) : ℕ :=
  ∑ i : Fin m, ∑ j : Fin n, bitsInt (M i j)

/-- 整数矩阵按条目的最大位长。 -/
def BitsMatrixInt {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) : ℕ :=
  Finset.univ.sup (fun i : Fin m =>
    Finset.univ.sup (fun j : Fin n => BitsInt (M i j)))

/-- 多组同尺寸有理矩阵的总位长。 -/
def bitsFamily {ι : Type*} [Fintype ι] {m n : ℕ}
    (X : ι → Matrix (Fin m) (Fin n) ℚ) : ℕ :=
  ∑ i, bitsMatrix (X i)

/-- 多组同尺寸有理矩阵的最大分量位长。 -/
def BitsFamily {ι : Type*} [Fintype ι] {m n : ℕ}
    (X : ι → Matrix (Fin m) (Fin n) ℚ) : ℕ :=
  Finset.univ.sup (fun i => BitsMatrix (X i))

/-- 共同分母表示 `X = X̂ / d` 的位长。 -/
def bitsCommonDen {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℤ) (d : ℤ) : ℕ :=
  bitsInt d + bitsMatrixInt X

/-- 共同分母表示的最大分量位长。 -/
def BitsCommonDen {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℤ) (d : ℤ) : ℕ :=
  max (BitsInt d) (BitsMatrixInt X)

/-- 有理系数多项式的总位长：非零系数位长之和。 -/
def bitsPoly (f : ℚ[X]) : ℕ :=
  f.support.sum (fun α => bitsRat (f.coeff α))

/-- 有理系数多项式的最大系数位长。 -/
def BitsPoly (f : ℚ[X]) : ℕ :=
  f.support.sup (fun α => BitsRat (f.coeff α))

/-- 整系数多项式的总位长。 -/
def bitsPolyInt (f : ℤ[X]) : ℕ :=
  f.support.sum (fun α => bitsInt (f.coeff α))

/-- 整系数多项式的最大系数位长。 -/
def BitsPolyInt (f : ℤ[X]) : ℕ :=
  f.support.sup (fun α => bitsInt (f.coeff α))

/-- 有理输入的总位长尺度 $\mathcal L=\operatorname{bits}(A;C;L_0)$。 -/
def inputBits {n p r0 : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (C : Matrix (Fin p) (Fin n) ℚ) (L0 : Matrix (Fin r0) (Fin n) ℚ) : ℕ :=
  bitsMatrix A + bitsMatrix C + bitsMatrix L0

/-- 有理输入的最大分量位长尺度 $\mathcal L_{\mathrm{in}}$。 -/
def inputMaxBits {n p r0 : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (C : Matrix (Fin p) (Fin n) ℚ) (L0 : Matrix (Fin r0) (Fin n) ℚ) : ℕ :=
  max (BitsMatrix A) (max (BitsMatrix C) (BitsMatrix L0))

/-- 位长不超过 `a`、`b` 的整数加法的成本接口。 -/
def costAdd (a b : ℕ) : ℕ := a + b

/-- 整数减法的成本接口。 -/
def costSub (a b : ℕ) : ℕ := a + b

/-- 整数乘法的成本接口。 -/
def costMul (a b : ℕ) : ℕ := a * b

/-- 整数带余除法的成本接口。 -/
def costDiv (a b : ℕ) : ℕ := a * b

end Q1.Complexity.InputEncoding

namespace Q1.Complexity.InputEncoding

/-- 成本由调用者指定。具体算法的时间界需要另证。 -/
structure CostModel where
  add : ℕ → ℕ → ℕ
  sub : ℕ → ℕ → ℕ
  mul : ℕ → ℕ → ℕ
  div : ℕ → ℕ → ℕ

def schoolbookScale : CostModel := ⟨costAdd, costSub, costMul, costDiv⟩

end Q1.Complexity.InputEncoding
