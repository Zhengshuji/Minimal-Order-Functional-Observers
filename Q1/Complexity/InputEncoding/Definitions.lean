import Architect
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
@[blueprint "def.bitsInt"
  (title := /-- 01.01.02 §3.1 整数位长 -/)
  (statement := /-- 取绝对值的二进制位长，零的位长约定为零。 -/)
  (hasProof := false) (latexEnv := "definition")]
def bitsInt (z : ℤ) : ℕ := z.natAbs.size

/-- 整数的最大分量位长与总位长相同。 -/
@[blueprint "def.maxBitsInt"
  (title := /-- 01.01.02 §3.2 整数最大分量 -/)
  (statement := /-- 整数仅有一个分量，其最大位长即整数位长。 -/)
  (hasProof := false) (latexEnv := "definition")]
def BitsInt (z : ℤ) : ℕ := bitsInt z

/-- 既约有理数的总位长：分子与分母位长之和。 -/
@[blueprint "def.bitsRat"
  (title := /-- 01.01.02 §3.1 有理数位长 -/)
  (statement := /-- 既约分子绝对值与正分母的二进制位长之和。 -/)
  (hasProof := false) (latexEnv := "definition")]
def bitsRat (q : ℚ) : ℕ := bitsInt q.num + q.den.size

/-- 既约有理数的最大分量位长：分子、分母位长的最大值。 -/
@[blueprint "def.maxBitsRat"
  (title := /-- 01.01.02 §3.2 有理数最大分量 -/)
  (statement := /-- 取既约分子绝对值和正分母位长的较大者。 -/)
  (hasProof := false) (latexEnv := "definition")]
def BitsRat (q : ℚ) : ℕ := max (bitsInt q.num) q.den.size

/-- 有理矩阵按条目求和的位长。空矩阵取 `0`。 -/
@[blueprint "def.bitsMatrix"
  (title := /-- 01.01.02 §3.1 有理矩阵总位长 -/)
  (statement := /-- 取各元素的既约分子和分母的位长之和，空族取零。 -/)
  (hasProof := false) (latexEnv := "definition")]
def bitsMatrix {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ) : ℕ :=
  ∑ i : Fin m, ∑ j : Fin n, bitsRat (M i j)

/-- 有理矩阵按条目的最大位长。空矩阵取 `0`。 -/
@[blueprint "def.maxBitsMatrix"
  (title := /-- 01.01.02 §3.2 有理矩阵最大分量位长 -/)
  (statement := /-- 取各元素的既约分子和分母的位长的最大值，空族取零。 -/)
  (hasProof := false) (latexEnv := "definition")]
def BitsMatrix {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ) : ℕ :=
  Finset.univ.sup (fun i : Fin m =>
    Finset.univ.sup (fun j : Fin n => BitsRat (M i j)))

/-- 整数矩阵按条目求和的位长。 -/
@[blueprint "def.bitsMatrixInt"
  (title := /-- 01.01.02 §3.1 整数矩阵总位长 -/)
  (statement := /-- 取全部整数元素的位长之和，空族取零。 -/)
  (hasProof := false) (latexEnv := "definition")]
def bitsMatrixInt {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) : ℕ :=
  ∑ i : Fin m, ∑ j : Fin n, bitsInt (M i j)

/-- 整数矩阵按条目的最大位长。 -/
@[blueprint "def.maxBitsMatrixInt"
  (title := /-- 01.01.02 §3.2 整数矩阵最大分量位长 -/)
  (statement := /-- 取全部整数元素的位长的最大值，空族取零。 -/)
  (hasProof := false) (latexEnv := "definition")]
def BitsMatrixInt {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) : ℕ :=
  Finset.univ.sup (fun i : Fin m =>
    Finset.univ.sup (fun j : Fin n => BitsInt (M i j)))

/-- 多组同尺寸有理矩阵的总位长。 -/
@[blueprint "def.bitsFamily"
  (title := /-- 01.01.02 §3.1 有限矩阵族总位长 -/)
  (statement := /-- 取各有理矩阵中全部既约分子和分母的位长之和，空族取零。 -/)
  (hasProof := false) (latexEnv := "definition")]
def bitsFamily {ι : Type*} [Fintype ι] {m n : ℕ}
    (X : ι → Matrix (Fin m) (Fin n) ℚ) : ℕ :=
  ∑ i, bitsMatrix (X i)

/-- 多组同尺寸有理矩阵的最大分量位长。 -/
@[blueprint "def.maxBitsFamily"
  (title := /-- 01.01.02 §3.2 有限矩阵族最大分量位长 -/)
  (statement := /-- 取各有理矩阵中全部既约分子和分母的位长的最大值，空族取零。 -/)
  (hasProof := false) (latexEnv := "definition")]
def BitsFamily {ι : Type*} [Fintype ι] {m n : ℕ}
    (X : ι → Matrix (Fin m) (Fin n) ℚ) : ℕ :=
  Finset.univ.sup (fun i => BitsMatrix (X i))

/-- 共同分母表示 `X = X̂ / d` 的位长。 -/
@[blueprint "def.bitsCommonDen"
  (title := /-- 01.01.02 §3.1 公共分母编码总位长 -/)
  (statement := /-- 取整数分母和整数矩阵所有元素的位长之和，空族取零。 -/)
  (hasProof := false) (latexEnv := "definition")]
def bitsCommonDen {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℤ) (d : ℤ) : ℕ :=
  bitsInt d + bitsMatrixInt X

/-- 共同分母表示的最大分量位长。 -/
@[blueprint "def.maxBitsCommonDen"
  (title := /-- 01.01.02 §3.2 公共分母编码最大分量位长 -/)
  (statement := /-- 取整数分母和整数矩阵所有元素的位长的最大值，空族取零。 -/)
  (hasProof := false) (latexEnv := "definition")]
def BitsCommonDen {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℤ) (d : ℤ) : ℕ :=
  max (BitsInt d) (BitsMatrixInt X)

/-- 有理系数多项式的总位长：非零系数位长之和。 -/
@[blueprint "def.bitsPoly"
  (title := /-- 01.01.02 §3.1 有理多项式总位长 -/)
  (statement := /-- 取非零系数的既约分子和分母的位长之和，空族取零。 -/)
  (hasProof := false) (latexEnv := "definition")]
def bitsPoly (f : ℚ[X]) : ℕ :=
  f.support.sum (fun α => bitsRat (f.coeff α))

/-- 有理系数多项式的最大系数位长。 -/
@[blueprint "def.maxBitsPoly"
  (title := /-- 01.01.02 §3.2 有理多项式最大分量位长 -/)
  (statement := /-- 取非零系数的既约分子和分母的位长的最大值，空族取零。 -/)
  (hasProof := false) (latexEnv := "definition")]
def BitsPoly (f : ℚ[X]) : ℕ :=
  f.support.sup (fun α => BitsRat (f.coeff α))

/-- 整系数多项式的总位长。 -/
@[blueprint "def.bitsPolyInt"
  (title := /-- 01.01.02 §3.1 整系数多项式总位长 -/)
  (statement := /-- 取非零整数系数的位长之和，空族取零。 -/)
  (hasProof := false) (latexEnv := "definition")]
def bitsPolyInt (f : ℤ[X]) : ℕ :=
  f.support.sum (fun α => bitsInt (f.coeff α))

/-- 整系数多项式的最大系数位长。 -/
@[blueprint "def.maxBitsPolyInt"
  (title := /-- 01.01.02 §3.2 整系数多项式最大分量位长 -/)
  (statement := /-- 取非零整数系数的位长的最大值，空族取零。 -/)
  (hasProof := false) (latexEnv := "definition")]
def BitsPolyInt (f : ℤ[X]) : ℕ :=
  f.support.sup (fun α => bitsInt (f.coeff α))

/-- 有理输入的总位长尺度 $\mathcal L=\operatorname{bits}(A;C;L_0)$。 -/
@[blueprint "def.inputBits"
  (title := /-- 01.01.02 §3.3 输入总位长 -/)
  (statement := /-- $\mathcal L$ 为有理矩阵 $A,C,L_0$ 全部元素的位长之和。 -/)
  (hasProof := false) (latexEnv := "definition")]
def inputBits {n p r0 : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (C : Matrix (Fin p) (Fin n) ℚ) (L0 : Matrix (Fin r0) (Fin n) ℚ) : ℕ :=
  bitsMatrix A + bitsMatrix C + bitsMatrix L0

/-- 有理输入的最大分量位长尺度 $\mathcal L_{\mathrm{in}}$。 -/
@[blueprint "def.inputMaxBits"
  (title := /-- 01.01.02 §3.3 输入最大位长 -/)
  (statement := /-- $B$ 为所有既约分子与分母位长的最大值，空族取零。 -/)
  (hasProof := false) (latexEnv := "definition")]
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
@[blueprint "def.CostModel"
  (title := /-- 01.01.02 §3.6 整数运算成本 -/)
  (statement := /-- 为整数加、减、乘、带余除法各指定一个以两个输入位长为参数的自然数函数。 -/)
  (hasProof := false) (latexEnv := "definition")]
structure CostModel where
  add : ℕ → ℕ → ℕ
  sub : ℕ → ℕ → ℕ
  mul : ℕ → ℕ → ℕ
  div : ℕ → ℕ → ℕ

@[blueprint "def.schoolbookScale"
  (title := /-- 01.01.02 §3.6 基本运算尺度 -/)
  (statement := /-- 位长 $a,b$ 的加减取尺度 $a+b$，乘除取 $ab$。这是尺度约定，具体机器复杂度须另证。 -/)
  (hasProof := false) (latexEnv := "definition")]
def schoolbookScale : CostModel := ⟨costAdd, costSub, costMul, costDiv⟩

end Q1.Complexity.InputEncoding
