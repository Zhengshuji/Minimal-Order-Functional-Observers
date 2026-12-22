import Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.R01_01_02_InputEncoding.Definitions

namespace Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.InputEncoding

open Polynomial

/--
01.01.02.4 整数的最大分量位长不超过总位长。

纸面：$\operatorname{Bits}(z)\le\operatorname{bits}(z)$。
形式化约定：`BitsInt z := bitsInt z`，两者在整数上相同。
覆盖：仅整数一类数据类型。
-/
abbrev BitsInt_le_bitsInt_statement : Prop :=
  ∀ (z : ℤ),
    BitsInt z ≤ bitsInt z

/--
01.01.02.4 有理数的最大分量位长不超过总位长。

纸面：$\operatorname{Bits}(q)\le\operatorname{bits}(q)$，$q$ 为既约分数。
形式化约定：`bitsRat q = bitsInt q.num + q.den.size`，`BitsRat q = max (bitsInt q.num) q.den.size`。
覆盖：仅有理数一类数据类型。
-/
abbrev BitsRat_le_bitsRat_statement : Prop :=
  ∀ (q : ℚ),
    BitsRat q ≤ bitsRat q

/--
01.01.02.4 有理矩阵的最大分量位长不超过总位长。

纸面：$\operatorname{Bits}(M)\le\operatorname{bits}(M)$。
形式化约定：`bitsMatrix` 对全部条目求和，`BitsMatrix` 取条目最大位长；空矩阵两者均为 0。
覆盖：仅有理矩阵。
-/
abbrev BitsMatrix_le_bitsMatrix_statement : Prop :=
  ∀ {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ),
    BitsMatrix M ≤ bitsMatrix M

/--
01.01.02.4 整数矩阵的最大分量位长不超过总位长。

纸面：$\operatorname{Bits}(M)\le\operatorname{bits}(M)$。
形式化约定：`bitsMatrixInt` 对全部条目求和，`BitsMatrixInt` 取条目最大位长；空矩阵两者均为 0。
覆盖：仅整数矩阵。
-/
abbrev BitsMatrixInt_le_bitsMatrixInt_statement : Prop :=
  ∀ {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ),
    BitsMatrixInt M ≤ bitsMatrixInt M

/--
01.01.02.4 有限族矩阵的最大分量位长不超过总位长。

纸面：对多组矩阵 $X_1,\dots,X_s$，有 $\operatorname{Bits}(X_1;\dots;X_s)\le\operatorname{bits}(X_1;\dots;X_s)$。
形式化约定：`BitsFamily X` 取各矩阵最大分量位长的最大值，`bitsFamily X` 取各矩阵总位长之和；索引类型为任意有限类型。
覆盖：仅有理矩阵族。
-/
abbrev BitsFamily_le_bitsFamily_statement : Prop :=
  ∀ {ι : Type*} [Fintype ι] {m n : ℕ}
    (X : ι → Matrix (Fin m) (Fin n) ℚ),
    BitsFamily X ≤ bitsFamily X

/--
01.01.02.4 共同分母表示的最大分量位长不超过总位长。

纸面：对 $X=\hat X/d$（$X$ 为有理矩阵、$\hat X$ 为整数矩阵、$d>0$），有 $\operatorname{Bits}(X;d)\le\operatorname{bits}(X;d)$。
形式化约定：`bitsCommonDen X d = bitsInt d + bitsMatrixInt X`，`BitsCommonDen X d = max (BitsInt d) (BitsMatrixInt X)`；Lean 对任意整数 $d$ 陈述，不要求 $d>0$，比纸面范围更宽。
覆盖：仅共同分母表示一类。
-/
abbrev BitsCommonDen_le_bitsCommonDen_statement : Prop :=
  ∀ {m n : ℕ}
    (X : Matrix (Fin m) (Fin n) ℤ) (d : ℤ),
    BitsCommonDen X d ≤ bitsCommonDen X d

/--
01.01.02.4 有理系数多项式的最大系数位长不超过总位长。

纸面：$\operatorname{Bits}(f)\le\operatorname{bits}(f)$。
形式化约定：只对合并同类项后的非零系数求和/取最大值；零多项式的位长按 0 处理。
覆盖：仅有理系数多项式。
-/
abbrev BitsPoly_le_bitsPoly_statement : Prop :=
  ∀ (f : ℚ[X]),
    BitsPoly f ≤ bitsPoly f

/--
01.01.02.4 整系数多项式的最大系数位长不超过总位长。

纸面：$\operatorname{Bits}(f)\le\operatorname{bits}(f)$。
形式化约定：只对非零系数求和/取最大值；零多项式的位长按 0 处理。
覆盖：仅整系数多项式。
-/
abbrev BitsPolyInt_le_bitsPolyInt_statement : Prop :=
  ∀ (f : ℤ[X]),
    BitsPolyInt f ≤ bitsPolyInt f

/--
01.01.02.4 四类数据类型的最大分量位长不超过总位长（汇总）。

纸面 §3.4 对八类数据分别断言 $\operatorname{Bits}\le\operatorname{bits}$。
形式化约定：本声明只给出四类的合取：有理矩阵、整数矩阵、共同分母表示、有理多项式。
覆盖：仅汇总四类；其余类型由各自的 `_le_` 引理覆盖。
-/
abbrev maxBits_le_sumBits_statement : Prop :=
  ∀ {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ)
    (Z : Matrix (Fin m) (Fin n) ℤ) (d : ℤ) (f : ℚ[X]),
    BitsMatrix M ≤ bitsMatrix M ∧
      BitsMatrixInt Z ≤ bitsMatrixInt Z ∧
      BitsCommonDen Z d ≤ bitsCommonDen Z d ∧
      BitsPoly f ≤ bitsPoly f

/--
01.01.02.5 输入位长尺度的基本比较。

纸面：$n\ge1$ 时 $n\le n^2\le\mathcal L$，$\mathcal L_{\mathrm{in}}\le\mathcal L\le2(n^2+pn+r_0n)\mathcal L_{\mathrm{in}}$，其中 $\mathcal L=\operatorname{bits}(A;C;L_0)$、$\mathcal L_{\mathrm{in}}=\operatorname{Bits}(A;C;L_0)$。
形式化约定：`inputBits A C L0` 对应 $\mathcal L$，`inputMaxBits A C L0` 对应 $\mathcal L_{\mathrm{in}}$；$A,C,L_0$ 为有理矩阵。
覆盖：只对有理输入；不含编码长度与机器代价。
-/
abbrev inputScaleBounds_statement : Prop :=
  ∀ {n p r0 : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℚ) (C : Matrix (Fin p) (Fin n) ℚ)
    (L0 : Matrix (Fin r0) (Fin n) ℚ),
    n ≤ n * n ∧ n * n ≤ inputBits A C L0 ∧
      inputMaxBits A C L0 ≤ inputBits A C L0 ∧
      inputBits A C L0 ≤
        2 * (n * n + p * n + r0 * n) * inputMaxBits A C L0

end Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.InputEncoding
