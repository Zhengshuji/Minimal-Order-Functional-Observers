import Architect
import Mathlib

/-!
# 02.02 压缩坐标的定义

全列秩约化数据把第一压缩块写成 `H = X B`，其中 `X` 列满秩、`B` 行满秩；
`recoveredFreeRows` 用行对矩阵的内逆恢复自由行块。
-/

namespace Q1.Observer.Compression

open Matrix

variable {K : Type*} [Field K]

/-- 02.02.01.1：全列秩约化数据。
`H = X B`，`X` 列满秩（左逆 `XL`），`B` 行满秩（右逆 `C`）。 -/
@[blueprint "def.FullColumnRankReduction"
  (title := /-- 02.02.01 §3.1 全列秩约化数据 -/)
  (statement := /-- 约化数据由维数 $\omega$、矩阵 $X,B$、等式 $H=XB$、$X$ 的左逆 $X_L$ 与 $B$ 的右逆 $C$ 组成，并带有 $X_LX=1$、$BC=1$。 -/)
  (hasProof := false) (latexEnv := "definition")]
structure FullColumnRankReduction (K : Type*) [Field K] {q k : ℕ}
    (H : Matrix (Fin q) (Fin k) K) where
  omega : ℕ
  X : Matrix (Fin q) (Fin omega) K
  B : Matrix (Fin omega) (Fin k) K
  hH : H = X * B
  XL : Matrix (Fin omega) (Fin q) K
  hXL : XL * X = 1
  C : Matrix (Fin k) (Fin omega) K
  hBC : B * C = 1

/-- 由内逆恢复自由行：`R = [X_f B, G_f B] M_pair^†`。 -/
@[blueprint "def.recoveredFreeRows"
  (title := /-- 02.02.01 §3.6 自由行恢复 -/)
  (statement := /-- 给定自由行坐标块 $X_f,G_f$、行满秩因子 $B$ 与 $M_{\mathrm{pair}}$ 的内逆 $M^\dagger$，定义 $R=[X_fB,\ G_fB]M^\dagger$。 -/)
  (hasProof := false) (latexEnv := "definition")]
def recoveredFreeRows {r n k ω : ℕ}
    (Xf : Matrix (Fin r) (Fin ω) K) (Gf : Matrix (Fin r) (Fin ω) K)
    (B : Matrix (Fin ω) (Fin k) K) (Md : Matrix (Fin k ⊕ Fin k) (Fin n) K) :
    Matrix (Fin r) (Fin n) K :=
  Matrix.fromCols (Xf * B) (Gf * B) * Md

end Q1.Observer.Compression
