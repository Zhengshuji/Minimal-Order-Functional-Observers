import Architect
import Q1.Observer.Compression.Statements
import Q1.LinearAlgebra.Compression.Proofs.Algebraic
import Q1.LinearAlgebra.Compression.Proofs.Inverse

/-!
# 02.02.01 全列秩矩阵束压缩：证明

从第一压缩块的秩分解 `H = X B` 读出坐标块，并把恢复自由行写成内逆乘法。
-/

namespace Q1.Observer.Compression

open Matrix
open Q1.LinearAlgebra.Compression
open Q1.LinearAlgebra.RowCore

variable {K : Type*} [Field K]

/-- 02.02.01 §3.2：`(5a)` 的坐标形式。 -/
@[blueprint "coordinate.algebraic"
  (title := /-- 02.02.01 §3.2 代数条件的坐标形式 -/)
  (statement := /-- 若 $H=XB$ 且 $X$ 有左逆 $X_L$，则存在 $F$ 使 $H_A=FH$ 当且仅当存在 $G$ 使 $H_A=GB$。 -/)
  (proof := /-- 正向取 $G=FX$；反向取 $F=GX_L$，并用 $X_LX=1$ 消去 $X$。 -/)
  (hasProof := true) (latexEnv := "proposition")]
theorem exists_factor_iff_exists_factor_mul {q k ω : ℕ} (X : Matrix (Fin q) (Fin ω) K)
    (B : Matrix (Fin ω) (Fin k) K) (H HA : Matrix (Fin q) (Fin k) K) (hH : H = X * B)
    (XL : Matrix (Fin ω) (Fin q) K) (hXL : XL * X = 1) :
    (∃ F : Matrix (Fin q) (Fin q) K, HA = F * H) ↔
      (∃ G : Matrix (Fin q) (Fin ω) K, HA = G * B) := by
  constructor
  · rintro ⟨F, hF⟩
    exact ⟨F * X, by rw [hF, hH, Matrix.mul_assoc]⟩
  · rintro ⟨G, hG⟩
    refine ⟨G * XL, ?_⟩
    rw [hG, hH, ← Matrix.mul_assoc (G * XL) X B, Matrix.mul_assoc G XL X,
      hXL, Matrix.mul_one]

example : exists_factor_iff_exists_factor_mul_statement :=
  @exists_factor_iff_exists_factor_mul

/-- 02.02.01 §3.3：`P(λ) = Q(λ) B`。 -/
@[blueprint "coordinate.pencil"
  (title := /-- 02.02.01 §3.3 压缩恒等式 -/)
  (statement := /-- 对任意频率 $\lambda$，若 $G=FX$，则 $P(\lambda)=\lambda(XB)-(FX)B=(\lambda X-FX)B$。 -/)
  (proof := /-- 展开矩阵减法与数乘即可。 -/)
  (hasProof := true) (latexEnv := "corollary")]
theorem pencil_eq_mul {q k ω : Type*} [Fintype q] [Fintype k] [Fintype ω]
    (X : Matrix q ω K) (B : Matrix ω k K) (F : Matrix q q K) (lam : K) :
    lam • (X * B) - (F * X) * B = (lam • X - F * X) * B := by
  simp [Matrix.sub_mul, Matrix.smul_mul]

example : pencil_eq_mul_statement := @pencil_eq_mul

/-- 02.02.01 §3.3：`Q(λ) = (λ I − F) X`。 -/
@[blueprint "coordinate.pencilQ"
  (title := /-- 02.02.01 §3.3 约化束的因子化 -/)
  (statement := /-- 对任意频率 $\lambda$，有 $Q(\lambda)=\lambda X-FX=(\lambda I-F)X$。 -/)
  (proof := /-- 展开矩阵减法与数乘即可。 -/)
  (hasProof := true) (latexEnv := "corollary")]
theorem pencilQ_eq {q ω : Type*} [Fintype q] [DecidableEq q] [Fintype ω]
    (X : Matrix q ω K) (F : Matrix q q K) (lam : K) :
    lam • X - F * X = (lam • (1 : Matrix q q K) - F) * X := by
  simp [Matrix.sub_mul, Matrix.smul_mul]

example : pencilQ_eq_statement := @pencilQ_eq

/-- 有右逆的矩阵右乘保持秩。 -/
theorem rank_mul_eq_of_mul_eq_one {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] (M : Matrix m n K) (B : Matrix n p K) (C : Matrix p n K)
    (h : B * C = 1) : (M * B).rank = M.rank := by
  have h1 : M * B * C = M := by rw [Matrix.mul_assoc, h, Matrix.mul_one]
  refine le_antisymm (Matrix.rank_mul_le_left M B) ?_
  calc M.rank = (M * B * C).rank := by rw [h1]
    _ ≤ (M * B).rank := Matrix.rank_mul_le_left (M * B) C

/-- 02.02.01 §3.3：`rank P(λ) = rank Q(λ)`。 -/
@[blueprint "coordinate.rankPencil"
  (title := /-- 02.02.01 §3.3 压缩束的秩保持 -/)
  (statement := /-- 若 $B$ 有右逆，则对任意频率 $\lambda$，有 $\operatorname{rank}P(\lambda)=\operatorname{rank}Q(\lambda)$，其中 $P(\lambda)=\lambda XB-(FX)B$、$Q(\lambda)=\lambda X-FX$。 -/)
  (proof := /-- 先写 $P(\lambda)=Q(\lambda)B$，再用有右逆的右乘不改变秩。 -/)
  (hasProof := true) (latexEnv := "corollary")]
theorem rank_pencil_eq_rank_pencilQ {q k ω : ℕ}
    (X : Matrix (Fin q) (Fin ω) K) (B : Matrix (Fin ω) (Fin k) K)
    (F : Matrix (Fin q) (Fin q) K) (C : Matrix (Fin k) (Fin ω) K)
    (h : B * C = 1) (lam : K) :
    (lam • (X * B) - (F * X) * B).rank = (lam • X - F * X).rank := by
  rw [pencil_eq_mul]
  exact rank_mul_eq_of_mul_eq_one _ B C h

example : rank_pencil_eq_rank_pencilQ_statement := @rank_pencil_eq_rank_pencilQ

/-- 02.02.01 §3.4：`(5b)` 的坐标形式。 -/
@[blueprint "coordinate.spectral"
  (title := /-- 02.02.01 §3.4 谱条件的坐标形式 -/)
  (statement := /-- 若 $B$ 有右逆，则对所有频率 $\lambda$ 有 $\operatorname{rank}P(\lambda)=\omega$，当且仅当对所有频率有 $\operatorname{rank}Q(\lambda)=\omega$。 -/)
  (proof := /-- 逐频率使用 $\operatorname{rank}P(\lambda)=\operatorname{rank}Q(\lambda)$。 -/)
  (hasProof := true) (latexEnv := "proposition")]
theorem spectral_iff_rank_pencilQ {q k ω : ℕ} (X : Matrix (Fin q) (Fin ω) K)
    (B : Matrix (Fin ω) (Fin k) K) (F : Matrix (Fin q) (Fin q) K)
    (C : Matrix (Fin k) (Fin ω) K) (h : B * C = 1) :
    (∀ lam : K, (lam • (X * B) - (F * X) * B).rank = ω) ↔
      (∀ lam : K, (lam • X - F * X).rank = ω) := by
  refine forall_congr' (fun lam => ?_)
  rw [rank_pencil_eq_rank_pencilQ X B F C h lam]

example : spectral_iff_rank_pencilQ_statement := @spectral_iff_rank_pencilQ

/-- 有左逆的矩阵秩等于列数。 -/
theorem rank_eq_of_left_inverse {m : Type*} [Fintype m] {ω : ℕ}
    (X : Matrix m (Fin ω) K) (XL : Matrix (Fin ω) m K) (hXL : XL * X = 1) :
    X.rank = ω := by
  have h1 : (XL * X).rank = ω := by
    rw [hXL]
    simp
  have h2 : (XL * X).rank ≤ X.rank := Matrix.rank_mul_le_right XL X
  have h3 : X.rank ≤ ω := by
    have h := Matrix.rank_le_card_width X
    simpa using h
  omega

/-- 02.02.01 §3.5：由 `(X,G,B)` 恢复 `(H,H_A)`。 -/
@[blueprint "coordinate.recover"
  (title := /-- 02.02.01 §3.5 压缩的对偶恢复 -/)
  (statement := /-- 若 $X$ 有左逆、$B$ 有右逆，且约化束 $Q(\lambda)=\lambda X-G$ 对所有频率满列秩 $\omega$，则取 $H=XB$、$H_A=GB$ 后有 $H_A\in\operatorname{row}H$ 且 $\operatorname{rank}(\lambda H-H_A)=\operatorname{rank}H$。 -/)
  (proof := /-- 代数条件由 $G=(GX_L)X$ 推出；谱条件由 $\operatorname{rank}(QB)=\operatorname{rank}Q$ 与 $Q$ 处处满列秩推出。 -/)
  (hasProof := true) (latexEnv := "proposition")]
theorem recover_compressed_from_reduced {q : Type*} [Fintype q] [DecidableEq q] {k ω : ℕ}
    (X : Matrix q (Fin ω) K) (G : Matrix q (Fin ω) K)
    (B : Matrix (Fin ω) (Fin k) K)
    (XL : Matrix (Fin ω) q K) (hXL : XL * X = 1)
    (C : Matrix (Fin k) (Fin ω) K) (hBC : B * C = 1)
    (hQ : ∀ lam : K, (lam • X - G).rank = ω) :
    compressedAlgebraic (X * B) (G * B) ∧ compressedSpectral (X * B) (G * B) := by
  constructor
  · rw [compressedAlgebraic_iff_rowSpace]
    have hfactor : G * B = (G * XL) * (X * B) := by
      rw [← Matrix.mul_assoc (G * XL) X B, Matrix.mul_assoc G XL X, hXL, Matrix.mul_one]
    rw [hfactor]
    exact Q1.LinearAlgebra.Compression.rowSpace_mul_le (G * XL) (X * B)
  · intro lam
    change (lam • (X * B) - G * B).rank = (X * B).rank
    have hHrank : (X * B).rank = ω := by
      rw [rank_mul_eq_of_mul_eq_one X B C hBC, rank_eq_of_left_inverse X XL hXL]
    have hP : lam • (X * B) - G * B = (lam • X - G) * B := by
      simp [Matrix.sub_mul, Matrix.smul_mul]
    rw [hP, rank_mul_eq_of_mul_eq_one (lam • X - G) B C hBC, hQ lam]
    exact hHrank.symm

example : recover_compressed_from_reduced_statement := @recover_compressed_from_reduced

/-- 02.02.01 §3.6：由 `(X,G,B_H)` 与内逆恢复自由行块 `R`。 -/
@[blueprint "coordinate.recoverRows"
  (title := /-- 02.02.01 §3.6 自由行的恢复 -/)
  (statement := /-- 设 $X,G$ 按前 $r_0$ 行分块且 $X_L$ 是整体左逆、$B$ 有右逆、整体约化束处处满列秩；若前块满足 $X_0B=L_0N$、$G_0B=L_0AN$，且 $\operatorname{row}[X_fB,\ G_fB]\subseteq\operatorname{row}M_{\mathrm{pair}}$，则对任一内逆 $M^\dagger$，$R=[X_fB,\ G_fB]M^\dagger$ 恢复两块自由行，使 $L=[L_0;R]$ 的压缩数据为 $(H,H_A)$ 并满足 $(5a)(5b)$。 -/)
  (proof := /-- 用 02.01.01 的内逆恢复公式把 $[X_fB,G_fB]$ 写成 $R M_{\mathrm{pair}}$，再逐块比较 $N$ 与 $AN$ 的乘积；最后用 02.02.01 §3.5 把压缩条件提升到 $L$。 -/)
  (hasProof := true) (latexEnv := "corollary")]
theorem recover_freeRows_from_reduced {r0 r n k ω : ℕ}
    (X0 : Matrix (Fin r0) (Fin ω) K) (Xf : Matrix (Fin r) (Fin ω) K)
    (G0 : Matrix (Fin r0) (Fin ω) K) (Gf : Matrix (Fin r) (Fin ω) K)
    (B : Matrix (Fin ω) (Fin k) K)
    (L0 : Matrix (Fin r0) (Fin n) K)
    (A : Matrix (Fin n) (Fin n) K) (N : Matrix (Fin n) (Fin k) K)
    (XL : Matrix (Fin ω) (Fin r0 ⊕ Fin r) K)
    (hXL : XL * Matrix.fromRows X0 Xf = 1)
    (C : Matrix (Fin k) (Fin ω) K) (hBC : B * C = 1)
    (hQ : ∀ lam : K,
      (lam • Matrix.fromRows X0 Xf - Matrix.fromRows G0 Gf).rank = ω)
    (hX0 : X0 * B = L0 * N)
    (hG0 : G0 * B = L0 * A * N)
    (hpair : rowSpace (Matrix.fromCols (Xf * B) (Gf * B)) ≤ rowSpace (pairMatrix N A))
    (Md : Matrix (Fin k ⊕ Fin k) (Fin n) K)
    (hMd : pairMatrix N A * Md * pairMatrix N A = pairMatrix N A) :
    let R := recoveredFreeRows Xf Gf B Md
    R * N = Xf * B ∧ R * A * N = Gf * B ∧
      (Matrix.fromRows L0 R) * N = Matrix.fromRows X0 Xf * B ∧
      (Matrix.fromRows L0 R) * A * N = Matrix.fromRows G0 Gf * B ∧
      compressedAlgebraic ((Matrix.fromRows L0 R) * N) ((Matrix.fromRows L0 R) * A * N) ∧
      compressedSpectral ((Matrix.fromRows L0 R) * N) ((Matrix.fromRows L0 R) * A * N) := by
  classical
  let Z : Matrix (Fin r) (Fin k ⊕ Fin k) K := Matrix.fromCols (Xf * B) (Gf * B)
  have hZ : rowSpace Z ≤ rowSpace (pairMatrix N A) := by
    simpa [Z] using hpair
  have hlift : (Z * Md) * pairMatrix N A = Z :=
    generalizedInverse_lift (B := pairMatrix N A) Md Z hMd hZ
  let R : Matrix (Fin r) (Fin n) K := Z * Md
  have hlift' : Matrix.fromCols (R * N) (R * (A * N)) =
      Matrix.fromCols (Xf * B) (Gf * B) := by
    have h := hlift
    change R * Matrix.fromCols N (A * N) = Z at h
    rw [Matrix.mul_fromCols] at h
    simpa [Z] using h
  have hRN : R * N = Xf * B := by
    have h := congrArg Matrix.toCols₁ hlift'
    simpa using h
  have hRAN : R * (A * N) = Gf * B := by
    have h := congrArg Matrix.toCols₂ hlift'
    simpa using h
  have hRAN' : R * A * N = Gf * B := by
    rw [Matrix.mul_assoc, hRAN]
  have hL_N : (Matrix.fromRows L0 R) * N = Matrix.fromRows X0 Xf * B := by
    rw [Matrix.fromRows_mul, hRN, Matrix.fromRows_mul, hX0]
  have hL_AN : (Matrix.fromRows L0 R) * A * N = Matrix.fromRows G0 Gf * B := by
    rw [Matrix.mul_assoc]
    have hG0' : L0 * (A * N) = G0 * B := by
      rw [← Matrix.mul_assoc L0 A N]
      exact hG0.symm
    rw [Matrix.fromRows_mul, hG0', hRAN, Matrix.fromRows_mul]
  have hfeas :
      compressedAlgebraic (Matrix.fromRows X0 Xf * B) (Matrix.fromRows G0 Gf * B) ∧
        compressedSpectral (Matrix.fromRows X0 Xf * B) (Matrix.fromRows G0 Gf * B) :=
    recover_compressed_from_reduced (Matrix.fromRows X0 Xf) (Matrix.fromRows G0 Gf)
      B XL hXL C hBC hQ
  have hcompA :
      compressedAlgebraic ((Matrix.fromRows L0 R) * N) ((Matrix.fromRows L0 R) * A * N) := by
    rw [hL_N, hL_AN]
    exact hfeas.1
  have hcompS :
      compressedSpectral ((Matrix.fromRows L0 R) * N) ((Matrix.fromRows L0 R) * A * N) := by
    rw [hL_N, hL_AN]
    exact hfeas.2
  exact ⟨by simpa [recoveredFreeRows, R, Z] using hRN,
    by simpa [recoveredFreeRows, R, Z] using hRAN',
    by simpa [recoveredFreeRows, R, Z] using hL_N,
    by simpa [recoveredFreeRows, R, Z] using hL_AN,
    by simpa [recoveredFreeRows, R, Z] using hcompA,
    by simpa [recoveredFreeRows, R, Z] using hcompS⟩

example : recover_freeRows_from_reduced_statement := @recover_freeRows_from_reduced

/-- 02.02.01 §3.7：满行秩因子的不同选择可以给出不同的压缩对。 -/
@[blueprint "coordinate.nonunique"
  (title := /-- 02.02.01 §3.7 满行秩因子选择的非唯一性 -/)
  (statement := /-- 存在约化数据 $(X,G)$、左逆 $X_L$ 与两个不同的满行秩因子 $B_1,B_2$，使两组恢复都满足 $(5a)(5b)$，但 $XB_1\ne XB_2$。 -/)
  (proof := /-- 取 $X=\begin{bmatrix}1\\0\end{bmatrix}$、$G=\begin{bmatrix}0\\1\end{bmatrix}$、$B_1=1$、$B_2=2$；约化束 $Q(\lambda)=[\lambda;-1]$ 有左逆 $[0,-1]$，故处处秩为一；由 §3.5 两组恢复都可行，而第一压缩块分别为 $XB_1$ 与 $XB_2$，不相等。 -/)
  (hasProof := true) (latexEnv := "remark")]
theorem coordinate_nonunique : coordinate_nonunique_statement := by
  let X : Matrix (Fin 2) (Fin 1) ℂ := !![1; 0]
  let G : Matrix (Fin 2) (Fin 1) ℂ := !![0; 1]
  let B₁ : Matrix (Fin 1) (Fin 1) ℂ := !![1]
  let B₂ : Matrix (Fin 1) (Fin 1) ℂ := !![2]
  let XL : Matrix (Fin 1) (Fin 2) ℂ := !![1, 0]
  let C₁ : Matrix (Fin 1) (Fin 1) ℂ := !![1]
  let C₂ : Matrix (Fin 1) (Fin 1) ℂ := !![(1 / 2 : ℂ)]
  have hXL : XL * X = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, XL, Matrix.mul_apply, Fin.sum_univ_two]
  have hB₁ : B₁ * C₁ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B₁, C₁, Matrix.mul_apply, Fin.sum_univ_two]
  have hB₂ : B₂ * C₂ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B₂, C₂, Matrix.mul_apply, Fin.sum_univ_two]
  have hQ : ∀ lam : ℂ, (lam • X - G).rank = 1 := by
    intro lam
    let QL : Matrix (Fin 1) (Fin 2) ℂ := !![0, -1]
    have hQL : QL * (lam • X - G) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [X, G, QL, Matrix.mul_apply, Fin.sum_univ_two]
    exact rank_eq_of_left_inverse (lam • X - G) QL hQL
  have h1 : compressedAlgebraic (X * B₁) (G * B₁) ∧
      compressedSpectral (X * B₁) (G * B₁) :=
    recover_compressed_from_reduced X G B₁ XL hXL C₁ hB₁ hQ
  have h2 : compressedAlgebraic (X * B₂) (G * B₂) ∧
      compressedSpectral (X * B₂) (G * B₂) :=
    recover_compressed_from_reduced X G B₂ XL hXL C₂ hB₂ hQ
  have hdiff : X * B₁ ≠ X * B₂ := by
    intro h
    have hval := congrFun (congrFun h 0) 0
    simp [X, B₁, B₂, Matrix.mul_apply, Fin.sum_univ_two] at hval
  exact ⟨X, G, B₁, B₂, XL, C₁, C₂, hXL, hB₁, hB₂, hQ, h1, h2, hdiff⟩

example : coordinate_nonunique_statement := @coordinate_nonunique

end Q1.Observer.Compression
