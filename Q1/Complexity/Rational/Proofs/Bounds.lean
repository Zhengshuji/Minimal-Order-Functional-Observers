import Architect
import Q1.Complexity.Rational.Statements
import Q1.Complexity.Rational.Proofs.Auxiliary

/-!
# 02.05.01 §3.2–3.3 位长基础与 Hadamard 行列式界

`bits` 是逐项位长之和，`Bits` 是最大分量位长；由每个有理数
`bitsRat q ≤ 2 * BitsRat q` 与最大值的上界得到第一项。
Hadamard 界用欧氏空间的标准正交基和体积形式证明。
-/

namespace Q1.Complexity.Rational

open Matrix
open Q1.Complexity.InputEncoding
open scoped BigOperators

lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i)
    (hle : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hfa := hf a (Finset.mem_insert_self a s)
      have hga := hg a (Finset.mem_insert_self a s)
      have hsf : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hsg : ∀ i ∈ s, 0 ≤ g i := fun i hi => hg i (Finset.mem_insert_of_mem hi)
      have hle_s : ∀ i ∈ s, f i ≤ g i := fun i hi => hle i (Finset.mem_insert_of_mem hi)
      have hprod_f : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg hsf
      exact mul_le_mul (hle a (Finset.mem_insert_self a s)) (ih hsf hsg hle_s) hprod_f hga

/-- 02.05.01 §3.2：有理矩阵的 `bits` 与 `Bits` 换算。 -/
@[blueprint "rational.bitsMatrix"
  (title := /-- 02.05.01 §3.2 有理矩阵 bits 与 Bits -/)
  (statement := /-- 对有理矩阵 $X\in\mathbb Q^{m\times n}$，$\operatorname{bits}(X)\le2mn\,\operatorname{Bits}(X)$。 -/)
  (proof := /-- 逐项使用 $\operatorname{bits}(q)\le2\operatorname{Bits}(q)$ 并对矩阵全部元素求和。 -/)
  (hasProof := true) (latexEnv := "claim")]
theorem bitsMatrix_le_two_mul_BitsMatrix {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℚ) :
    bitsMatrix M ≤ 2 * (m * n) * BitsMatrix M := by
  classical
  have hRat : ∀ q : ℚ, bitsRat q ≤ 2 * BitsRat q := by
    intro q
    unfold bitsRat BitsRat
    have hnum : bitsInt q.num ≤ max (bitsInt q.num) q.den.size := Nat.le_max_left _ _
    have hden : q.den.size ≤ max (bitsInt q.num) q.den.size := Nat.le_max_right _ _
    omega
  have hEntry : ∀ i j, bitsRat (M i j) ≤ 2 * BitsMatrix M := by
    intro i j
    have h1 : BitsRat (M i j) ≤ BitsMatrix M := by
      unfold BitsMatrix
      exact le_trans (Finset.le_sup (f := fun j : Fin n => BitsRat (M i j))
        (Finset.mem_univ j))
        (Finset.le_sup (f := fun i : Fin m =>
          Finset.univ.sup (fun j : Fin n => BitsRat (M i j))) (Finset.mem_univ i))
    exact (hRat (M i j)).trans (Nat.mul_le_mul_left 2 h1)
  unfold bitsMatrix
  calc
    (∑ i : Fin m, ∑ j : Fin n, bitsRat (M i j))
        ≤ ∑ i : Fin m, ∑ j : Fin n, 2 * BitsMatrix M := by
          refine Finset.sum_le_sum ?_
          intro i _
          refine Finset.sum_le_sum ?_
          intro j _
          exact hEntry i j
    _ = 2 * (m * n) * BitsMatrix M := by
      simp [Finset.sum_const, mul_assoc, mul_comm, mul_left_comm]

example : bitsMatrix_le_two_mul_BitsMatrix_statement := @bitsMatrix_le_two_mul_BitsMatrix

/-- 02.05.01 §3.3：Hadamard 行列式界。 -/
@[blueprint "rational.hadamard"
  (title := /-- 02.05.01 §3.3 Hadamard 行列式界 -/)
  (statement := /-- 若整数方阵 $D\in\mathbb Z^{s\times s}$ 的每项绝对值不超过 $B$，则 $|\det D|\le s^{s/2}B^s$。 -/)
  (proof := /-- 把列向量看成 $\mathbb R^s$ 中的向量，使用标准正交基的体积形式；每列范数不超过 $\sqrt{s}B$，行列式绝对值不超过列范数之积。 -/)
  (hasProof := true) (latexEnv := "claim")]
theorem hadamard_det_bound {s : ℕ} (D : Matrix (Fin s) (Fin s) ℤ) {B : ℕ}
    (hB : ∀ i j, |D i j| ≤ (B : ℤ)) :
    |(D.det : ℝ)| ≤ (Real.sqrt (s : ℝ)) ^ s * (B : ℝ) ^ s := by
  classical
  let A : Matrix (Fin s) (Fin s) ℝ := D.map (Int.castRingHom ℝ)
  have hAdet : A.det = (D.det : ℝ) := by
    simpa [A] using (RingHom.map_det (Int.castRingHom ℝ) D).symm
  let E := EuclideanSpace ℝ (Fin s)
  have hfin : Module.finrank ℝ E = s := by simp [E]
  letI : Fact (Module.finrank ℝ E = s) := ⟨hfin⟩
  let e : OrthonormalBasis (Fin s) ℝ E := EuclideanSpace.basisFun (Fin s) ℝ
  let f : Fin s → E := fun j => WithLp.toLp 2 (fun i : Fin s => A i j)
  have hmat : e.toBasis.toMatrix f = A := by
    ext i j
    rw [Module.Basis.toMatrix_apply]
    simp [e, f, A, EuclideanSpace.basisFun_repr, E]
  let o : Orientation ℝ E (Fin s) := e.toBasis.orientation
  have hvol : o.volumeForm = e.toBasis.det := by
    exact Orientation.volumeForm_robust o e rfl
  have hBreal : ∀ i j, |A i j| ≤ (B : ℝ) := by
    intro i j
    have h : |D i j| ≤ (B : ℤ) := hB i j
    have h' : (|D i j| : ℝ) ≤ (B : ℝ) := by exact_mod_cast h
    simpa [A] using h'
  have hnorm : ∀ j, ‖f j‖ ≤ Real.sqrt (s : ℝ) * (B : ℝ) := by
    intro j
    rw [EuclideanSpace.norm_eq]
    have hsum : (∑ i : Fin s, ‖(f j).ofLp i‖ ^ 2) ≤ (s : ℝ) * (B : ℝ) ^ 2 := by
      calc
        (∑ i : Fin s, ‖(f j).ofLp i‖ ^ 2)
            ≤ ∑ i : Fin s, (B : ℝ) ^ 2 := by
              refine Finset.sum_le_sum ?_
              intro i _
              simp only [f, WithLp.ofLp_toLp, Real.norm_eq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hBreal i j) 2
        _ = (s : ℝ) * (B : ℝ) ^ 2 := by simp
    calc
      Real.sqrt (∑ i : Fin s, ‖(f j).ofLp i‖ ^ 2)
          ≤ Real.sqrt ((s : ℝ) * (B : ℝ) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt (s : ℝ) * (B : ℝ) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg s), Real.sqrt_sq (Nat.cast_nonneg B)]
  have hprod :
      (∏ j : Fin s, ‖f j‖) ≤ ∏ _j : Fin s, (Real.sqrt (s : ℝ) * (B : ℝ)) := by
    exact prod_le_prod_of_nonneg (Finset.univ : Finset (Fin s))
      (fun j _ => norm_nonneg _) (fun _ _ => by positivity) (fun j _ => hnorm j)
  calc
    |(D.det : ℝ)| = |A.det| := by rw [hAdet]
    _ = |o.volumeForm f| := by
      rw [hvol, Module.Basis.det_apply, hmat]
    _ ≤ ∏ j : Fin s, ‖f j‖ := Orientation.abs_volumeForm_apply_le o f
    _ ≤ ∏ _j : Fin s, (Real.sqrt (s : ℝ) * (B : ℝ)) := hprod
    _ = (Real.sqrt (s : ℝ)) ^ s * (B : ℝ) ^ s := by
      simp [Finset.prod_const, mul_pow]

example : hadamard_det_bound_statement := @hadamard_det_bound

@[blueprint "rational.mul"
  (title := /-- 02.05.01 §3.2 有理矩阵乘法位长 -/)
  (statement := /-- 对 $X\in\mathbb Q^{m\times t}$、$Y\in\mathbb Q^{t\times n}$，有 $\operatorname{Bits}(XY)\le(t+1)(\operatorname{Bits}X+\operatorname{Bits}Y+1)$。 -/)
  (proof := /-- 逐项把乘积展开为 $t$ 项之和；每项乘积的位长由乘法估计控制，再对有限和用归纳得到的加法估计。 -/)
  (hasProof := true) (latexEnv := "lemma")]
lemma BitsMatrix_mul_le {m t n : ℕ} (X : Matrix (Fin m) (Fin t) ℚ)
    (Y : Matrix (Fin t) (Fin n) ℚ) :
    BitsMatrix (X * Y) ≤ (t + 1) * (BitsMatrix X + BitsMatrix Y + 1) := by
  classical
  unfold BitsMatrix
  refine Finset.sup_le ?_
  intro i _
  refine Finset.sup_le ?_
  intro j _
  have hXY : (X * Y) i j = ∑ k : Fin t, X i k * Y k j := by
    rw [Matrix.mul_apply]
  rw [hXY]
  have hsum := BitsRat_sum_le (Finset.univ) (fun k : Fin t => X i k * Y k j)
    (BitsMatrix X + BitsMatrix Y) (by
      intro k _
      exact (BitsRat_mul_le _ _).trans
        (Nat.add_le_add (BitsRat_entry_le_BitsMatrix X i k)
          (BitsRat_entry_le_BitsMatrix Y k j)))
  simpa [BitsMatrix] using hsum

example : BitsMatrix_mul_le_statement := @BitsMatrix_mul_le

@[blueprint "rational.add"
  (title := /-- 02.05.01 §3.2 有理矩阵加法位长 -/)
  (statement := /-- 对同型有理矩阵 $X,Y$，有 $\operatorname{Bits}(X+Y)\le1+\operatorname{Bits}X+\operatorname{Bits}Y$。 -/)
  (proof := /-- 逐项使用有理数加法位长估计，再对矩阵元素取最大值。 -/)
  (hasProof := true) (latexEnv := "lemma")]
lemma BitsMatrix_add_le {m n : ℕ} (X Y : Matrix (Fin m) (Fin n) ℚ) :
    BitsMatrix (X + Y) ≤ 1 + BitsMatrix X + BitsMatrix Y := by
  classical
  unfold BitsMatrix
  refine Finset.sup_le ?_
  intro i _
  refine Finset.sup_le ?_
  intro j _
  have h := BitsRat_add_le (X i j) (Y i j)
  rw [Matrix.add_apply]
  refine h.trans ?_
  have hx := BitsRat_entry_le_BitsMatrix X i j
  have hy := BitsRat_entry_le_BitsMatrix Y i j
  have h' : 1 + BitsRat (X i j) + BitsRat (Y i j) ≤
      1 + BitsMatrix X + BitsMatrix Y := by omega
  simpa [BitsMatrix] using h'

example : BitsMatrix_add_le_statement := @BitsMatrix_add_le

@[blueprint "rational.transpose"
  (title := /-- 02.05.01 §3.2 转置保持位长 -/)
  (statement := /-- 转置不改变有理矩阵的 $\operatorname{Bits}$：$\operatorname{Bits}(M^{\mathsf T})=\operatorname{Bits}M$。 -/)
  (proof := /-- 两组行列指标求和交换，逐项位长不变。 -/)
  (hasProof := true) (latexEnv := "lemma")]
lemma BitsMatrix_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ) :
    BitsMatrix Mᵀ = BitsMatrix M := by
  apply le_antisymm
  · unfold BitsMatrix
    refine Finset.sup_le ?_
    intro i _
    refine Finset.sup_le ?_
    intro j _
    simpa [Matrix.transpose_apply, BitsMatrix] using BitsRat_entry_le_BitsMatrix M j i
  · unfold BitsMatrix
    refine Finset.sup_le ?_
    intro i _
    refine Finset.sup_le ?_
    intro j _
    simpa [Matrix.transpose_apply, BitsMatrix] using BitsRat_entry_le_BitsMatrix Mᵀ j i

example : BitsMatrix_transpose_statement := @BitsMatrix_transpose

@[blueprint "rational.fromRows"
  (title := /-- 02.05.01 §3.2 行拼接位长 -/)
  (statement := /-- 按行拼接两个有理矩阵并使用标准求和等价重排行指标后，$\operatorname{Bits}$ 不超过两者的最大值。 -/)
  (proof := /-- 重排后行指标来自两个和项，对每个索引分别归约到 $A$ 或 $B$ 的逐项界。 -/)
  (hasProof := true) (latexEnv := "lemma")]
lemma BitsMatrix_fromRows_fin_le {m p n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (B : Matrix (Fin p) (Fin n) ℚ) :
    BitsMatrix ((Matrix.reindex finSumFinEquiv (Equiv.refl (Fin n))) (Matrix.fromRows A B)) ≤
      max (BitsMatrix A) (BitsMatrix B) := by
  classical
  unfold BitsMatrix
  refine Finset.sup_le ?_
  intro i _
  refine Finset.sup_le ?_
  intro j _
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases h : finSumFinEquiv.symm i with a | b
  · change BitsRat (A a j) ≤ max (BitsMatrix A) (BitsMatrix B)
    exact le_trans (BitsRat_entry_le_BitsMatrix A a j) (le_max_left _ _)
  · change BitsRat (B b j) ≤ max (BitsMatrix A) (BitsMatrix B)
    exact le_trans (BitsRat_entry_le_BitsMatrix B b j) (le_max_right _ _)

example : BitsMatrix_fromRows_fin_le_statement := @BitsMatrix_fromRows_fin_le

@[blueprint "rational.fromCols"
  (title := /-- 02.05.01 §3.2 列拼接位长 -/)
  (statement := /-- 按列拼接两个有理矩阵并使用标准求和等价重排列指标后，$\operatorname{Bits}$ 不超过两者的最大值。 -/)
  (proof := /-- 重排后列指标来自两个和项，对每个索引分别归约到 $A$ 或 $B$ 的逐项界。 -/)
  (hasProof := true) (latexEnv := "lemma")]
lemma BitsMatrix_fromCols_fin_le {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (B : Matrix (Fin m) (Fin p) ℚ) :
    BitsMatrix ((Matrix.reindex (Equiv.refl (Fin m)) finSumFinEquiv) (Matrix.fromCols A B)) ≤
      max (BitsMatrix A) (BitsMatrix B) := by
  classical
  unfold BitsMatrix
  refine Finset.sup_le ?_
  intro i _
  refine Finset.sup_le ?_
  intro j _
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases h : finSumFinEquiv.symm j with a | b
  · change BitsRat (A i a) ≤ max (BitsMatrix A) (BitsMatrix B)
    exact le_trans (BitsRat_entry_le_BitsMatrix A i a) (le_max_left _ _)
  · change BitsRat (B i b) ≤ max (BitsMatrix A) (BitsMatrix B)
    exact le_trans (BitsRat_entry_le_BitsMatrix B i b) (le_max_right _ _)

example : BitsMatrix_fromCols_fin_le_statement := @BitsMatrix_fromCols_fin_le

@[blueprint "rational.rowClear"
  (title := /-- 02.05.01 §3.2 逐行清分母位长 -/)
  (statement := /-- 逐行清分母所得整数矩阵满足 $\operatorname{Bits}(M_{\mathrm{clear}})\le(n+1)\operatorname{Bits}M$。 -/)
  (proof := /-- 每个元素是分子乘以行分母除以该元素分母；分母的最小公倍数受所有分母位长之和控制。 -/)
  (hasProof := true) (latexEnv := "lemma")]
lemma BitsMatrixInt_rowClear_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ) :
    BitsMatrixInt (rowClear M) ≤ (n + 1) * BitsMatrix M := by
  classical
  by_cases hn : n = 0
  · subst n
    simp [BitsMatrixInt, rowClear, BitsInt]
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    unfold BitsMatrixInt
    refine Finset.sup_le ?_
    intro i _
    refine Finset.sup_le ?_
    intro j _
    show (rowClear M i j).natAbs.size ≤ (n + 1) * BitsMatrix M
    unfold rowClear
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    have hnum : (M i j).num.natAbs.size ≤ BitsMatrix M := by
      have h := BitsRat_entry_le_BitsMatrix M i j
      exact (le_max_left _ _).trans h
    have hdvd : (M i j).den ∣ rowDen M i := rowDen_dvd M i j
    have hquot : (rowDen M i / (M i j).den) ∣ rowDen M i :=
      ⟨(M i j).den, by simpa [mul_comm] using (Nat.div_mul_cancel hdvd).symm⟩
    have hquotSize : (rowDen M i / (M i j).den).size ≤ (rowDen M i).size :=
      nat_size_le_size_of_dvd (rowDen_pos M i hpos) hquot
    have hrowSize : (rowDen M i).size ≤ n * BitsMatrix M := rowDen_size_le M i hpos
    calc
      ((M i j).num.natAbs * (rowDen M i / (M i j).den)).size
          ≤ (M i j).num.natAbs.size + (rowDen M i / (M i j).den).size :=
            nat_size_mul_le _ _
      _ ≤ BitsMatrix M + n * BitsMatrix M :=
            Nat.add_le_add hnum (hquotSize.trans hrowSize)
      _ = (n + 1) * BitsMatrix M := by ring

example : BitsMatrixInt_rowClear_le_statement := @BitsMatrixInt_rowClear_le


end Q1.Complexity.Rational
