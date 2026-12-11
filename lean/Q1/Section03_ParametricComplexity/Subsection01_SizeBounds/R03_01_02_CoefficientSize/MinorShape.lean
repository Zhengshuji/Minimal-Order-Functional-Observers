import Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.R02_04_03_InputCompressionBounds.Main
import Mathlib

/-!
`Q1/Section03_ParametricComplexity/Subsection01_SizeBounds/R03_01_02_CoefficientSize/MinorShape.lean`

**结论 20(2)：`X,G` 的极大子式的次数与单项式计数。**

本文件形式化变量矩阵束 `Q(λ) = λX - G`（`X,G ∈ K^{q×ω}`）的 `ω × ω` 极大子式的
形状界，以及 `P(λ) = λH - H_A = (λX - G)B`（`H = XB`、`H_A = GB`）的极大子式
经乘以常数行列式后保持的同一批界。

设 `K` 为交换环，把 `X` 与 `G` 的全部 `qω` 个条目作为多项式变量。则每个条目
`λ X_{ij} - G_{ij}` 是齐次 1 次、support 基数 `≤ 2` 的多项式。沿 Leibniz 公式
展开 `ω × ω` 行列式：

* 每个极大子式是 `X,G` 的**齐次 `ω` 次**多项式，故每个单项式的总次数恰为 `ω`
  （`minorPoly_monomial_degree`、`minorPoly_totalDegree_le`）；
* 其 support 的基数至多 `ω! · 2^ω`：`ω!` 个排列，每个排列是 `ω` 个二项式之积，
  展开至多 `2^ω` 个单项式（`minorPoly_support_card_le`）。

后者强于原始论证中“每个系数至多 `ω!·2^ω` 个单项式”的表述：这里界的是整个
多项式的单项式总数（按 `λ` 的幂次再分拆只会更少）。

对 `P(λ) = Q(λ)B`，Cauchy–Binet（此处 `Q` 只有 `ω` 列，故只剩一项）给出
`det P_{I,J'} = det Q_{I,[ω]} · det B_{[ω],J'}`，右端第二个因子在 `X,G` 中是常数，
因此 `P` 的极大子式继承齐次 `ω` 次与同一 support 界
（`varPencilMul_totalDegree_le`、`varPencilMul_support_card_le`）。

**覆盖范围与未覆盖部分。** 本文件只做“变量矩阵束的极大子式形状”这一代数片段；
把 `H = L₀N`、`H_A = L₀AN` 的输入有理数据代入 `B`、并证明 `H = XB` 的建模步骤
不在本文件内（那是 03.02.01 的压缩构造）。`r = 0` 时 `X,G` 为有理数，本文件的
次数/单项式计数退化为常数（仍成立），但位长界不属于本文件的结论。

无 `sorry`、无 `admit`、无新公理。
-/

open Matrix MvPolynomial
open scoped BigOperators Pointwise

open Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.InputCompressionBounds

namespace Q1.Section03_ParametricComplexity.Subsection01_SizeBounds.CoefficientSize


variable {R : Type*} [CommRing R]

/-- 变量下标：前一半是 `X` 的 `q × ω` 个条目，后一半是 `G` 的 `q × ω` 个条目。 -/
abbrev PencilVar (q ω : ℕ) := (Fin q × Fin ω) ⊕ (Fin q × Fin ω)

/-- 变量矩阵束 `Q(λ) = λX - G`，其中 `X,G` 的每个条目是一个多项式变量。 -/
noncomputable def varPencil (q ω : ℕ) :
    Matrix (Fin q) (Fin ω) (MvPolynomial (PencilVar q ω) (Polynomial R)) :=
  fun i j =>
    MvPolynomial.C (Polynomial.X : Polynomial R) * MvPolynomial.X (Sum.inl (i, j))
      - MvPolynomial.X (Sum.inr (i, j))

/-- 多项式矩阵的 `ω × ω` 子式（行嵌入 `r`、列嵌入 `c`）。 -/
noncomputable def minorPoly {m n : Type*} {τ : Type*}
    (M : Matrix m n (MvPolynomial τ R)) {ω : ℕ} (r : Fin ω → m) (c : Fin ω → n) :
    MvPolynomial τ R :=
  (M.submatrix r c).det

/-! ### 基本引理：support 的基数与齐次性 -/

/-- 乘以常数多项式不增加 support。 -/
theorem support_C_mul_le {τ : Type*} [DecidableEq τ] (c : R) (p : MvPolynomial τ R) :
    (MvPolynomial.C c * p).support ⊆ p.support := by
  intro m hm
  rw [MvPolynomial.mem_support_iff] at hm ⊢
  rw [MvPolynomial.coeff_C_mul] at hm
  intro hp
  exact hm (by rw [hp, mul_zero])

/-- 单个变量 `X v` 的 support 基数至多 1（不假设系数环非平凡）。 -/
theorem support_X_card_le_one {τ : Type*} [DecidableEq τ] (v : τ) :
    (MvPolynomial.X (R := R) v).support.card ≤ 1 := by
  rw [Finset.card_le_one_iff]
  intro a b ha hb
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at ha hb
  by_cases h : (Finsupp.single v 1 : τ →₀ ℕ) = a
  · by_cases h2 : (Finsupp.single v 1 : τ →₀ ℕ) = b
    · exact h.symm.trans h2
    · simp [h2] at hb
  · simp [h] at ha

/-- 常数多项式的 support 基数至多 1。 -/
theorem support_C_card_le_one {τ : Type*} [DecidableEq τ] (c : R) :
    (MvPolynomial.C c : MvPolynomial τ R).support.card ≤ 1 := by
  classical
  rw [Finset.card_le_one_iff]
  intro a b ha hb
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at ha hb
  by_cases ha0 : a = 0
  · by_cases hb0 : b = 0
    · rw [ha0, hb0]
    · exfalso
      have hnb : ¬ (0 = b) := fun h => hb0 h.symm
      simp [hnb] at hb
  · exfalso
    have hna : ¬ (0 = a) := fun h => ha0 h.symm
    simp [hna] at ha

/-- `C c * X v` 的 support 基数至多 1。 -/
theorem support_C_mul_X_card_le_one {τ : Type*} [DecidableEq τ] (c : R) (v : τ) :
    (MvPolynomial.C c * MvPolynomial.X (R := R) v).support.card ≤ 1 := by
  rw [Finset.card_le_one_iff]
  intro a b ha hb
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X] at ha hb
  by_cases h : (Finsupp.single v 1 : τ →₀ ℕ) = a
  · by_cases h2 : (Finsupp.single v 1 : τ →₀ ℕ) = b
    · exact h.symm.trans h2
    · simp [h2] at hb
  · simp [h] at ha

/-- 有限乘积的 support 基数不超过各因子 support 基数之积。 -/
theorem support_finsetProd_card_le {τ ι : Type*} [DecidableEq τ]
    (s : Finset ι) (f : ι → MvPolynomial τ R) :
    (∏ i ∈ s, f i).support.card ≤ ∏ i ∈ s, (f i).support.card := by
  classical
  refine Finset.induction_on s ?_ ?_
  · have h : (1 : MvPolynomial τ R).support.card ≤ 1 := by
      rw [← MvPolynomial.C_1]
      exact support_C_card_le_one (R := R) (1 : R)
    simpa only [Finset.prod_empty] using h
  · intro a s ha ih
    rw [Finset.prod_insert ha]
    calc (f a * ∏ i ∈ s, f i).support.card
        ≤ ((f a).support + (∏ i ∈ s, f i).support).card :=
            Finset.card_le_card (MvPolynomial.support_mul _ _)
      _ ≤ (f a).support.card * (∏ i ∈ s, f i).support.card := Finset.card_add_le
      _ ≤ (f a).support.card * ∏ i ∈ s, (f i).support.card := Nat.mul_le_mul_left _ ih
      _ = ∏ i ∈ insert a s, (f i).support.card := by rw [Finset.prod_insert ha]

/-- 整数常多项式是齐次 0 次的。 -/
theorem isHomogeneous_intCast {τ : Type*} (n : ℤ) :
    (n : MvPolynomial τ R).IsHomogeneous 0 := by
  have h : (n : MvPolynomial τ R) = MvPolynomial.C (n : R) :=
    (map_intCast (MvPolynomial.C : R →+* MvPolynomial τ R) n).symm
  rw [h]
  exact MvPolynomial.isHomogeneous_C τ (n : R)

/-! ### 变量矩阵束的条目 -/

/-- 变量矩阵束的每个条目是 support 基数 `≤ 2` 的多项式。 -/
theorem varPencil_entry_support_card_le (q ω : ℕ) (i : Fin q) (j : Fin ω) :
    (varPencil (R := R) q ω i j).support.card ≤ 2 := by
  have h1 : (MvPolynomial.C (Polynomial.X : Polynomial R) *
      MvPolynomial.X (Sum.inl (i, j) : PencilVar q ω)).support.card ≤ 1 :=
    support_C_mul_X_card_le_one (R := Polynomial R) (Polynomial.X) (Sum.inl (i, j))
  have h2 : (MvPolynomial.X (Sum.inr (i, j) : PencilVar q ω)).support.card ≤ 1 :=
    support_X_card_le_one (R := Polynomial R) _
  calc (varPencil (R := R) q ω i j).support.card
      = (MvPolynomial.C (Polynomial.X : Polynomial R) *
          MvPolynomial.X (Sum.inl (i, j)) - MvPolynomial.X (Sum.inr (i, j))).support.card := rfl
    _ ≤ ((MvPolynomial.C (Polynomial.X : Polynomial R) *
          MvPolynomial.X (Sum.inl (i, j))).support ∪
          (MvPolynomial.X (Sum.inr (i, j))).support).card :=
          Finset.card_le_card (MvPolynomial.support_sub _ _ _)
    _ ≤ (MvPolynomial.C (Polynomial.X : Polynomial R) *
          MvPolynomial.X (Sum.inl (i, j))).support.card +
          (MvPolynomial.X (Sum.inr (i, j))).support.card := Finset.card_union_le _ _
    _ ≤ 1 + 1 := Nat.add_le_add h1 h2
    _ = 2 := rfl

/-- 变量矩阵束的每个条目是齐次 1 次的多项式。 -/
theorem varPencil_entry_isHomogeneous (q ω : ℕ) (i : Fin q) (j : Fin ω) :
    (varPencil (R := R) q ω i j).IsHomogeneous 1 := by
  unfold varPencil
  exact (MvPolynomial.isHomogeneous_C_mul_X (Polynomial.X : Polynomial R)
    (Sum.inl (i, j))).sub (MvPolynomial.isHomogeneous_X (Polynomial R) (Sum.inr (i, j)))

/-! ### 行列式：次数与 support 基数 -/

/-- 若每个条目的 support 基数 `≤ 2`，则 `n × n` 行列式的 support 基数
至多 `n! · 2^n`。 -/
theorem det_support_card_le {τ : Type*} [DecidableEq τ] {n : Type*}
    [Fintype n] [DecidableEq n] (M : Matrix n n (MvPolynomial τ R))
    (h : ∀ i j, (M i j).support.card ≤ 2) :
    M.det.support.card ≤ (Fintype.card n).factorial * 2 ^ Fintype.card n := by
  classical
  rw [Matrix.det_apply']
  have hsum :
      (∑ σ : Equiv.Perm n,
        (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : MvPolynomial τ R) * ∏ i, M (σ i) i).support.card
        ≤ ∑ σ : Equiv.Perm n,
          ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : MvPolynomial τ R) * ∏ i, M (σ i) i).support.card := by
    calc (∑ σ : Equiv.Perm n,
          (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : MvPolynomial τ R) * ∏ i, M (σ i) i).support.card
        ≤ (Finset.univ.biUnion fun σ : Equiv.Perm n =>
            ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : MvPolynomial τ R) * ∏ i, M (σ i) i).support).card :=
            Finset.card_le_card
              (MvPolynomial.support_sum (s := Finset.univ)
                (f := fun σ : Equiv.Perm n =>
                  (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : MvPolynomial τ R) * ∏ i, M (σ i) i))
      _ ≤ ∑ σ ∈ Finset.univ,
            ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : MvPolynomial τ R) * ∏ i, M (σ i) i).support.card :=
            Finset.card_biUnion_le
      _ = ∑ σ : Equiv.Perm n,
            ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : MvPolynomial τ R) * ∏ i, M (σ i) i).support.card := by
            simp
  have hterm : ∀ σ : Equiv.Perm n,
      ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : MvPolynomial τ R) * ∏ i, M (σ i) i).support.card
        ≤ 2 ^ Fintype.card n := by
    intro σ
    have hc : ((((Equiv.Perm.sign σ : ℤˣ) : ℤ)) : MvPolynomial τ R) =
        MvPolynomial.C (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : R) :=
      (map_intCast (MvPolynomial.C : R →+* MvPolynomial τ R)
        ((Equiv.Perm.sign σ : ℤˣ) : ℤ)).symm
    rw [hc]
    calc (MvPolynomial.C (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : R) *
          ∏ i, M (σ i) i).support.card
        ≤ (∏ i, M (σ i) i).support.card :=
            Finset.card_le_card (support_C_mul_le _ _)
      _ ≤ ∏ i : n, (M (σ i) i).support.card := by
            simpa using support_finsetProd_card_le (Finset.univ) (fun i : n => M (σ i) i)
      _ ≤ ∏ _i : n, 2 := by
            refine Finset.prod_le_prod (f := fun i : n => (M (σ i) i).support.card)
              (g := fun _ : n => 2) ?_
            intro i _
            exact h (σ i) i
      _ = 2 ^ Fintype.card n := by simp
  calc (∑ σ : Equiv.Perm n,
        (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : MvPolynomial τ R) * ∏ i, M (σ i) i).support.card
      ≤ ∑ σ : Equiv.Perm n,
          ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : MvPolynomial τ R) * ∏ i, M (σ i) i).support.card := hsum
    _ ≤ ∑ σ : Equiv.Perm n, 2 ^ Fintype.card n := by
          simpa using
            (Finset.sum_le_sum (s := (Finset.univ : Finset (Equiv.Perm n)))
              (f := fun σ : Equiv.Perm n =>
                ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : MvPolynomial τ R) * ∏ i, M (σ i) i).support.card)
              (g := fun _ : Equiv.Perm n => 2 ^ Fintype.card n)
              (fun σ _ => hterm σ))
    _ = (Fintype.card n).factorial * 2 ^ Fintype.card n := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_perm]

/-- 极大子式是齐次 `ω` 次多项式。 -/
theorem minorPoly_isHomogeneous {m n τ : Type*}
    (M : Matrix m n (MvPolynomial τ R)) {ω : ℕ} (r : Fin ω → m) (c : Fin ω → n)
    (hM : ∀ i j, (M i j).IsHomogeneous 1) :
    (minorPoly M r c).IsHomogeneous ω := by
  classical
  rw [minorPoly, Matrix.det_apply']
  refine MvPolynomial.IsHomogeneous.sum Finset.univ
    (fun e : Equiv.Perm (Fin ω) =>
      (((Equiv.Perm.sign e : ℤˣ) : ℤ) : MvPolynomial τ R) * ∏ i, M (r (e i)) (c i)) ω ?_
  intro e _
  have hc : ((((Equiv.Perm.sign e : ℤˣ) : ℤ)) : MvPolynomial τ R) =
      MvPolynomial.C (((Equiv.Perm.sign e : ℤˣ) : ℤ) : R) :=
    (map_intCast (MvPolynomial.C : R →+* MvPolynomial τ R)
      ((Equiv.Perm.sign e : ℤˣ) : ℤ)).symm
  rw [hc]
  have hprod : (∏ i : Fin ω, M (r (e i)) (c i)).IsHomogeneous ω := by
    have := MvPolynomial.IsHomogeneous.prod (Finset.univ)
      (fun i : Fin ω => M (r (e i)) (c i)) (fun _ => 1)
      (by intro i _; exact hM _ _)
    simpa using this
  simpa using
    (MvPolynomial.isHomogeneous_C τ (((Equiv.Perm.sign e : ℤˣ) : ℤ) : R)).mul hprod

/-- 极大子式的总次数 `≤ ω`。 -/
theorem minorPoly_totalDegree_le {m n τ : Type*}
    (M : Matrix m n (MvPolynomial τ R)) {ω : ℕ} (r : Fin ω → m) (c : Fin ω → n)
    (hM : ∀ i j, (M i j).IsHomogeneous 1) :
    (minorPoly M r c).totalDegree ≤ ω :=
  (minorPoly_isHomogeneous M r c hM).totalDegree_le

/-- 极大子式的每个单项式总次数恰为 `ω`。 -/
theorem minorPoly_monomial_degree {m n τ : Type*} [DecidableEq τ]
    (M : Matrix m n (MvPolynomial τ R)) {ω : ℕ} (r : Fin ω → m) (c : Fin ω → n)
    (hM : ∀ i j, (M i j).IsHomogeneous 1) {d : τ →₀ ℕ}
    (hd : d ∈ (minorPoly M r c).support) :
    ω = ∑ i ∈ d.support, d i :=
  (minorPoly_isHomogeneous M r c hM).degree_eq_sum_deg_support hd

/-- 极大子式的 support 基数 `≤ ω! · 2^ω`。 -/
theorem minorPoly_support_card_le {m n τ : Type*} [DecidableEq τ]
    (M : Matrix m n (MvPolynomial τ R)) {ω : ℕ} (r : Fin ω → m) (c : Fin ω → n)
    (hM : ∀ i j, (M i j).support.card ≤ 2) :
    (minorPoly M r c).support.card ≤ ω.factorial * 2 ^ ω := by
  classical
  rw [minorPoly]
  have h : ∀ i j : Fin ω, ((M.submatrix r c) i j).support.card ≤ 2 :=
    fun i j => hM (r i) (c j)
  have := det_support_card_le (M.submatrix r c) h
  simpa using this

/-! ### 变量矩阵束的极大子式 -/

variable {q ω : ℕ}

/-- **结论 20(2)（次数部分，变量矩阵束）。** `Q(λ) = λX - G` 的极大子式
作为 `X,G` 的多项式，总次数 `≤ ω`。 -/
theorem varPencil_minor_totalDegree_le (r : Fin ω → Fin q) (c : Fin ω → Fin ω) :
    (minorPoly (varPencil (R := R) q ω) r c).totalDegree ≤ ω :=
  minorPoly_totalDegree_le _ r c (fun i j => varPencil_entry_isHomogeneous q ω i j)

/-- **结论 20(2)（单项式计数，变量矩阵束）。** `Q(λ) = λX - G` 的极大子式
的 support 基数 `≤ ω! · 2^ω`。 -/
theorem varPencil_minor_support_card_le (r : Fin ω → Fin q) (c : Fin ω → Fin ω) :
    (minorPoly (varPencil (R := R) q ω) r c).support.card ≤ ω.factorial * 2 ^ ω :=
  minorPoly_support_card_le _ r c (fun i j => varPencil_entry_support_card_le q ω i j)

/-- **结论 20(2)（单项式形状，变量矩阵束）。** 极大子式的每个非零单项式
总次数恰为 `ω`。 -/
theorem varPencil_minor_monomial_degree (r : Fin ω → Fin q) (c : Fin ω → Fin ω)
    {d : PencilVar q ω →₀ ℕ} (hd : d ∈ (minorPoly (varPencil (R := R) q ω) r c).support) :
    ω = ∑ i ∈ d.support, d i :=
  minorPoly_monomial_degree _ r c (fun i j => varPencil_entry_isHomogeneous q ω i j) hd

/-! ### `P(λ) = λH - H_A = (λX - G)B` -/

/-- 把 `Polynomial R` 的系数嵌入变量多项式环的固定环同态。 -/
noncomputable def polyC (q ω : ℕ) : Polynomial R →+* MvPolynomial (PencilVar q ω) (Polynomial R) :=
  MvPolynomial.C

/-- `P(λ) = (λX - G)B`，其中 `B` 是（关于 `X,G` 的）常数矩阵。 -/
noncomputable def varPencilMul {q ω k : ℕ}
    (B : Matrix (Fin ω) (Fin k) (Polynomial R)) :
    Matrix (Fin q) (Fin k) (MvPolynomial (PencilVar q ω) (Polynomial R)) :=
  varPencil (R := R) q ω * B.map (polyC (R := R) q ω)

/-- `P = Q B` 的极大子式等于 `Q` 的极大子式乘以常数 `det B_{[ω],J'}`。 -/
theorem minorPoly_varPencilMul (B : Matrix (Fin ω) (Fin k) (Polynomial R))
    (r : Fin ω → Fin q) (c : Fin ω → Fin k) :
    minorPoly (varPencilMul (R := R) B) r c =
      minorPoly (varPencil (R := R) q ω) r id *
        MvPolynomial.C ((B.submatrix id c).det) := by
  classical
  have hsub : (varPencil (R := R) q ω * B.map (polyC (R := R) q ω)).submatrix r c
      = (varPencil (R := R) q ω).submatrix r id *
          (B.map (polyC (R := R) q ω)).submatrix id c := by
    apply Matrix.ext
    intro i j
    simp [Matrix.submatrix, Matrix.mul_apply]
  rw [minorPoly, varPencilMul, minorPoly, hsub, Matrix.det_mul]
  congr 1
  have hmap : (B.map (polyC (R := R) q ω)).submatrix id c
      = (B.submatrix id c).map (polyC (R := R) q ω) := rfl
  rw [hmap]
  exact (RingHom.map_det (polyC (R := R) q ω) (B.submatrix id c)).symm

/-- **结论 20(2)（次数部分，`P = QB`）。** `P(λ) = λH - H_A` 的极大子式
作为 `X,G` 的多项式，总次数 `≤ ω`。 -/
theorem varPencilMul_minor_totalDegree_le (B : Matrix (Fin ω) (Fin k) (Polynomial R))
    (r : Fin ω → Fin q) (c : Fin ω → Fin k) :
    (minorPoly (varPencilMul (R := R) B) r c).totalDegree ≤ ω := by
  rw [minorPoly_varPencilMul]
  calc (minorPoly (varPencil (R := R) q ω) r id *
        MvPolynomial.C ((B.submatrix id c).det)).totalDegree
      ≤ (minorPoly (varPencil (R := R) q ω) r id).totalDegree +
          (MvPolynomial.C ((B.submatrix id c).det)).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
    _ ≤ ω + 0 := Nat.add_le_add (varPencil_minor_totalDegree_le r id)
          (by rw [MvPolynomial.totalDegree_C])
    _ = ω := by omega

/-- **结论 20(2)（单项式计数，`P = QB`）。** `P(λ) = λH - H_A` 的极大子式
的 support 基数 `≤ ω! · 2^ω`。 -/
theorem varPencilMul_minor_support_card_le (B : Matrix (Fin ω) (Fin k) (Polynomial R))
    (r : Fin ω → Fin q) (c : Fin ω → Fin k) :
    (minorPoly (varPencilMul (R := R) B) r c).support.card ≤ ω.factorial * 2 ^ ω := by
  rw [minorPoly_varPencilMul]
  have hc : (MvPolynomial.C ((B.submatrix id c).det) :
      MvPolynomial (PencilVar q ω) (Polynomial R)).support.card ≤ 1 :=
    support_C_card_le_one (R := Polynomial R) ((B.submatrix id c).det)
  calc (minorPoly (varPencil (R := R) q ω) r id *
        MvPolynomial.C ((B.submatrix id c).det)).support.card
      ≤ ((minorPoly (varPencil (R := R) q ω) r id).support +
          (MvPolynomial.C ((B.submatrix id c).det) :
            MvPolynomial (PencilVar q ω) (Polynomial R)).support).card :=
          Finset.card_le_card (MvPolynomial.support_mul _ _)
    _ ≤ (minorPoly (varPencil (R := R) q ω) r id).support.card *
          (MvPolynomial.C ((B.submatrix id c).det) :
            MvPolynomial (PencilVar q ω) (Polynomial R)).support.card :=
          Finset.card_add_le
    _ ≤ (ω.factorial * 2 ^ ω) * 1 :=
          Nat.mul_le_mul (varPencil_minor_support_card_le r id) hc
    _ = ω.factorial * 2 ^ ω := by ring


/-- 两个极大子式乘积的次数不超过 `2ω`（对应 `ZᵀZ` 元素的次数界）。 -/
theorem varPencil_minor_mul_totalDegree_le {R : Type*} [CommRing R] {q ω : ℕ}
    (r₁ r₂ : Fin ω → Fin q) (c₁ c₂ : Fin ω → Fin ω) :
    (minorPoly (varPencil (R := R) q ω) r₁ c₁ *
      minorPoly (varPencil (R := R) q ω) r₂ c₂).totalDegree ≤ 2 * ω := by
  have h := MvPolynomial.totalDegree_mul
    (minorPoly (varPencil (R := R) q ω) r₁ c₁)
    (minorPoly (varPencil (R := R) q ω) r₂ c₂)
  have h₁ := varPencil_minor_totalDegree_le (R := R) r₁ c₁
  have h₂ := varPencil_minor_totalDegree_le (R := R) r₂ c₂
  omega

/-- 两个极大子式乘积的 support 基数不超过 `(ω!·2^ω)^2`。 -/
theorem varPencil_minor_mul_support_card_le {R : Type*} [CommRing R] {q ω : ℕ}
    [DecidableEq (PencilVar q ω)]
    (r₁ r₂ : Fin ω → Fin q) (c₁ c₂ : Fin ω → Fin ω) :
    (minorPoly (varPencil (R := R) q ω) r₁ c₁ *
      minorPoly (varPencil (R := R) q ω) r₂ c₂).support.card
      ≤ (ω.factorial * 2 ^ ω) ^ 2 := by
  have hsub := MvPolynomial.support_mul
    (minorPoly (varPencil (R := R) q ω) r₁ c₁)
    (minorPoly (varPencil (R := R) q ω) r₂ c₂)
  have hcard := Finset.card_le_card hsub
  have hadd := Finset.card_add_le (s := (minorPoly (varPencil (R := R) q ω) r₁ c₁).support)
    (t := (minorPoly (varPencil (R := R) q ω) r₂ c₂).support)
  have h₁ := varPencil_minor_support_card_le (R := R) r₁ c₁
  have h₂ := varPencil_minor_support_card_le (R := R) r₂ c₂
  calc _ ≤ _ := hcard
    _ ≤ _ := hadd
    _ ≤ (ω.factorial * 2 ^ ω) ^ 2 := by
        rw [pow_two]
        exact Nat.mul_le_mul h₁ h₂


end Q1.Section03_ParametricComplexity.Subsection01_SizeBounds.CoefficientSize
