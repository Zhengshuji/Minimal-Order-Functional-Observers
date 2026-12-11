import Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.R02_04_02_InputCompressionBounds.Main
import Q1.Section03_ParametricComplexity.Subsection01_SizeBounds.R03_01_02_CoefficientSize.RatPencil
import Q1.Section03_ParametricComplexity.Subsection01_SizeBounds.R03_01_02_CoefficientSize.WindowModel

/-!
`Q1/Section03_ParametricComplexity/Subsection01_SizeBounds/R03_01_02_CoefficientSize/MinorEnum.lean`

**结论 20(3) 的极大子式枚举：把 `ω`-元行列指标集遍历成 `C(q,ω)·C(k,ω)` 个下标。**

结论 20(3) 的窗口矩阵 `Z` 有 `C(q,ω)·C(k,ω)·ω` 行：每个极大子式（行集 `I ⊆ Fin q`、
列集 `J ⊆ Fin k`，各有 `ω` 个元素）贡献 `ω` 个移位。此前 `WindowModel.lean` 只把
系数数组 `c : Fin s → Fin ω → ℤ` 当作给定输入，`RatPencil.lean` 的
`intPencil_window_gramEntry_bitLen_le_47` 里 `ri, ci` 也是**任意选取**的
`Fin (C(q,ω)·C(k,ω)) → Fin ω → _`，没有说明它们是否恰好遍历全部极大子式。

本文件补上这一层：

* `MinorRows q ω` / `MinorCols k ω`：`ω`-元行/列指标集的类型；
* `minorRowsEquivFin` / `minorColsEquivFin`：`{I // I.card = ω} ≃ Fin (q.choose ω)`，
  由 `Fintype.card_finset_len` 与 `Fintype.equivFinOfCardEq` 给出；
* **`minorIndex`**：`MinorRows q ω × MinorCols k ω ≃ Fin (q.choose ω * k.choose ω)`；
* `minorRow` / `minorCol`：用 `Finset.orderEmbOfFin` 把指标集变成严格递增的
  `Fin ω → Fin q` / `Fin ω → Fin k` 行列嵌入；
* `minorRowEmb` / `minorColEmb`：枚举下标 `i` 对应的行列嵌入（即第 `i` 个极大子式）；
* `minorRow_range` / `minorCol_range` / `minorRow_strictMono`：嵌入的像恰是指标集、
  且严格递增；
* `minorRowEmb_minorIndex` / `minorColEmb_minorIndex`：枚举与指标集互逆；
* `exists_minorIndex_rowEmb`：**穷尽性**——任意指标集 `(I,J)` 都出现在枚举中；
* `minorIndex_eq_of_rowEmb_colEmb`、`existsUnique_minorIndex_rowEmb`：**唯一性**——
  每个极大子式恰出现一次；
* `minorEmb_pair_injective`：`i ↦ (minorRowEmb i, minorColEmb i)` 是单射；
* `sum_minorEmb_eq_sum_pairs`：**遍历恒等式**——对枚举下标的求和等于对全部
  `(I,J)` 的求和（这是纸面“遍历全部 `C(q,ω)·C(k,ω)` 个极大子式”的 Lean 形式）；
* `majorMinorCoeff`：由枚举给出的全部极大子式的 `λ`-系数数组；
* `majorMinorCoeff_minorIndex`：第 `i` 个系数数组就是第 `i` 个极大子式的系数；
* `windowZ_gramEntry_eq_sum_all_minors`：`ZᵀZ` 的条目写成了“对全部极大子式与移位”
  的三重和，把枚举真正接到 `WindowModel.lean` 的窗口矩阵上；
* `intPencil_window_gramEntry_bitLen_le_47_enumerated`：**结论 20(3) 的枚举版**——
  用上述全部子式的系数数组实例化 `windowZ_gramEntry_bitLen_le_47`，仍得
  `ZᵀZ` 条目位长 `≤ 47 n³L`。

**未覆盖部分。** 本文件只做“把极大子式指标枚举清楚”这一层：`r = 0` 时把有理输入
清分母成整数数据（`RatPencilRational.lean`）以及输入建模 `H = L₀N`、`H_A = L₀AN`
仍未接上，见 `TODO_LEAN.md`。

无 `sorry`、无 `admit`、无新公理。
-/

open Matrix

open Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.RationalBasis

open Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.InputCompressionBounds

namespace Q1.Section03_ParametricComplexity.Subsection01_SizeBounds.CoefficientSize


/-! ## 1.  `ω`-元指标集与它们的枚举 -/

/-- `q × q` 矩阵的行指标集：`Fin q` 的 `ω`-元子集。 -/
abbrev MinorRows (q ω : ℕ) : Type := {I : Finset (Fin q) // I.card = ω}

/-- 列指标集：`Fin k` 的 `ω`-元子集。 -/
abbrev MinorCols (k ω : ℕ) : Type := {J : Finset (Fin k) // J.card = ω}

/-- **行指标集 ↔ `Fin (q.choose ω)`。** 由 `Fintype.card_finset_len` 给出的基数
`C(q,ω)` 与 `Fintype.equivFinOfCardEq` 得到。 -/
noncomputable def minorRowsEquivFin (q ω : ℕ) : MinorRows q ω ≃ Fin (q.choose ω) :=
  Fintype.equivFinOfCardEq (by simp)

/-- **列指标集 ↔ `Fin (k.choose ω)`。** -/
noncomputable def minorColsEquivFin (k ω : ℕ) : MinorCols k ω ≃ Fin (k.choose ω) :=
  Fintype.equivFinOfCardEq (by simp)

/-- **极大子式指标等价。** `ω`-元行指标集与列指标集的配对，恰好被
`C(q,ω)·C(k,ω)` 个下标遍历一次：

  `MinorRows q ω × MinorCols k ω ≃ Fin (q.choose ω * k.choose ω)`。 -/
noncomputable def minorIndex (q k ω : ℕ) :
    MinorRows q ω × MinorCols k ω ≃ Fin (q.choose ω * k.choose ω) :=
  (Equiv.prodCongr (minorRowsEquivFin q ω) (minorColsEquivFin k ω)).trans finProdFinEquiv

/-- **行嵌入。** 把行指标集 `I` 变成严格递增的 `Fin ω → Fin q`
（Mathlib 的 `Finset.orderEmbOfFin`）。 -/
noncomputable def minorRow {q ω : ℕ} (I : MinorRows q ω) : Fin ω → Fin q :=
  I.1.orderEmbOfFin I.2

/-- **列嵌入。** 把列指标集 `J` 变成严格递增的 `Fin ω → Fin k`。 -/
noncomputable def minorCol {k ω : ℕ} (J : MinorCols k ω) : Fin ω → Fin k :=
  J.1.orderEmbOfFin J.2

/-- 枚举下标 `i` 所对应的指标集对：`minorIndex` 的逆。 -/
noncomputable def minorPairOfIndex (q k ω : ℕ) (i : Fin (q.choose ω * k.choose ω)) :
    MinorRows q ω × MinorCols k ω :=
  (minorIndex q k ω).symm i

/-- **第 `i` 个极大子式的行嵌入。** -/
noncomputable def minorRowEmb (q k ω : ℕ) (i : Fin (q.choose ω * k.choose ω)) :
    Fin ω → Fin q :=
  minorRow (minorPairOfIndex q k ω i).1

/-- **第 `i` 个极大子式的列嵌入。** -/
noncomputable def minorColEmb (q k ω : ℕ) (i : Fin (q.choose ω * k.choose ω)) :
    Fin ω → Fin k :=
  minorCol (minorPairOfIndex q k ω i).2

/-! ## 2.  嵌入的基本性质：像 = 指标集，严格递增 -/

theorem minorRow_mem {q ω : ℕ} (I : MinorRows q ω) (i : Fin ω) :
    minorRow I i ∈ I.1 :=
  I.1.orderEmbOfFin_mem I.2 i

theorem minorCol_mem {k ω : ℕ} (J : MinorCols k ω) (i : Fin ω) :
    minorCol J i ∈ J.1 :=
  J.1.orderEmbOfFin_mem J.2 i

theorem minorRow_range {q ω : ℕ} (I : MinorRows q ω) :
    Set.range (minorRow I) = ↑I.1 :=
  I.1.range_orderEmbOfFin I.2

theorem minorCol_range {k ω : ℕ} (J : MinorCols k ω) :
    Set.range (minorCol J) = ↑J.1 :=
  J.1.range_orderEmbOfFin J.2

theorem minorRow_strictMono {q ω : ℕ} (I : MinorRows q ω) : StrictMono (minorRow I) :=
  (I.1.orderEmbOfFin I.2).strictMono

theorem minorCol_strictMono {k ω : ℕ} (J : MinorCols k ω) : StrictMono (minorCol J) :=
  (J.1.orderEmbOfFin J.2).strictMono

/-! ## 3.  枚举的逆与穷尽性 -/

@[simp]
theorem minorPairOfIndex_minorIndex (q k ω : ℕ) (I : MinorRows q ω)
    (J : MinorCols k ω) :
    minorPairOfIndex q k ω (minorIndex q k ω (I, J)) = (I, J) :=
  (minorIndex q k ω).symm_apply_apply (I, J)

/-- **枚举到指标集：行嵌入。** -/
@[simp]
theorem minorRowEmb_minorIndex (q k ω : ℕ) (I : MinorRows q ω) (J : MinorCols k ω) :
    minorRowEmb q k ω (minorIndex q k ω (I, J)) = minorRow I := by
  simp [minorRowEmb]

/-- **枚举到指标集：列嵌入。** -/
@[simp]
theorem minorColEmb_minorIndex (q k ω : ℕ) (I : MinorRows q ω) (J : MinorCols k ω) :
    minorColEmb q k ω (minorIndex q k ω (I, J)) = minorCol J := by
  simp [minorColEmb]

/-- **穷尽性：每个极大子式都出现在枚举中。** 任意 `ω`-元行、列指标集 `(I,J)`，
都存在下标 `i` 使得第 `i` 个极大子式的行列嵌入恰是 `(I,J)` 的递增嵌入。 -/
theorem exists_minorIndex_rowEmb (q k ω : ℕ) (I : MinorRows q ω) (J : MinorCols k ω) :
    ∃ i : Fin (q.choose ω * k.choose ω),
      minorRowEmb q k ω i = minorRow I ∧ minorColEmb q k ω i = minorCol J :=
  ⟨minorIndex q k ω (I, J), minorRowEmb_minorIndex q k ω I J,
    minorColEmb_minorIndex q k ω I J⟩

/-- 由行列嵌入反推指标集对：相同的行列嵌入给出相同的 `(I,J)`。 -/
theorem minorPairOfIndex_eq_of_rowEmb_colEmb {q k ω : ℕ}
    {i : Fin (q.choose ω * k.choose ω)} {I : MinorRows q ω} {J : MinorCols k ω}
    (h1 : minorRowEmb q k ω i = minorRow I)
    (h2 : minorColEmb q k ω i = minorCol J) :
    minorPairOfIndex q k ω i = (I, J) := by
  have hfst : (minorPairOfIndex q k ω i).1 = I := by
    apply Subtype.ext
    have hr : ((minorPairOfIndex q k ω i).1.1 : Set (Fin q)) = ↑I.1 := by
      simpa only [minorRowEmb, minorRow_range] using congrArg Set.range h1
    exact Finset.coe_inj.mp hr
  have hsnd : (minorPairOfIndex q k ω i).2 = J := by
    apply Subtype.ext
    have hr : ((minorPairOfIndex q k ω i).2.1 : Set (Fin k)) = ↑J.1 := by
      simpa only [minorColEmb, minorCol_range] using congrArg Set.range h2
    exact Finset.coe_inj.mp hr
  rw [Prod.ext_iff]
  exact ⟨hfst, hsnd⟩

/-- 由行列嵌入反推枚举下标：若第 `i` 个极大子式是 `(I,J)`，则
`i = minorIndex (I,J)`。 -/
theorem minorIndex_eq_of_rowEmb_colEmb {q k ω : ℕ}
    {i : Fin (q.choose ω * k.choose ω)} {I : MinorRows q ω} {J : MinorCols k ω}
    (h1 : minorRowEmb q k ω i = minorRow I)
    (h2 : minorColEmb q k ω i = minorCol J) :
    i = minorIndex q k ω (I, J) := by
  have hpair : (minorIndex q k ω).symm i = (I, J) :=
    minorPairOfIndex_eq_of_rowEmb_colEmb h1 h2
  have hsymm : (minorIndex q k ω).symm i
      = (minorIndex q k ω).symm (minorIndex q k ω (I, J)) := by
    rw [hpair, (minorIndex q k ω).symm_apply_apply]
  exact (minorIndex q k ω).symm.injective hsymm

/-- **唯一性：每个极大子式恰出现一次。** -/
theorem existsUnique_minorIndex_rowEmb (q k ω : ℕ) (I : MinorRows q ω)
    (J : MinorCols k ω) :
    ∃! i : Fin (q.choose ω * k.choose ω),
      minorRowEmb q k ω i = minorRow I ∧ minorColEmb q k ω i = minorCol J := by
  refine ⟨minorIndex q k ω (I, J),
    ⟨minorRowEmb_minorIndex q k ω I J, minorColEmb_minorIndex q k ω I J⟩, ?_⟩
  intro i hi
  exact minorIndex_eq_of_rowEmb_colEmb hi.1 hi.2

/-- **配对嵌入是单射。** 不同的枚举下标给出不同的行列指标集对，即枚举不重复。 -/
theorem minorEmb_pair_injective (q k ω : ℕ) :
    Function.Injective
      (fun i : Fin (q.choose ω * k.choose ω) =>
        (minorRowEmb q k ω i, minorColEmb q k ω i)) := by
  intro i j hij
  have h1 : minorRowEmb q k ω i = minorRowEmb q k ω j := congrArg Prod.fst hij
  have h2 : minorColEmb q k ω i = minorColEmb q k ω j := congrArg Prod.snd hij
  have hpair : minorPairOfIndex q k ω i = minorPairOfIndex q k ω j := by
    have h := minorPairOfIndex_eq_of_rowEmb_colEmb (q := q) (k := k) (ω := ω)
      (i := i) (I := (minorPairOfIndex q k ω j).1) (J := (minorPairOfIndex q k ω j).2)
      (by simpa [minorRowEmb] using h1) (by simpa [minorColEmb] using h2)
    simpa using h
  exact (minorIndex q k ω).symm.injective hpair

/-! ## 4.  遍历恒等式：对枚举求和 = 对全部极大子式求和 -/

/-- **遍历全部极大子式。** 对任意定义在行列嵌入上的量 `F`，按枚举下标 `i` 求和
等于先对全部行指标集 `I`、再对全部列指标集 `J` 求和；这正是纸面“遍历
`C(q,ω)·C(k,ω)` 个极大子式”的 Lean 形式。 -/
theorem sum_minorEmb_eq_sum_pairs {M : Type*} [AddCommMonoid M] {q k ω : ℕ}
    (F : (Fin ω → Fin q) → (Fin ω → Fin k) → M) :
    (∑ i : Fin (q.choose ω * k.choose ω),
        F (minorRowEmb q k ω i) (minorColEmb q k ω i))
      = ∑ I : MinorRows q ω, ∑ J : MinorCols k ω, F (minorRow I) (minorCol J) := by
  rw [← Equiv.sum_comp (minorIndex q k ω)
    (fun i => F (minorRowEmb q k ω i) (minorColEmb q k ω i))]
  rw [Fintype.sum_prod_type]
  simp only [minorRowEmb_minorIndex, minorColEmb_minorIndex]

/-! ## 5.  由枚举给出的全部极大子式的 `λ`-系数数组 -/

/-- **全部极大子式的 `λ`-系数数组。** 第 `i` 个极大子式（行列嵌入由 `minorIndex`
给出）的 `λ^s` 系数，即 `WindowModel.windowZ` 所需要的系数数组
`c : Fin (C(q,ω)·C(k,ω)) → Fin ω → ℤ`。 -/
noncomputable def majorMinorCoeff (q k ω : ℕ)
    (P : Matrix (Fin q) (Fin k) (Polynomial ℤ))
    (i : Fin (q.choose ω * k.choose ω)) (s : Fin ω) : ℤ :=
  (P.submatrix (minorRowEmb q k ω i) (minorColEmb q k ω i)).det.coeff (s : ℕ)

/-- **系数数组的第 `i` 项就是第 `i` 个极大子式的系数。** -/
theorem majorMinorCoeff_minorIndex (q k ω : ℕ)
    (P : Matrix (Fin q) (Fin k) (Polynomial ℤ)) (I : MinorRows q ω)
    (J : MinorCols k ω) (s : Fin ω) :
    majorMinorCoeff q k ω P (minorIndex q k ω (I, J)) s
      = (P.submatrix (minorRow I) (minorCol J)).det.coeff (s : ℕ) := by
  simp [majorMinorCoeff]

/-- **每个极大子式都作为某个系数数组出现。** -/
theorem exists_majorMinorCoeff_eq (q k ω : ℕ)
    (P : Matrix (Fin q) (Fin k) (Polynomial ℤ)) (I : MinorRows q ω)
    (J : MinorCols k ω) (s : Fin ω) :
    ∃ i : Fin (q.choose ω * k.choose ω),
      majorMinorCoeff q k ω P i s
        = (P.submatrix (minorRow I) (minorCol J)).det.coeff (s : ℕ) :=
  ⟨minorIndex q k ω (I, J), majorMinorCoeff_minorIndex q k ω P I J s⟩

/-! ## 6.  接到窗口矩阵：`ZᵀZ` = 对全部极大子式与移位的和 -/

/-- **结论 20(3)：`ZᵀZ` 的条目是全部极大子式、全部移位上的和。**
把 `windowZ_gramEntry_eq_sum` 的行指标 `Fin (C(q,ω)·C(k,ω))` 用 `minorIndex`
重新索引，再按乘积类型拆开，即得

  `(ZᵀZ) t t' = ∑_{I,J} ∑_{j<ω} Z_{(i(I,J),j),t} · Z_{(i(I,J),j),t'}`，

其中 `Z` 的系数数组就是全部极大子式的 `λ`-系数（`majorMinorCoeff`）。 -/
theorem windowZ_gramEntry_eq_sum_all_minors {q k ω : ℕ}
    (P : Matrix (Fin q) (Fin k) (Polynomial ℤ)) (t t' : Fin (2 * ω)) :
    ((windowZ (q.choose ω * k.choose ω) ω (majorMinorCoeff q k ω P))ᵀ *
        windowZ (q.choose ω * k.choose ω) ω (majorMinorCoeff q k ω P)) t t'
      = ∑ I : MinorRows q ω, ∑ J : MinorCols k ω, ∑ j : Fin ω,
          windowEntry (majorMinorCoeff q k ω P) (minorIndex q k ω (I, J), j) t *
            windowEntry (majorMinorCoeff q k ω P)
              (minorIndex q k ω (I, J), j) t' := by
  rw [windowZ_gramEntry_eq_sum (majorMinorCoeff q k ω P)]
  rw [Fintype.sum_prod_type]
  rw [← Equiv.sum_comp (minorIndex q k ω)
    (fun i : Fin (q.choose ω * k.choose ω) =>
      ∑ j : Fin ω, windowEntry (majorMinorCoeff q k ω P) (i, j) t *
        windowEntry (majorMinorCoeff q k ω P) (i, j) t')]
  rw [Fintype.sum_prod_type]

/-! ## 7.  结论 20(3) 的枚举版位长界 -/

/-- **结论 20(3) / 附录 A 结论 30（全部极大子式枚举版）：`ZᵀZ` 条目位长 `≤ 47 n³L`。**
系数数组 `c` 取为由 `minorIndex` 枚举出的**全部** `C(q,ω)·C(k,ω)` 个极大子式的
`λ`-系数（`majorMinorCoeff`），而不是任意选取的 `ri, ci`；由
`intPencil_window_gramEntry_bitLen_le_47` 即得该界。 -/
theorem intPencil_window_gramEntry_bitLen_le_47_enumerated {q k ω n L : ℕ}
    (H HA : Matrix (Fin q) (Fin k) ℤ)
    (hq : q ≤ n) (hk : k ≤ n) (hω : ω ≤ n) (hn : 1 ≤ n) (hL4 : 4 ≤ L)
    (hH : ∀ i j, bitLenInt (H i j) ≤ 18 * n ^ 2 * L)
    (hHA : ∀ i j, bitLenInt (HA i j) ≤ 20 * n ^ 2 * L) (t t' : Fin (2 * ω)) :
    bitLenInt (((windowZ (q.choose ω * k.choose ω) ω
          (majorMinorCoeff q k ω (intPencil H HA)))ᵀ *
        windowZ (q.choose ω * k.choose ω) ω
          (majorMinorCoeff q k ω (intPencil H HA))) t t') ≤ 47 * n ^ 3 * L :=
  intPencil_window_gramEntry_bitLen_le_47 H HA (minorRowEmb q k ω) (minorColEmb q k ω)
    hq hk hω hn hL4 hH hHA t t'


end Q1.Section03_ParametricComplexity.Subsection01_SizeBounds.CoefficientSize
