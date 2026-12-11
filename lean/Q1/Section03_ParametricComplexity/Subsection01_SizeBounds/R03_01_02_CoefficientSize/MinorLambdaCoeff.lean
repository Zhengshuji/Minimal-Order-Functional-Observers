import Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.R02_04_03_InputCompressionBounds.Main
import Q1.Section03_ParametricComplexity.Subsection01_SizeBounds.R03_01_02_CoefficientSize.MinorShape

/-!
`Q1/Section03_ParametricComplexity/Subsection01_SizeBounds/R03_01_02_CoefficientSize/MinorLambdaCoeff.lean`

**结论 20(3) 的输入建模（代数侧）：极大子式的 `λ`-系数。**

`MinorShape.lean` 把变量矩阵束 `Q(λ) = λX - G` 写成 `MvPolynomial (PencilVar q ω) (Polynomial R)`：
`X,G` 的条目是变量，`λ` 留在系数环 `Polynomial R` 里。于是极大子式 `f = det Q_{I,J}`
是 `X,G` 的齐次 `ω` 次多项式，但结论 20(3) 说的是 `f` 的**每个 `λ`-系数**：
窗口矩阵 `Z` 的列正是这些系数，`ZᵀZ` 的元素是系数两两乘积之和。

本文件补上“从子式抽取 `λ`-系数”这一层，并证明系数保持子式的次数与单项式计数：

* `lamCoeff p t`：`p` 的 `λ^t` 系数，作为 `τ → R` 的多项式；
* `lamCoeff_coeff`：`(lamCoeff p t).coeff d = (p.coeff d).coeff t`；
* `lamCoeff_support_subset`：`(lamCoeff p t).support ⊆ p.support`；
* `lamCoeff_isHomogeneous`：`p` 齐次 `ω` 次 ⟹ 每个 `λ`-系数仍齐次 `ω` 次；
* `lamCoeff_totalDegree_le`、`lamCoeff_monomial_degree`、`lamCoeff_support_card_le`；
* `lamCoeff_eq_zero_of_natDegree_lt`：`λ`-次数 `< t` 时系数为 `0`
  （据此子式只有 `0, …, ω` 这些 `λ`-系数，窗口宽 `2ω` 足够）；
* 变量矩阵束的实例：`varPencil_minor_lamCoeff_*`，以及 `ZᵀZ` 元素（两个系数之积）
  的总次数 `≤ 2ω`、support 基数 `≤ (ω!·2^ω)^2`。

**未覆盖部分。** 本文件只做“子式 → 系数”的代数形状；把输入有理数据 `H = L₀N`、
`H_A = L₀AN` 代入并构造 `B`、`H = XB` 的建模（以及 `r = 0` 时的清分母）仍属缺口，
见 `TODO_LEAN.md`。

无 `sorry`、无 `admit`、无新公理。
-/

open Matrix MvPolynomial

open scoped BigOperators Pointwise

open Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.InputCompressionBounds

namespace Q1.Section03_ParametricComplexity.Subsection01_SizeBounds.CoefficientSize


variable {R : Type*} [CommRing R]

/-! ## 1.  `λ`-系数抽取 -/

/-- **`λ`-系数抽取。** 对 `p : MvPolynomial τ (Polynomial R)`（`λ` 在系数环中），
`lamCoeff p t` 是 `p` 的 `λ^t` 系数，作为 `τ → R` 的多项式。 -/
noncomputable def lamCoeff {τ : Type*} [DecidableEq τ]
    (p : MvPolynomial τ (Polynomial R)) (t : ℕ) : MvPolynomial τ R :=
  ∑ d ∈ p.support, MvPolynomial.monomial d ((p.coeff d).coeff t)

/-- **逐单项式抽取。** -/
theorem lamCoeff_coeff {τ : Type*} [DecidableEq τ]
    (p : MvPolynomial τ (Polynomial R)) (t : ℕ) (d : τ →₀ ℕ) :
    (lamCoeff p t).coeff d = (p.coeff d).coeff t := by
  classical
  have hcoe : (lamCoeff p t).coeff d
      = ∑ b ∈ p.support,
          (MvPolynomial.monomial b ((p.coeff b).coeff t)).coeff d := by
    rw [lamCoeff, MvPolynomial.coeff_sum]
  rw [hcoe]
  by_cases hd : d ∈ p.support
  · refine (Finset.sum_eq_single d ?_ ?_).trans ?_
    · intro b _ hbd
      rw [MvPolynomial.coeff_monomial]
      simp [hbd]
    · intro hd'
      exact absurd hd hd'
    · rw [MvPolynomial.coeff_monomial]
      simp
  · have hp : p.coeff d = 0 := by
      by_contra h
      exact hd ((MvPolynomial.mem_support_iff).mpr h)
    rw [hp, Polynomial.coeff_zero]
    refine Finset.sum_eq_zero ?_
    intro b hb
    rw [MvPolynomial.coeff_monomial]
    have hbd : b ≠ d := by
      intro h
      exact hd (h ▸ hb)
    simp [hbd]

/-- 抽取不产生新的单项式：`(lamCoeff p t).support ⊆ p.support`。 -/
theorem lamCoeff_support_subset {τ : Type*} [DecidableEq τ]
    (p : MvPolynomial τ (Polynomial R)) (t : ℕ) :
    (lamCoeff p t).support ⊆ p.support := by
  intro d hd
  rw [MvPolynomial.mem_support_iff] at hd ⊢
  rw [lamCoeff_coeff] at hd
  intro hp
  exact hd (by rw [hp]; exact Polynomial.coeff_zero t)

/-- **`λ`-系数保持齐次次数。** 若 `p` 关于 `τ` 变量齐次 `ω` 次，
则每个 `λ`-系数也齐次 `ω` 次（`λ` 是系数环中的常数，不参与 `τ`-次数）。 -/
theorem lamCoeff_isHomogeneous {τ : Type*} [DecidableEq τ] {ω : ℕ}
    (p : MvPolynomial τ (Polynomial R)) (t : ℕ) (hp : p.IsHomogeneous ω) :
    (lamCoeff p t).IsHomogeneous ω := by
  intro d hd
  rw [lamCoeff_coeff] at hd
  exact hp (fun hp0 => hd (by rw [hp0]; exact Polynomial.coeff_zero t))

/-- **次数界。** 齐次子式的每个 `λ`-系数总次数 `≤ ω`。 -/
theorem lamCoeff_totalDegree_le {τ : Type*} [DecidableEq τ] {ω : ℕ}
    (p : MvPolynomial τ (Polynomial R)) (t : ℕ) (hp : p.IsHomogeneous ω) :
    (lamCoeff p t).totalDegree ≤ ω :=
  (lamCoeff_isHomogeneous p t hp).totalDegree_le

/-- **单项式形状。** 齐次子式的每个 `λ`-系数的每个非零单项式总次数恰为 `ω`。 -/
theorem lamCoeff_monomial_degree {τ : Type*} [DecidableEq τ] {ω : ℕ}
    (p : MvPolynomial τ (Polynomial R)) (t : ℕ) (hp : p.IsHomogeneous ω)
    {d : τ →₀ ℕ} (hd : d ∈ (lamCoeff p t).support) :
    ω = ∑ i ∈ d.support, d i :=
  (lamCoeff_isHomogeneous p t hp).degree_eq_sum_deg_support hd

/-- **单项式计数。** 抽取不增加 support 基数。 -/
theorem lamCoeff_support_card_le {τ : Type*} [DecidableEq τ]
    (p : MvPolynomial τ (Polynomial R)) (t : ℕ) :
    (lamCoeff p t).support.card ≤ p.support.card :=
  Finset.card_le_card (lamCoeff_support_subset p t)

/-- **列数有限。** 若 `p` 每个单项式的 `λ`-次数 `≤ D`，则 `t > D` 时
`lamCoeff p t = 0`。这正是窗口矩阵只需 `2ω` 列（`t ≤ 2ω - 1`）的代数依据：
子式的 `λ`-次数 `≤ ω`，移位后 `t - j < ω ≤ 2ω - 1`。 -/
theorem lamCoeff_eq_zero_of_natDegree_lt {τ : Type*} [DecidableEq τ]
    (p : MvPolynomial τ (Polynomial R)) {D t : ℕ}
    (hdeg : ∀ d, (p.coeff d).natDegree ≤ D) (ht : D < t) :
    lamCoeff p t = 0 := by
  classical
  ext d
  rw [lamCoeff_coeff]
  simpa using Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg d) ht)

/-! ## 2.  变量矩阵束的极大子式：`λ`-系数 -/

variable {q ω : ℕ}

/-- **结论 20(3)（次数部分，单个 `λ`-系数）。** `Q(λ) = λX - G` 的极大子式的
每个 `λ`-系数作为 `X,G` 的多项式，总次数 `≤ ω`。 -/
theorem varPencil_minor_lamCoeff_totalDegree_le
    (r : Fin ω → Fin q) (c : Fin ω → Fin ω) (t : ℕ) :
    (lamCoeff (minorPoly (varPencil (R := R) q ω) r c) t).totalDegree ≤ ω :=
  lamCoeff_totalDegree_le _ t
    (minorPoly_isHomogeneous _ r c (fun i j => varPencil_entry_isHomogeneous q ω i j))

/-- **结论 20(3)（单项式形状，单个 `λ`-系数）。** 每个 `λ`-系数齐次 `ω` 次。 -/
theorem varPencil_minor_lamCoeff_isHomogeneous
    (r : Fin ω → Fin q) (c : Fin ω → Fin ω) (t : ℕ) :
    (lamCoeff (minorPoly (varPencil (R := R) q ω) r c) t).IsHomogeneous ω :=
  lamCoeff_isHomogeneous _ t
    (minorPoly_isHomogeneous _ r c (fun i j => varPencil_entry_isHomogeneous q ω i j))

/-- **结论 20(3)（单项式计数，单个 `λ`-系数）。** 每个 `λ`-系数的 support 基数
`≤ ω! · 2^ω`（与子式本身相同的计数，见 `MinorShape`）。 -/
theorem varPencil_minor_lamCoeff_support_card_le
    (r : Fin ω → Fin q) (c : Fin ω → Fin ω) (t : ℕ) :
    (lamCoeff (minorPoly (varPencil (R := R) q ω) r c) t).support.card
      ≤ ω.factorial * 2 ^ ω :=
  le_trans (lamCoeff_support_card_le _ t)
    (varPencil_minor_support_card_le r c)

/-- **结论 20(3)：`ZᵀZ` 元素的总次数 `≤ 2ω`。** 两个 `λ`-系数之积（即 Gram 条目的
一个被加项）是 `X,G` 的 `2ω` 次多项式。 -/
theorem varPencil_minor_lamCoeff_mul_totalDegree_le
    (r : Fin ω → Fin q) (c : Fin ω → Fin ω) (t t' : ℕ) :
    (lamCoeff (minorPoly (varPencil (R := R) q ω) r c) t *
      lamCoeff (minorPoly (varPencil (R := R) q ω) r c) t').totalDegree
      ≤ 2 * ω := by
  have h := (varPencil_minor_lamCoeff_isHomogeneous (R := R) r c t).mul
    (varPencil_minor_lamCoeff_isHomogeneous (R := R) r c t')
  have hle := h.totalDegree_le
  omega

/-- **结论 20(3)：`ZᵀZ` 元素的 support 计数 `≤ (ω!·2^ω)^2`。** -/
theorem varPencil_minor_lamCoeff_mul_support_card_le
    (r : Fin ω → Fin q) (c : Fin ω → Fin ω) (t t' : ℕ) :
    (lamCoeff (minorPoly (varPencil (R := R) q ω) r c) t *
      lamCoeff (minorPoly (varPencil (R := R) q ω) r c) t').support.card
      ≤ (ω.factorial * 2 ^ ω) ^ 2 := by
  have hprod := MvPolynomial.support_mul
    (lamCoeff (minorPoly (varPencil (R := R) q ω) r c) t)
    (lamCoeff (minorPoly (varPencil (R := R) q ω) r c) t')
  have h1 := varPencil_minor_lamCoeff_support_card_le (R := R) r c t
  have h2 := varPencil_minor_lamCoeff_support_card_le (R := R) r c t'
  calc (lamCoeff (minorPoly (varPencil (R := R) q ω) r c) t *
        lamCoeff (minorPoly (varPencil (R := R) q ω) r c) t').support.card
      ≤ ((lamCoeff (minorPoly (varPencil (R := R) q ω) r c) t).support +
          (lamCoeff (minorPoly (varPencil (R := R) q ω) r c) t').support).card :=
        Finset.card_le_card hprod
    _ ≤ (lamCoeff (minorPoly (varPencil (R := R) q ω) r c) t).support.card *
          (lamCoeff (minorPoly (varPencil (R := R) q ω) r c) t').support.card :=
        Finset.card_add_le
    _ ≤ (ω.factorial * 2 ^ ω) * (ω.factorial * 2 ^ ω) :=
        Nat.mul_le_mul h1 h2
    _ = (ω.factorial * 2 ^ ω) ^ 2 := by ring


end Q1.Section03_ParametricComplexity.Subsection01_SizeBounds.CoefficientSize
