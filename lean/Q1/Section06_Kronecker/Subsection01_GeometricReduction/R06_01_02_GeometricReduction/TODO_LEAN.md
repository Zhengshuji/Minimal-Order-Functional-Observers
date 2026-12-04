# TODO_LEAN：06.01.02 核丛、截面与可行空间

**当前状态**：`sectionDimension` 是已定义的分裂次数账本。先形成可检查的有限维截面接口，再接纸面 H1/H3 的几何来源。

## 可检查的中间目标

`F₀` 表示环境的全局截面空间，`Q₀` 表示商的全局截面空间。正合关系由 `ker` 和 `Surjective` 表达。以下均为拟证目标。

~~~lean
import Q1.All

set_option autoImplicit false
open Module
open Q1.Section06_Kronecker.Subsection01_GeometricReduction.GeometricReduction060102

namespace SectionsDraft
variable {K F₀ F₁ Q₀ Q₁ : Type*} [Field K]
variable [AddCommGroup F₀] [Module K F₀] [FiniteDimensional K F₀]
variable [AddCommGroup F₁] [Module K F₁] [FiniteDimensional K F₁]
variable [AddCommGroup Q₀] [Module K Q₀] [FiniteDimensional K Q₀]
variable [AddCommGroup Q₁] [Module K Q₁] [FiniteDimensional K Q₁]

-- 1. finrank_section_quotient
#check (fun (q₀ : F₀ →ₗ[K] Q₀) (es : List ℕ) (_ : Function.Surjective q₀)
    (_ : finrank K ↥q₀.ker = sectionDimension es) =>
  finrank K Q₀ = finrank K F₀ - sectionDimension es)

-- 2. sections_multiplication_descends
#check (fun (q₁ : F₁ →ₗ[K] Q₁) (q₀ : F₀ →ₗ[K] Q₀)
    (m : F₁ →ₗ[K] F₀) (_ : q₁.range = ⊤)
    (_ : q₁.ker ≤ (q₀.comp m).ker) =>
  ∃! mQ : Q₁ →ₗ[K] Q₀, mQ.comp q₁ = q₀.comp m)

-- 3. quotient_multiplication_injective
#check (fun (q₁ : F₁ →ₗ[K] Q₁) (q₀ : F₀ →ₗ[K] Q₀)
    (m : F₁ →ₗ[K] F₀) (mQ : Q₁ →ₗ[K] Q₀)
    (_ : Function.Surjective q₁) (_ : mQ.comp q₁ = q₀.comp m)
    (_ : (q₀.comp m).ker ≤ q₁.ker) => Function.Injective mQ)
end SectionsDraft
~~~

## 实施顺序

1. 目标 1 用 `LinearMap.finrank_range_add_finrank_ker`，由满射把值域替换成 `⊤`，再以 `omega` 化为差。把 `R06_01_02_GeometricReduction.Main.sectionDimension_cons` 与 `Module.finrank_prod` 接到分裂型逐块长度。
2. 目标 2 可用 `LinearMap.exists_rightInverse_of_surjective` 对 `q₁` 取截面 `s`，定义 `mQ := q₀.comp (m.comp s)`。比较 `s(q₁ x)-x`，它落在核内，故 `q₀(m(s(q₁ x)))=q₀(m x)`。唯一性由 `q₁` 满射及 `LinearMap.ext`。
3. 目标 3 把 `mQ y=0` 拉回 `y=q₁ x`，由核包含推出 `q₁ x=0`。然后用 `LinearMap.ker_eq_bot`。同一个交换图中，乘任意非零一次式的商映射须单射，再取对偶得到全频率满射。
4. 几何接合保留 H1/H3 的独立证明任务。H1 需要证明同一丛态射诱导两次满射，而目标 2 只是线性层。H3 需要由截面正合及核关系推出第 3 步的核包含。列在每点独立、含无穷远仍是前提。正向的非负分裂次数来自纸面上的上同调消失条件，单从环境各块次数非负无法推出。
5. 几何对象引入前，可把核丛的两组截面作为子空间并记录交换式。对偶零化子抽取 `W` 时，分别检查包含关系反转和维数公式；把有理坐标来源与 06.01.01 分开验收。

~~~bash
cd lean
lake build Q1.Section06_Kronecker.Subsection01_GeometricReduction.R06_01_02_GeometricReduction.Main
~~~

线性层的 `#print axioms` 仅应含标准公理。纸面 H1、H3 或分裂来源未接时，正式声明保留其有限维前提。
