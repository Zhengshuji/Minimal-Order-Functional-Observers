import Architect
import Q1.Complexity.InputEncoding.Statements

namespace Q1.Complexity.InputEncoding

open Polynomial

@[blueprint "bits.integer"
  (title := /-- 01.01.02 §3.4 整数 -/)
  (statement := /-- 对整数，最大分量位长 $\mathrm{Bits}$ 不超过总位长 $\mathrm{bits}$。 -/)
  (proof := /-- 两种位长按定义相等。 -/)
  (hasProof := true) (latexEnv := "theorem")]
theorem BitsInt_le_bitsInt (z : ℤ) : BitsInt z ≤ bitsInt z := le_rfl

-- 01.01.02.4 · 用原定理检查独立陈述的完整类型。
example : BitsInt_le_bitsInt_statement := @BitsInt_le_bitsInt

@[blueprint "bits.rational"
  (title := /-- 01.01.02 §3.4 有理数 -/)
  (statement := /-- 对既约有理数，最大分量位长 $\mathrm{Bits}$ 不超过总位长 $\mathrm{bits}$。 -/)
  (proof := /-- 分子和分母位长非负，最大值不超过和。 -/)
  (hasProof := true) (latexEnv := "theorem")]
theorem BitsRat_le_bitsRat (q : ℚ) : BitsRat q ≤ bitsRat q := by
  unfold BitsRat bitsRat
  exact max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)

-- 01.01.02.4 · 用原定理检查独立陈述的完整类型。
example : BitsRat_le_bitsRat_statement := @BitsRat_le_bitsRat

@[blueprint "bits.matrix"
  (title := /-- 01.01.02 §3.4 有理矩阵 -/)
  (statement := /-- 对有限有理矩阵，最大分量位长 $\mathrm{Bits}$ 不超过总位长 $\mathrm{bits}$。 -/)
  (proof := /-- 逐项使用有理数界，再将单项放入全矩阵求和。 -/)
  (hasProof := true) (latexEnv := "theorem")]
theorem BitsMatrix_le_bitsMatrix {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ) :
    BitsMatrix M ≤ bitsMatrix M := by
  classical
  unfold BitsMatrix bitsMatrix
  refine Finset.sup_le ?_
  intro i _
  refine Finset.sup_le ?_
  intro j _
  calc
    BitsRat (M i j) ≤ bitsRat (M i j) := BitsRat_le_bitsRat _
    _ ≤ ∑ j : Fin n, bitsRat (M i j) :=
      Finset.single_le_sum (f := fun j : Fin n => bitsRat (M i j))
        (fun j _ => Nat.zero_le _) (Finset.mem_univ j)
    _ ≤ ∑ i : Fin m, ∑ j : Fin n, bitsRat (M i j) :=
      Finset.single_le_sum (f := fun i : Fin m => ∑ j : Fin n, bitsRat (M i j))
        (fun i _ => Nat.zero_le _) (Finset.mem_univ i)

-- 01.01.02.4 · 用原定理检查独立陈述的完整类型。
example : BitsMatrix_le_bitsMatrix_statement := @BitsMatrix_le_bitsMatrix

@[blueprint "bits.intMatrix"
  (title := /-- 01.01.02 §3.4 整数矩阵 -/)
  (statement := /-- 对有限整数矩阵，最大分量位长 $\mathrm{Bits}$ 不超过总位长 $\mathrm{bits}$。 -/)
  (proof := /-- 每个元素的位长都是非负总和中的一项。 -/)
  (hasProof := true) (latexEnv := "theorem")]
theorem BitsMatrixInt_le_bitsMatrixInt {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) :
    BitsMatrixInt M ≤ bitsMatrixInt M := by
  classical
  unfold BitsMatrixInt bitsMatrixInt BitsInt bitsInt
  refine Finset.sup_le ?_
  intro i _
  refine Finset.sup_le ?_
  intro j _
  calc
    bitsInt (M i j) ≤ ∑ j : Fin n, bitsInt (M i j) :=
      Finset.single_le_sum (f := fun j : Fin n => bitsInt (M i j))
        (fun j _ => Nat.zero_le _) (Finset.mem_univ j)
    _ ≤ ∑ i : Fin m, ∑ j : Fin n, bitsInt (M i j) :=
      Finset.single_le_sum (f := fun i : Fin m => ∑ j : Fin n, bitsInt (M i j))
        (fun i _ => Nat.zero_le _) (Finset.mem_univ i)

-- 01.01.02.4 · 用原定理检查独立陈述的完整类型。
example : BitsMatrixInt_le_bitsMatrixInt_statement := @BitsMatrixInt_le_bitsMatrixInt

@[blueprint "bits.family"
  (title := /-- 01.01.02 §3.4 有限族 -/)
  (statement := /-- 对有限同型有理矩阵族，最大分量位长 $\mathrm{Bits}$ 不超过总位长 $\mathrm{bits}$。 -/)
  (proof := /-- 对每个矩阵应用矩阵界，再对族取和。 -/)
  (hasProof := true) (latexEnv := "theorem")]
theorem BitsFamily_le_bitsFamily {ι : Type*} [Fintype ι] {m n : ℕ}
    (X : ι → Matrix (Fin m) (Fin n) ℚ) : BitsFamily X ≤ bitsFamily X := by
  classical
  unfold BitsFamily bitsFamily
  refine Finset.sup_le ?_
  intro i _
  calc
    BitsMatrix (X i) ≤ bitsMatrix (X i) := BitsMatrix_le_bitsMatrix _
    _ ≤ ∑ j, bitsMatrix (X j) :=
      Finset.single_le_sum (f := fun j => bitsMatrix (X j))
        (fun j _ => Nat.zero_le _) (Finset.mem_univ i)

-- 01.01.02.4 · 用原定理检查独立陈述的完整类型。
example : BitsFamily_le_bitsFamily_statement := @BitsFamily_le_bitsFamily

@[blueprint "bits.denominator"
  (title := /-- 01.01.02 §3.4 公共分母 -/)
  (statement := /-- 对整数矩阵与任意整数分母组成的编码对，最大分量位长 $\mathrm{Bits}$ 不超过总位长 $\mathrm{bits}$。 -/)
  (proof := /-- 矩阵的最大位长与分母位长都不超过二者的总位长，无需除法。 -/)
  (hasProof := true) (latexEnv := "theorem")]
theorem BitsCommonDen_le_bitsCommonDen {m n : ℕ}
    (X : Matrix (Fin m) (Fin n) ℤ) (d : ℤ) :
    BitsCommonDen X d ≤ bitsCommonDen X d := by
  unfold BitsCommonDen bitsCommonDen
  have h1 : BitsInt d ≤ bitsInt d := BitsInt_le_bitsInt d
  have h2 : BitsMatrixInt X ≤ bitsMatrixInt X := BitsMatrixInt_le_bitsMatrixInt X
  exact max_le (h1.trans (Nat.le_add_right _ _)) (h2.trans (Nat.le_add_left _ _))

-- 01.01.02.4 · 用原定理检查独立陈述的完整类型。
example : BitsCommonDen_le_bitsCommonDen_statement := @BitsCommonDen_le_bitsCommonDen

@[blueprint "bits.polynomial"
  (title := /-- 01.01.02 §3.4 有理多项式 -/)
  (statement := /-- 对有理多项式的非零系数族，最大分量位长 $\mathrm{Bits}$ 不超过总位长 $\mathrm{bits}$。 -/)
  (proof := /-- 在有限支撑上逐项使用有理数界，再比较上确界与求和。 -/)
  (hasProof := true) (latexEnv := "theorem")]
theorem BitsPoly_le_bitsPoly (f : ℚ[X]) : BitsPoly f ≤ bitsPoly f := by
  classical
  unfold BitsPoly bitsPoly
  refine Finset.sup_le ?_
  intro α hα
  exact (BitsRat_le_bitsRat (f.coeff α)).trans
    (Finset.single_le_sum (f := fun β => bitsRat (f.coeff β))
      (fun β _ => Nat.zero_le _) hα)

-- 01.01.02.4 · 用原定理检查独立陈述的完整类型。
example : BitsPoly_le_bitsPoly_statement := @BitsPoly_le_bitsPoly

@[blueprint "bits.intPolynomial"
  (title := /-- 01.01.02 §3.4 整系数多项式 -/)
  (statement := /-- 对整系数多项式的非零系数族，最大分量位长 $\mathrm{Bits}$ 不超过总位长 $\mathrm{bits}$。 -/)
  (proof := /-- 每个支撑项都由非负总和控制，空支撑时最大值为零。 -/)
  (hasProof := true) (latexEnv := "theorem")]
theorem BitsPolyInt_le_bitsPolyInt (f : ℤ[X]) : BitsPolyInt f ≤ bitsPolyInt f := by
  classical
  unfold BitsPolyInt bitsPolyInt
  refine Finset.sup_le ?_
  intro α hα
  exact (BitsInt_le_bitsInt (f.coeff α)).trans
    (Finset.single_le_sum (f := fun β => bitsInt (f.coeff β))
      (fun β _ => Nat.zero_le _) hα)

-- 01.01.02.4 · 用原定理检查独立陈述的完整类型。
example : BitsPolyInt_le_bitsPolyInt_statement := @BitsPolyInt_le_bitsPolyInt

/-- `Bits` 不超过 `bits` 的总陈述。 -/
@[blueprint "bits.summary"
  (title := /-- 01.01.02 §3.4 四类汇总 -/)
  (statement := /-- 有理矩阵、整数矩阵、公共分母编码对及有理多项式同时满足最大分量位长不超过总位长。 -/)
  (proof := /-- 分别取四个对象的位长界并作合取。 -/)
  (hasProof := true) (latexEnv := "theorem")]
theorem maxBits_le_sumBits {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ)
    (Z : Matrix (Fin m) (Fin n) ℤ) (d : ℤ) (f : ℚ[X]) :
    BitsMatrix M ≤ bitsMatrix M ∧
      BitsMatrixInt Z ≤ bitsMatrixInt Z ∧
      BitsCommonDen Z d ≤ bitsCommonDen Z d ∧
      BitsPoly f ≤ bitsPoly f :=
  ⟨BitsMatrix_le_bitsMatrix M, BitsMatrixInt_le_bitsMatrixInt Z,
    BitsCommonDen_le_bitsCommonDen Z d, BitsPoly_le_bitsPoly f⟩

-- 01.01.02.4 · 用原定理检查独立陈述的完整类型。
example : maxBits_le_sumBits_statement := @maxBits_le_sumBits

end Q1.Complexity.InputEncoding
