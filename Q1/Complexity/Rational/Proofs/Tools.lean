import Architect
import Q1.Complexity.Rational.Definitions
import Q1.LinearAlgebra.RowCore.Basic
import Q1.Complexity.InputEncoding.Main

/-!
# 02.05.01 规范工具：正确性基础

先证明行基矩阵的行空间等于原矩阵行空间，并据此验证秩分解的第一个因子。
-/

namespace Q1.Complexity.Rational

open Matrix
open Q1.Complexity.InputEncoding
open Q1.LinearAlgebra.RowCore
open scoped BigOperators

variable {K : Type*} [Field K]

/-- 行空间基矩阵的行空间等于原矩阵行空间。 -/
theorem rowSpace_rowBasis {q : Type*} [Fintype q] [DecidableEq q] {k : ℕ}
    (H : Matrix q (Fin k) K) : rowSpace (rowBasis H) = rowSpace H := by
  classical
  let s : Set (Fin k → K) := Set.range (fun i : q => H i)
  let f := Classical.choose
    (Submodule.exists_fun_fin_finrank_span_eq (K := K) s)
  have hspec := Classical.choose_spec
    (Submodule.exists_fun_fin_finrank_span_eq (K := K) s)
  have hspan : rowSpace (rowBasis H) = Submodule.span K (Set.range f) := rfl
  rw [hspan, hspec.2.1]
  rfl

/-- 行基矩阵的行向量线性无关。 -/
@[blueprint "rational.rowBasisIndependent"
  (title := /-- 02.05.01 §3.1 行基线性无关 -/)
  (statement := /-- 行基矩阵的各行线性无关。 -/)
  (proof := /-- 行基由原矩阵行向量中选取的线性无关族构成。 -/)
  (hasProof := true) (latexEnv := "claim")]
theorem rowBasis_linearIndependent {q : Type*} [Fintype q] [DecidableEq q] {k : ℕ}
    (H : Matrix q (Fin k) K) :
    LinearIndependent K (fun i => rowBasis H i) := by
  classical
  let s : Set (Fin k → K) := Set.range (fun i : q => H i)
  let f := Classical.choose
    (Submodule.exists_fun_fin_finrank_span_eq (K := K) s)
  have hspec := Classical.choose_spec
    (Submodule.exists_fun_fin_finrank_span_eq (K := K) s)
  change LinearIndependent K f
  exact hspec.2.2

/-- 行基矩阵的元素来自原矩阵的行，故其最大分量位长不超过原矩阵。 -/
@[blueprint "rational.rowBasisBits"
  (title := /-- 02.05.01 §3.5 RowBasis 最大分量位长 -/)
  (statement := /-- 对有理矩阵 $M\in\mathbb Q^{m\times n}$，从原矩阵行向量中选出的行空间基矩阵 $R_M$ 满足 $\operatorname{Bits}(R_M)\le\operatorname{Bits}(M)$。 -/)
  (proof := /-- 行基工具的每个元素都取自原矩阵的某一行；逐项比较最大分量位长即可。 -/)
  (hasProof := true) (latexEnv := "claim")]
theorem BitsMatrix_rowBasis_le {m k : ℕ}
    (H : Matrix (Fin m) (Fin k) ℚ) :
    BitsMatrix (rowBasis H) ≤ BitsMatrix H := by
  classical
  let s : Set (Fin k → ℚ) := Set.range (fun i : Fin m => H i)
  let f := Classical.choose
    (Submodule.exists_fun_fin_finrank_span_eq (K := ℚ) s)
  have hspec := Classical.choose_spec
    (Submodule.exists_fun_fin_finrank_span_eq (K := ℚ) s)
  change Finset.univ.sup (fun i : Fin (Module.finrank ℚ ↥(rowSpace H)) =>
      Finset.univ.sup (fun j : Fin k => BitsRat (f i j))) ≤ BitsMatrix H
  refine Finset.sup_le ?_
  intro i _
  refine Finset.sup_le ?_
  intro j _
  obtain ⟨idx, hidx⟩ := hspec.1 i
  have hidx' : f i = H idx := by simpa [f] using hidx.symm
  have hentry : f i j = H idx j := by rw [hidx']
  rw [hentry]
  exact Q1.Complexity.InputEncoding.BitsRat_entry_le_BitsMatrix H idx j

/-- 行基是从原矩阵的行中选出的，故逐项位长之和不增。 -/
@[blueprint "rational.rowBasisTotalBits"
  (title := /-- 02.05.01 §3.5 RowBasis 总位长 -/)
  (statement := /-- 对有理矩阵 $M\in\mathbb Q^{m\times n}$，从原矩阵行向量中选出的行空间基矩阵 $R_M$ 满足 $\operatorname{bits}(R_M)\le\operatorname{bits}(M)$。 -/)
  (proof := /-- 选出的是原矩阵中互不相同的若干行；按这些行求和不超过对所有行求和。 -/)
  (hasProof := true) (latexEnv := "claim")]
theorem bitsMatrix_rowBasis_le {m k : ℕ}
    (H : Matrix (Fin m) (Fin k) ℚ) :
    bitsMatrix (rowBasis H) ≤ bitsMatrix H := by
  classical
  let s : Set (Fin k → ℚ) := Set.range (fun i : Fin m => H i)
  let f := Classical.choose
    (Submodule.exists_fun_fin_finrank_span_eq (K := ℚ) s)
  have hspec := Classical.choose_spec
    (Submodule.exists_fun_fin_finrank_span_eq (K := ℚ) s)
  let r := Module.finrank ℚ ↥(rowSpace H)
  let idx : Fin r → Fin m := fun i => Classical.choose (hspec.1 i)
  have hidx : ∀ i, H (idx i) = f i := fun i => Classical.choose_spec (hspec.1 i)
  have hidx_inj : Function.Injective idx := by
    intro i j hij
    have hf : f i = f j := by rw [← hidx i, ← hidx j, hij]
    exact hspec.2.2.injective hf
  have hrow : ∀ i : Fin r, rowBasis H i = f i := fun i => rfl
  have hbits : bitsMatrix (rowBasis H) =
      ∑ i : Fin r, ∑ j : Fin k, bitsRat (H (idx i) j) := by
    unfold bitsMatrix
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [hrow i, ← hidx i]
  rw [hbits]
  let rowBits : Fin m → ℕ := fun a => ∑ j : Fin k, bitsRat (H a j)
  calc ∑ i : Fin r, ∑ j : Fin k, bitsRat (H (idx i) j)
      = ∑ i : Fin r, rowBits (idx i) := rfl
    _ = ∑ a ∈ Finset.univ.image idx, rowBits a := by
      rw [Finset.sum_image]
      intro i _ j _ hij
      exact hidx_inj hij
    _ ≤ ∑ a : Fin m, rowBits a :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => Nat.zero_le _)
    _ = bitsMatrix H := rfl

/-- 和空间基的最大分量位长不超过两个输入的最大分量位长。 -/
@[blueprint "rational.sumBasisBits"
  (title := /-- 02.05.01 §3.5 SumBasis 最大分量位长 -/)
  (statement := /-- 对有理矩阵 $A,B$，行空间和基 $\operatorname{sumBasis}A B$ 满足 $\operatorname{Bits}(\operatorname{sumBasis}A B)\le\max(\operatorname{Bits}A,\operatorname{Bits}B)$。 -/)
  (proof := /-- 和空间基从纵向拼接的行中选出；每个元素属于 $A$ 或 $B$ 的一行，逐项取最大值界。 -/)
  (hasProof := true) (latexEnv := "claim")]
theorem BitsMatrix_sumBasis_le {mA mB n : ℕ}
    (A : Matrix (Fin mA) (Fin n) ℚ) (B : Matrix (Fin mB) (Fin n) ℚ) :
    BitsMatrix (sumBasis A B) ≤ max (BitsMatrix A) (BitsMatrix B) := by
  classical
  let F : Matrix (Fin mA ⊕ Fin mB) (Fin n) ℚ := Matrix.fromRows A B
  let s : Set (Fin n → ℚ) := Set.range (fun i => F i)
  let f := Classical.choose
    (Submodule.exists_fun_fin_finrank_span_eq (K := ℚ) s)
  have hspec := Classical.choose_spec
    (Submodule.exists_fun_fin_finrank_span_eq (K := ℚ) s)
  change Finset.univ.sup (fun i : Fin (Module.finrank ℚ ↥(rowSpace F)) =>
      Finset.univ.sup (fun j : Fin n => BitsRat (f i j))) ≤
    max (BitsMatrix A) (BitsMatrix B)
  refine Finset.sup_le ?_
  intro i _
  refine Finset.sup_le ?_
  intro j _
  obtain ⟨idx, hidx⟩ := hspec.1 i
  have hidx' : f i = F idx := by simpa [f] using hidx.symm
  cases idx with
  | inl a =>
      have hval : F (Sum.inl a) = A a := by
        ext j
        simpa [F] using Matrix.fromRows_apply_inl A B a j
      rw [hidx', hval]
      exact (Q1.Complexity.InputEncoding.BitsRat_entry_le_BitsMatrix A a j).trans
        (le_max_left _ _)
  | inr b =>
      have hval : F (Sum.inr b) = B b := by
        ext j
        simpa [F] using Matrix.fromRows_apply_inr A B b j
      rw [hidx', hval]
      exact (Q1.Complexity.InputEncoding.BitsRat_entry_le_BitsMatrix B b j).trans
        (le_max_right _ _)

/-- 和空间基的总位长不超过两个输入的总位长之和。 -/
@[blueprint "rational.sumBasisTotalBits"
  (title := /-- 02.05.01 §3.5 SumBasis 总位长 -/)
  (statement := /-- 对有理矩阵 $A,B$，行空间和基 $\operatorname{sumBasis}A B$ 满足 $\operatorname{bits}(\operatorname{sumBasis}A B)\le\operatorname{bits}A+\operatorname{bits}B$。 -/)
  (proof := /-- 选出的互异原行构成拼接矩阵行指标的一个子集；子集位长和不超过全部行之和。 -/)
  (hasProof := true) (latexEnv := "claim")]
theorem bitsMatrix_sumBasis_le {mA mB n : ℕ}
    (A : Matrix (Fin mA) (Fin n) ℚ) (B : Matrix (Fin mB) (Fin n) ℚ) :
    bitsMatrix (sumBasis A B) ≤ bitsMatrix A + bitsMatrix B := by
  classical
  let F : Matrix (Fin mA ⊕ Fin mB) (Fin n) ℚ := Matrix.fromRows A B
  let s : Set (Fin n → ℚ) := Set.range (fun i => F i)
  let f := Classical.choose
    (Submodule.exists_fun_fin_finrank_span_eq (K := ℚ) s)
  have hspec := Classical.choose_spec
    (Submodule.exists_fun_fin_finrank_span_eq (K := ℚ) s)
  let r := Module.finrank ℚ ↥(rowSpace F)
  let idx : Fin r → Fin mA ⊕ Fin mB := fun i => Classical.choose (hspec.1 i)
  have hidx : ∀ i, F (idx i) = f i := fun i => Classical.choose_spec (hspec.1 i)
  have hidx_inj : Function.Injective idx := by
    intro i j hij
    have hf : f i = f j := by rw [← hidx i, ← hidx j, hij]
    exact hspec.2.2.injective hf
  have hrow : ∀ i : Fin r, sumBasis A B i = f i := fun i => rfl
  have hbits : bitsMatrix (sumBasis A B) =
      ∑ i : Fin r, ∑ j : Fin n, bitsRat (F (idx i) j) := by
    unfold bitsMatrix
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [hrow i, ← hidx i]
  rw [hbits]
  let rowBits : (Fin mA ⊕ Fin mB) → ℕ :=
    fun a => ∑ j : Fin n, bitsRat (F a j)
  calc ∑ i : Fin r, ∑ j : Fin n, bitsRat (F (idx i) j)
      = ∑ i : Fin r, rowBits (idx i) := rfl
    _ = ∑ a ∈ Finset.univ.image idx, rowBits a := by
      rw [Finset.sum_image]
      intro i _ j _ hij
      exact hidx_inj hij
    _ ≤ ∑ a : Fin mA ⊕ Fin mB, rowBits a :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => Nat.zero_le _)
    _ = bitsMatrix A + bitsMatrix B := by
      rw [Fintype.sum_sum_type]
      simp [rowBits, bitsMatrix, F, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]

/-- 行空间基矩阵总能给出一个左侧系数矩阵，使原矩阵等于两者的乘积。 -/
theorem exists_factor_rowBasis {q : Type*} [Fintype q] [DecidableEq q] {k : ℕ}
    (H : Matrix q (Fin k) K) :
    ∃ X : Matrix q (Fin (Module.finrank K ↥(rowSpace H))) K,
      H = X * rowBasis H := by
  classical
  let B := rowBasis H
  have hB : rowSpace B = rowSpace H := rowSpace_rowBasis H
  have hex : ∀ i : q, ∃ u : Fin (Module.finrank K ↥(rowSpace H)) → K,
      Matrix.vecMul u B = H i := by
    intro i
    have hi : H i ∈ rowSpace B := by
      rw [hB]
      exact Submodule.subset_span ⟨i, rfl⟩
    obtain ⟨u, hu⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hi
    refine ⟨u, ?_⟩
    rw [Matrix.vecMul_eq_sum]
    exact hu
  choose u hu using hex
  refine ⟨fun i j => u i j, ?_⟩
  ext i j
  change H i j = ∑ x, u i x * B x j
  have hsum : (∑ x, u i x • B x) = H i := by
    rw [← Matrix.vecMul_eq_sum]
    exact hu i
  have hcomp := congrFun hsum j
  simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hcomp.symm

/-- `rankFactor` 的第一个因子乘以第二个因子恢复原矩阵。 -/
theorem rankFactor_mul_snd {q : Type*} [Fintype q] [DecidableEq q] {k : ℕ}
    (H : Matrix q (Fin k) K) :
    H = (rankFactor H).1 * (rankFactor H).2 := by
  classical
  have h := exists_factor_rowBasis H
  unfold rankFactor
  dsimp only
  rw [dif_pos h]
  exact Classical.choose_spec h

/-- 和空间基的行空间等于两个行空间的上确界。 -/
theorem rowSpace_sumBasis {mA mB n : ℕ}
    (A : Matrix (Fin mA) (Fin n) K) (B : Matrix (Fin mB) (Fin n) K) :
    rowSpace (sumBasis A B) = rowSpace A ⊔ rowSpace B := by
  rw [sumBasis, rowSpace_rowBasis, Q1.LinearAlgebra.RowCore.rowSpace_fromRows]

/-- 线性方程工具返回的解满足方程。 -/
theorem solveLinear_spec {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    {x : Fin n → K} (hx : solveLinear A b = some x) : A.mulVec x = b := by
  classical
  by_cases h : ∃ y : Fin n → K, A.mulVec y = b
  · simp only [solveLinear, dif_pos h] at hx
    exact (Option.some.inj hx) ▸ Classical.choose_spec h
  · simp only [solveLinear, dif_neg h] at hx
    cases hx

/-- 线性方程工具报告无解当且仅当方程确实无解。 -/
theorem solveLinear_none_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) :
    solveLinear A b = none ↔ ¬ ∃ x : Fin n → K, A.mulVec x = b := by
  classical
  by_cases h : ∃ x : Fin n → K, A.mulVec x = b
  · simp [solveLinear, h]
  · simp [solveLinear, h]

/-- 线性方程工具返回 `some` 当且仅当方程存在解。 -/
theorem solveLinear_isSome_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) :
    (solveLinear A b).isSome ↔ ∃ x : Fin n → K, A.mulVec x = b := by
  classical
  by_cases h : ∃ x : Fin n → K, A.mulVec x = b
  · simp [solveLinear, h]
  · simp [solveLinear, h]

/-- 子空间的一组有限基，把基向量作为环境空间中的行向量，张成该子空间。 -/
theorem span_range_finBasis_subtype {n : ℕ} (S : Submodule K (Fin n → K)) :
    Submodule.span K
      (Set.range (fun i : Fin (Module.finrank K ↥S) =>
        (Module.finBasis K ↥S i).1)) = S := by
  classical
  let b := Module.finBasis K ↥S
  have hspan : S = Submodule.span K (Set.range (S.subtype ∘ b)) := by
    rw [Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_subtype_top]
  change Submodule.span K (Set.range (S.subtype ∘ b)) = S
  exact hspan.symm

/-- 核基矩阵的列空间等于核。 -/
theorem ker_eq_span_kernelBasis {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) :
    LinearMap.ker M.mulVecLin =
      Submodule.span K
        (Set.range (fun j : Fin (Module.finrank K ↥(LinearMap.ker M.mulVecLin)) =>
          (fun i : Fin n => kernelBasis M i j))) := by
  classical
  let S := LinearMap.ker M.mulVecLin
  let b := Module.finBasis K ↥S
  have hspan : S = Submodule.span K (Set.range (S.subtype ∘ b)) := by
    rw [Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_subtype_top]
  change S = Submodule.span K (Set.range (S.subtype ∘ b))
  exact hspan

/-- 核基矩阵的列向量线性无关。 -/
@[blueprint "rational.kernelBasisIndependent"
  (title := /-- 02.05.01 §3.1 核基线性无关 -/)
  (statement := /-- 核基矩阵的各列线性无关。 -/)
  (proof := /-- 核基列来自核空间的一组有限基；由基数与张成维数的判据得到线性无关。 -/)
  (hasProof := true) (latexEnv := "claim")]
theorem kernelBasis_linearIndependent {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) :
    LinearIndependent K
      (fun j : Fin (Module.finrank K ↥(LinearMap.ker M.mulVecLin)) =>
        (fun i : Fin n => kernelBasis M i j)) := by
  classical
  rw [linearIndependent_iff_card_eq_finrank_span]
  rw [Set.finrank]
  rw [← ker_eq_span_kernelBasis M]
  simp

/-- 核基矩阵的每一列都被原矩阵零化。 -/
theorem kernelBasis_mulVec_zero {m n : ℕ} (M : Matrix (Fin m) (Fin n) K)
    (j : Fin (Module.finrank K ↥(LinearMap.ker M.mulVecLin))) :
    M.mulVec (fun i : Fin n => kernelBasis M i j) = 0 := by
  have hcol : (fun i : Fin n => kernelBasis M i j) =
      (Module.finBasis K ↥(LinearMap.ker M.mulVecLin) j).1 := rfl
  rw [hcol]
  exact (LinearMap.mem_ker).mp (Module.finBasis K ↥(LinearMap.ker M.mulVecLin) j).2

/-- 交空间基的行空间等于两个行空间的交。 -/
theorem rowSpace_intersectionBasis {mA mB n : ℕ}
    (A : Matrix (Fin mA) (Fin n) K) (B : Matrix (Fin mB) (Fin n) K) :
    rowSpace (intersectionBasis A B) = rowSpace A ⊓ rowSpace B := by
  change Submodule.span K (Set.range (fun i : Fin
      (Module.finrank K ↥(rowSpace A ⊓ rowSpace B)) =>
      (Module.finBasis K ↥(rowSpace A ⊓ rowSpace B) i).1)) =
    rowSpace A ⊓ rowSpace B
  rw [span_range_finBasis_subtype]

/-- 基扩张工具在存在性前提下的选择性质。 -/
theorem basisExtension_spec_of_exists {r n : ℕ} (R : Matrix (Fin r) (Fin n) K)
    (hrn : r ≤ n)
    (h : ∃ B : Matrix (Fin n) (Fin n) K,
      B.det ≠ 0 ∧ ∀ i : Fin r, B (Fin.castLE hrn i) = R i) :
    (basisExtension R hrn).det ≠ 0 ∧
      ∀ i : Fin r, (basisExtension R hrn) (Fin.castLE hrn i) = R i := by
  classical
  unfold basisExtension
  rw [dif_pos h]
  exact Classical.choose_spec h

/-- 广义逆工具在存在性前提下的选择性质。 -/
theorem innerInverse_spec_of_exists {q k : ℕ} (M : Matrix (Fin q) (Fin k) K)
    (h : ∃ G : Matrix (Fin k) (Fin q) K, M * G * M = M) :
    M * innerInverse M * M = M := by
  classical
  unfold innerInverse
  rw [dif_pos h]
  exact Classical.choose_spec h

/-- 商空间基工具在存在性前提下的选择性质。 -/
theorem quotientBasis_spec_of_exists {n : ℕ} (W0 W : Submodule K (Fin n → K))
    (h : ∃ D : Matrix (Fin (Module.finrank K ↥W - Module.finrank K ↥W0))
      (Fin n) K,
      (∀ i, D i ∈ W) ∧
      Submodule.span K (Set.range D) ⊔ W0 = W ∧
      Submodule.span K (Set.range D) ⊓ W0 = ⊥) :
    (∀ i, quotientBasis W0 W i ∈ W) ∧
    Submodule.span K (Set.range (quotientBasis W0 W)) ⊔ W0 = W ∧
    Submodule.span K (Set.range (quotientBasis W0 W)) ⊓ W0 = ⊥ := by
  classical
  unfold quotientBasis
  rw [dif_pos h]
  exact Classical.choose_spec h

/-- 行空间基矩阵有右逆（逐列给出单位矩阵）。 -/
theorem exists_rightInverse_rowBasis {q : Type*} [Fintype q] [DecidableEq q] {k : ℕ}
    (H : Matrix q (Fin k) K) :
    ∃ R : Matrix (Fin k) (Fin (Module.finrank K ↥(rowSpace H))) K,
      rowBasis H * R = 1 := by
  classical
  have hsurj : (rowBasis H).mulVec.Surjective := by
    rw [Matrix.mulVec_surjective_iff_rank_eq_card]
    rw [Q1.LinearAlgebra.RowCore.rank_eq_finrank_rowSpace, rowSpace_rowBasis]
    simp
  exact (Matrix.mulVec_surjective_iff_exists_right_inverse).mp hsurj

/-- `rankFactor` 的第二个因子就是行空间基矩阵。 -/
theorem rankFactor_snd_eq_rowBasis {q : Type*} [Fintype q] [DecidableEq q] {k : ℕ}
    (H : Matrix q (Fin k) K) : (rankFactor H).2 = rowBasis H := by
  unfold rankFactor
  dsimp only
  split <;> rfl

/-- 任意有限维矩阵都有满足 `M G M = M` 的广义逆矩阵。 -/
theorem exists_innerInverse {q k : ℕ} (M : Matrix (Fin q) (Fin k) K) :
    ∃ G : Matrix (Fin k) (Fin q) K, M * G * M = M := by
  classical
  let B := (rankFactor M).2
  let X := (rankFactor M).1
  have hXB : M = X * B := rankFactor_mul_snd M
  have hB : B = rowBasis M := rankFactor_snd_eq_rowBasis M
  obtain ⟨R, hR⟩ := exists_rightInverse_rowBasis M
  have hBR : B * R = 1 := by simpa [B, hB] using hR
  have hXeq : X = M * R := by
    calc X = X * (B * R) := by rw [hBR, Matrix.mul_one]
      _ = (X * B) * R := by rw [Matrix.mul_assoc]
      _ = M * R := by rw [← hXB]
  have hrankM : M.rank = Module.finrank K ↥(rowSpace M) :=
    Q1.LinearAlgebra.RowCore.rank_eq_finrank_rowSpace M
  have hle1 : M.rank ≤ X.rank := by
    rw [congrArg Matrix.rank hXB]
    exact Matrix.rank_mul_le_left X B
  have hle2 : X.rank ≤ M.rank := by
    rw [congrArg Matrix.rank hXeq]
    exact Matrix.rank_mul_le_left M R
  have hrankX : X.rank = Module.finrank K ↥(rowSpace M) := by
    rw [le_antisymm hle2 hle1, hrankM]
  have hsurjX : X.vecMul.Surjective := by
    rw [Matrix.vecMul_surjective_iff_rank_eq_card]
    simpa using hrankX
  obtain ⟨L, hLX⟩ := (Matrix.vecMul_surjective_iff_exists_left_inverse).mp hsurjX
  refine ⟨R * L, ?_⟩
  have hcalc : X * B * (R * L) * (X * B) = X * B := by
    calc X * B * (R * L) * (X * B)
        = X * (B * R) * (L * X) * B := by
          simp only [Matrix.mul_assoc]
        _ = X * B := by rw [hBR, hLX]; simp
  simpa [hXB] using hcalc

/-- 前一存在性定理的无条件形式：`innerInverse` 总是返回真正的广义逆。 -/
theorem innerInverse_spec {q k : ℕ} (M : Matrix (Fin q) (Fin k) K) :
    M * innerInverse M * M = M :=
  innerInverse_spec_of_exists M (exists_innerInverse M)

/-- `rankFactor` 的第二个因子具有行空间维数对应的行秩。 -/
theorem rankFactor_snd_rank {q : Type*} [Fintype q] [DecidableEq q] {k : ℕ}
    (H : Matrix q (Fin k) K) :
    (rankFactor H).2.rank = Module.finrank K ↥(rowSpace H) := by
  rw [rankFactor_snd_eq_rowBasis, Q1.LinearAlgebra.RowCore.rank_eq_finrank_rowSpace,
    rowSpace_rowBasis]

/-- `rankFactor` 的第一个因子具有列满秩，其秩等于原矩阵的行空间维数。 -/
theorem rankFactor_fst_rank {q : Type*} [Fintype q] [DecidableEq q] {k : ℕ}
    (H : Matrix q (Fin k) K) :
    (rankFactor H).1.rank = Module.finrank K ↥(rowSpace H) := by
  classical
  let B := (rankFactor H).2
  let X := (rankFactor H).1
  have hXB : H = X * B := rankFactor_mul_snd H
  have hB : B = rowBasis H := rankFactor_snd_eq_rowBasis H
  obtain ⟨R, hR⟩ := exists_rightInverse_rowBasis H
  have hBR : B * R = 1 := by simpa [B, hB] using hR
  have hXeq : X = H * R := by
    calc X = X * (B * R) := by rw [hBR, Matrix.mul_one]
      _ = (X * B) * R := by rw [Matrix.mul_assoc]
      _ = H * R := by rw [← hXB]
  have hle1 : H.rank ≤ X.rank := by
    rw [congrArg Matrix.rank hXB]
    exact Matrix.rank_mul_le_left X B
  have hle2 : X.rank ≤ H.rank := by
    rw [congrArg Matrix.rank hXeq]
    exact Matrix.rank_mul_le_left H R
  rw [le_antisymm hle2 hle1, Q1.LinearAlgebra.RowCore.rank_eq_finrank_rowSpace H]

/-- 行满秩矩阵可以扩张为可逆方阵，且前 `r` 行保持不变。 -/
theorem exists_basisExtension {r n : ℕ} (R : Matrix (Fin r) (Fin n) K)
    (hrn : r ≤ n)
    (hli : LinearIndependent K (fun i : Fin r => R i)) :
    ∃ B : Matrix (Fin n) (Fin n) K,
      B.det ≠ 0 ∧ ∀ i : Fin r, B (Fin.castLE hrn i) = R i := by
  classical
  let γ := Module.Basis.sumExtendIndex hli
  let b0 : Module.Basis (Fin r ⊕ γ) K (Fin n → K) := Module.Basis.sumExtend hli
  haveI : Finite γ := by
    letI : Fintype (Fin r ⊕ γ) := FiniteDimensional.fintypeBasisIndex b0
    exact Finite.of_injective (Sum.inr : γ → Fin r ⊕ γ) Sum.inr_injective
  letI : Fintype γ := Fintype.ofFinite γ
  have hcard : r + Fintype.card γ = n := by
    have h := (Module.finrank_eq_card_basis b0).symm
    have h2 : Fintype.card (Fin r ⊕ γ) = n := by simpa using h
    have h3 : Fintype.card (Fin r ⊕ γ) = r + Fintype.card γ := by
      rw [Fintype.card_sum, Fintype.card_fin]
    exact h3.symm.trans h2
  let e : Fin r ⊕ γ ≃ Fin n :=
    (Equiv.sumCongr (Equiv.refl (Fin r)) (Fintype.equivFin γ)).trans
      (finSumFinEquiv.trans (finCongr hcard))
  let b : Module.Basis (Fin n) K (Fin n → K) := b0.reindex e
  let B : Matrix (Fin n) (Fin n) K := fun i j => b i j
  have hliRows : LinearIndependent K B.row := by
    change LinearIndependent K b
    exact b.linearIndependent
  have hunit : IsUnit B := (Matrix.linearIndependent_row_iff_isUnit).mp hliRows
  have hdet : B.det ≠ 0 := by
    have h := (Matrix.isUnit_iff_isUnit_det B).mp hunit
    exact isUnit_iff_ne_zero.mp h
  refine ⟨B, hdet, ?_⟩
  intro i
  ext j
  have he : e (Sum.inl i) = Fin.castLE hrn i := by
    apply Fin.ext
    simp [e, finSumFinEquiv_apply_left]
  change b (Fin.castLE hrn i) j = R i j
  have hb : b (Fin.castLE hrn i) = b0 (Sum.inl i) := by
    dsimp [b]
    rw [Module.Basis.reindex_apply]
    rw [← he]
    simp
  rw [hb]
  dsimp only [b0]
  unfold Module.Basis.sumExtend
  dsimp only
  rw [Module.Basis.reindex_apply]
  unfold Equiv.symm
  dsimp only
  simp only [Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Equiv.trans_apply,
    Equiv.sumCongr_apply, Equiv.refl_apply, Equiv.Set.sumDiffSubset_apply_inl,
    Equiv.ofInjective_apply, Module.Basis.extend_apply_self]
  rfl

/-- 行满秩矩阵的基扩张工具满足可逆性与前 `r` 行保持。 -/
@[blueprint "rational.basisExtensionSpec"
  (title := /-- 02.05.01 §3.1 基扩张正确性 -/)
  (statement := /-- 若 $R\in\mathbb Q^{r\times n}$ 的行线性无关且 $r\le n$，则 $\operatorname{basisExtension}R$ 可逆且前 $r$ 行等于 $R$。 -/)
  (proof := /-- 用有限基扩张把线性无关行族扩充为全空间基，取基向量矩阵；其可逆性由行线性无关得到，原行保持不变。 -/)
  (hasProof := true) (latexEnv := "claim")]
theorem basisExtension_spec {r n : ℕ} (R : Matrix (Fin r) (Fin n) K)
    (hrn : r ≤ n)
    (hli : LinearIndependent K (fun i : Fin r => R i)) :
    (basisExtension R hrn).det ≠ 0 ∧
      ∀ i : Fin r, (basisExtension R hrn) (Fin.castLE hrn i) = R i :=
  basisExtension_spec_of_exists R hrn (exists_basisExtension R hrn hli)

/-- 若 `W₀ ≤ W`，则存在 `W` 内的互补行族，共 `dim W - dim W₀` 行。 -/
theorem exists_quotientBasis {n : ℕ} (W0 W : Submodule K (Fin n → K)) (hUW : W0 ≤ W) :
    ∃ D : Matrix (Fin (Module.finrank K ↥W - Module.finrank K ↥W0)) (Fin n) K,
      (∀ i, D i ∈ W) ∧
      Submodule.span K (Set.range D) ⊔ W0 = W ∧
      Submodule.span K (Set.range D) ⊓ W0 = ⊥ := by
  classical
  let W0' : Submodule K ↥W := W0.comap W.subtype
  have hfin : Module.finrank K ↥W0' = Module.finrank K ↥W0 := by
    let e : ↥W0' ≃ₗ[K] ↥W0 := {
      toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun y => ⟨⟨y.1, hUW y.2⟩, y.2⟩
      map_add' := by intro x y; ext; rfl
      map_smul' := by intro c x; ext; rfl
      left_inv := by intro x; ext; rfl
      right_inv := by intro y; ext; rfl }
    exact e.finrank_eq
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl W0'
  let Q' : Submodule K (Fin n → K) := Q.map W.subtype
  have hQ'fin : Module.finrank K ↥Q' = Module.finrank K ↥Q :=
    Submodule.finrank_map_subtype_eq W Q
  have hdim : Module.finrank K ↥Q' =
      Module.finrank K ↥W - Module.finrank K ↥W0 := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hQ
    omega
  let bQ := Module.finBasis K ↥Q'
  let D : Matrix (Fin (Module.finrank K ↥W - Module.finrank K ↥W0)) (Fin n) K :=
    fun i => (bQ ((finCongr hdim).symm i)).1
  have hQ'le : Q' ≤ W := by
    rintro z ⟨x, hx, rfl⟩
    exact x.2
  have hrow : ∀ i, D i ∈ W := by
    intro i
    exact hQ'le (bQ ((finCongr hdim).symm i)).2
  have hspanQ : Submodule.span K (Set.range D) = Q' := by
    rw [show Submodule.span K (Set.range D) =
      Submodule.span K (Set.range (fun i : Fin (Module.finrank K ↥Q') => (bQ i).1)) from ?_]
    · exact span_range_finBasis_subtype Q'
    · congr 1
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨(finCongr hdim).symm i, rfl⟩
      · rintro ⟨i, rfl⟩
        refine ⟨(finCongr hdim) i, ?_⟩
        change (bQ ((finCongr hdim).symm ((finCongr hdim) i))).1 = (bQ i).1
        rw [Equiv.symm_apply_apply]
  have hmapW0 : W0'.map W.subtype = W0 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, hUW hx⟩, hx, rfl⟩
  have hsup : Q' ⊔ W0 = W := by
    have hmap := congrArg (Submodule.map W.subtype) hQ.codisjoint.eq_top
    simp only [Submodule.map_sup, Submodule.map_top, hmapW0] at hmap
    simpa [Q', sup_comm, Submodule.range_subtype] using hmap
  have hinf : Q' ⊓ W0 = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    rw [Submodule.mem_inf] at hx
    obtain ⟨hxQ', hxW0⟩ := hx
    obtain ⟨y, hyQ, rfl⟩ := hxQ'
    have hyW0' : y ∈ W0' := hxW0
    have hybot : y ∈ W0' ⊓ Q := Submodule.mem_inf.mpr ⟨hyW0', hyQ⟩
    rw [hQ.disjoint.eq_bot] at hybot
    rw [Submodule.mem_bot] at hybot
    have hy0 : y = 0 := hybot
    simp [hy0]
  refine ⟨D, hrow, ?_, ?_⟩
  · rw [hspanQ, hsup]
  · rw [hspanQ, hinf]

/-- 商空间基工具在 `W₀ ≤ W` 时返回 `W` 内的互补行族。 -/
@[blueprint "rational.quotientBasisSpec"
  (title := /-- 02.05.01 §3.1 商空间基正确性 -/)
  (statement := /-- 若子空间满足 $W_0\subseteq W$，则商空间基工具返回的矩阵行属于 $W$，其张成与 $W_0$ 的和为 $W$、交为零。 -/)
  (proof := /-- 在 $W$ 内对 $W_0$ 的子模取补空间，用补空间的基作为商基代表；补空间分解给出和与交性质。 -/)
  (hasProof := true) (latexEnv := "claim")]
theorem quotientBasis_spec {n : ℕ} (W0 W : Submodule K (Fin n → K)) (hUW : W0 ≤ W) :
    (∀ i, quotientBasis W0 W i ∈ W) ∧
    Submodule.span K (Set.range (quotientBasis W0 W)) ⊔ W0 = W ∧
    Submodule.span K (Set.range (quotientBasis W0 W)) ⊓ W0 = ⊥ :=
  quotientBasis_spec_of_exists W0 W (exists_quotientBasis W0 W hUW)

end Q1.Complexity.Rational
