import Mathlib
import Q1.Section05_FibreGeometry.Subsection01_FibreStructure.R05_01_02_Criterion.Criterion
import Q1.Section05_FibreGeometry.Subsection01_FibreStructure.R05_01_02_Criterion.FibreInstance
import Q1.Section05_FibreGeometry.Subsection01_FibreStructure.R05_01_01_FreeRowFibre.Fibre

/-!
05.01.02 结论 45 的装配：函数域 gcd 判据 ⇒ 纤维中存在满足谱条件的点。

`Criterion.le_rank_map_of_isUnit_gcd_minor` 与 `CriterionNecessity.rank_lt_of_gcd_pos`
是"系数域为代数闭域"的两个方向；本文件补上论文 §III 结论 45 中真正连接纤维的部分：

* `map_det_submatrix`：环同态与子式行列式交换；
* `exists_clear_denominators`：`F[λ]`（`F = FractionRing K[X]`）中有限族的公共分母，
  由 `Polynomial.isLocalization` 与 `IsLocalization.exist_integer_multiples` 得到；
* `genericPencil`：纤维参数化的"一般点"铅笔 `λH - (b + ∑ r, X_r • c_r)`，其系数在
  纤维坐标环 `K[X_r]` 中；
* `genericMinorFamily`：一般点铅笔在函数域 `F = K(X_r)` 上的全部 `d × d` 子式；
* `genericPencil_spec`：把一般点铅笔在 `(t₀, λ)` 处求值得到具体的铅笔；
* `exists_point_of_gcd_unit`：**结论 45 的 (ii) ⇒ (i)**：若一般点铅笔的全部 `d × d`
  子式在函数域 `F[λ]` 中的 gcd 是单位，则存在参数点 `t₀`，使特化后的铅笔在所有 `λ`
  处秩至少 `d`。

与 `CriterionNecessity.rank_lt_of_gcd_pos`（(i) ⇒ (ii) 的逆否：正次数 gcd ⇒ 每点坏）
合起来即为结论 45 的两个方向。

No `sorry`, no axioms beyond Lean's three standard ones.
-/

set_option maxHeartbeats 1600000

-- `Finset.gcd` on `Polynomial F` 需要 `NormalizedGCDMonoid (Polynomial F)`；
-- 对抽象域 `F` 这一实例经 `DecidableEq F` 得到，用局部经典实例供给。
attribute [local instance] Classical.decEq
attribute [local instance] Polynomial.algebra

namespace Q1.Section05_FibreGeometry.Subsection01_FibreStructure.Criterion

open Polynomial MvPolynomial

variable {K : Type*} [Field K]

/-! ### 1. 环同态与子式行列式交换 -/

/-- 任意环同态把 `d × d` 子式的行列式送到特化后矩阵的同一子式的行列式。 -/
theorem map_det_submatrix {R S : Type*} [CommRing R] [CommRing S] {q k d : ℕ}
    (M : Matrix (Fin q) (Fin k) (Polynomial R)) (ψ : Polynomial R →+* S)
    (p : (Fin d → Fin q) × (Fin d → Fin k)) :
    ψ ((M.submatrix p.1 p.2).det) = ((M.map ψ).submatrix p.1 p.2).det := by
  rw [RingHom.map_det, Matrix.submatrix_map]
  rfl

/-! ### 2. 清分母 -/

/-- **清分母.** 设 `F = FractionRing (K[X_r])`。有限族 `a : ι → F[λ]` 可同时乘上同一个
非零 `D ∈ K[X_r]`，使每个 `D • a i` 都来自 `K[X_r][λ]`：
`a i * C (algebraMap D) = (c i).map (algebraMap)`。

这是 `F[λ]` 是 `K[X_r][λ]` 在非零元处的局部化（`Polynomial.isLocalization`）的直接推论。 -/
theorem exists_clear_denominators {σ ι : Type*} (s : Finset ι)
    (a : ι → Polynomial (FractionRing (MvPolynomial σ K))) :
    ∃ D : MvPolynomial σ K, D ≠ 0 ∧ ∃ c : ι → Polynomial (MvPolynomial σ K),
      ∀ i ∈ s, a i * Polynomial.C (algebraMap (MvPolynomial σ K)
          (FractionRing (MvPolynomial σ K)) D)
        = (c i).map (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))) := by
  classical
  set R := MvPolynomial σ K
  set F := FractionRing R
  letI : IsLocalization ((nonZeroDivisors R).map Polynomial.C) (Polynomial F) :=
    Polynomial.isLocalization (nonZeroDivisors R) F
  -- 一次清掉整个有限族的分母
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples
    (M := (nonZeroDivisors R).map Polynomial.C) (S := Polynomial F) s a
  -- `b` 是某个 `C D`（`D ≠ 0`）
  obtain ⟨D, hDmem, hDb⟩ := Submonoid.mem_map.mp b.2
  have hD0 : D ≠ 0 := by
    rwa [mem_nonZeroDivisors_iff_ne_zero] at hDmem
  -- 每个 `b • a i` 都来自 `K[X_r][λ]`
  have hcleared : ∀ i ∈ s, ∃ c : Polynomial R, Polynomial.map (algebraMap R F) c
      = (b.1 : Polynomial R) • a i := by
    intro i hi
    have h := hb i hi
    simp only [IsLocalization.IsInteger, RingHom.mem_rangeS] at h
    exact h
  have hex : ∀ i, ∃ c : Polynomial R, i ∈ s →
      Polynomial.map (algebraMap R F) c = (b.1 : Polynomial R) • a i := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨c, hc⟩ := hcleared i hi
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hi⟩
  let c : ι → Polynomial R := fun i => (hex i).choose
  have hc : ∀ i ∈ s, Polynomial.map (algebraMap R F) (c i) = (b.1 : Polynomial R) • a i := by
    intro i hi
    exact (hex i).choose_spec hi
  refine ⟨D, hD0, c, fun i hi => ?_⟩
  rw [hc i hi, ← hDb, Algebra.smul_def]
  change a i * Polynomial.C (algebraMap R F D)
    = Polynomial.map (algebraMap R F) (Polynomial.C D) * a i
  rw [Polynomial.map_C]
  ring

/-! ### 3. 一般点铅笔 -/

/-- 由仿射参数化 `t ↦ b + ∑ r, t r • c r` 给出的"一般点"铅笔：
`(genericPencil H b c) i j = λ * H i j - (b i j + ∑ r, X_r * c r i j)`，
系数在纤维坐标环 `K[X_r]` 中。 -/
noncomputable def genericPencil {σ : Type*} [Fintype σ] {q k : ℕ}
    (H b : Fin q → Fin k → K) (c : σ → Fin q → Fin k → K) :
    Matrix (Fin q) (Fin k) (Polynomial (MvPolynomial σ K)) :=
  fun i j => Polynomial.C (MvPolynomial.C (H i j)) * Polynomial.X
    - Polynomial.C (MvPolynomial.C (b i j)
        + ∑ r : σ, MvPolynomial.C (c r i j) * MvPolynomial.X r)

/-- 一般点铅笔在函数域 `F = K(X_r)` 上的全部 `d × d` 子式，下标为选定的行/列对。
这就是结论 45 中的族（其 gcd 就是 `g`）。 -/
noncomputable def genericMinorFamily {σ : Type*} [Fintype σ] {q k d : ℕ}
    (H b : Fin q → Fin k → K) (c : σ → Fin q → Fin k → K) :
    (Fin d → Fin q) × (Fin d → Fin k) → Polynomial (FractionRing (MvPolynomial σ K)) :=
  fun p => (((genericPencil H b c).map (Polynomial.mapRingHom
    (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))))).submatrix p.1 p.2).det

/-- 一般点铅笔在参数点 `t₀` 与 `λ` 处的值就是普通的铅笔
`λ H - (b + ∑ r, t₀ r • c r)`。 -/
theorem genericPencil_spec {σ : Type*} [Fintype σ] {q k : ℕ}
    (H b : Fin q → Fin k → K) (c : σ → Fin q → Fin k → K) (t0 : σ → K) (lam : K) :
    (genericPencil H b c).map (Polynomial.eval₂RingHom (MvPolynomial.eval t0) lam)
      = pencil H (fun i j => b i j + ∑ r, t0 r * c r i j) lam := by
  have haff : ∀ i j, MvPolynomial.eval t0 (MvPolynomial.C (b i j)
      + ∑ r : σ, MvPolynomial.C (c r i j) * MvPolynomial.X r)
      = b i j + ∑ r, t0 r * c r i j := by
    intro i j
    simp only [map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    rw [show (∑ x : σ, c x i j * t0 x) = ∑ r : σ, t0 r * c r i j from
      Finset.sum_congr rfl fun r _ => by ring]
  ext i j
  simp only [Matrix.map_apply, genericPencil, pencil, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]
  rw [MvPolynomial.eval_C, haff i j, mul_comm (H i j) lam]

/-! ### 4. 结论 45 的 (ii) ⇒ (i) -/

/-- **结论 45 的充分方向（函数域 gcd ⇒ 存在满足谱条件的纤维参数）.**

设 `H` 是固定的行组，纤维的第二坐标取仿射形式 `A(t) = b + ∑ r, t r • c r`。
若一般点铅笔 `λH - A(t)` 的全部 `d × d` 子式在函数域 `F = K(X_r)` 上的 gcd 是单位
（即 `deg_λ g = 0`），则存在参数点 `t₀ : σ → K`，使特化后的铅笔在**每个** `λ` 处秩至少 `d`。
这就是结论 45 中"函数域里算一次 gcd"到"纤维中存在好点"的装配。 -/
theorem exists_point_of_gcd_unit {σ : Type*} [Fintype σ] [Infinite K] {q k d : ℕ}
    (H b : Fin q → Fin k → K) (c : σ → Fin q → Fin k → K)
    (s : Finset ((Fin d → Fin q) × (Fin d → Fin k)))
    (hgcd : IsUnit (s.gcd (genericMinorFamily (K := K) H b c))) :
    ∃ t0 : σ → K, ∀ lam : K,
      d ≤ (pencil H (fun i j => b i j + ∑ r, t0 r * c r i j) lam).rank := by
  classical
  set M := genericPencil (K := K) H b c
  set f := genericMinorFamily (K := K) H b c
  -- 1. Bézout：gcd 是子式的组合
  obtain ⟨g, hg⟩ := Finset.gcd_eq_sum_mul s f
  obtain ⟨u, hu⟩ := hgcd
  have hbez : (1 : Polynomial (FractionRing (MvPolynomial σ K)))
      = ∑ p ∈ s, f p * ((↑(u⁻¹) : Polynomial (FractionRing (MvPolynomial σ K))) * g p) := by
    have h1 : ((↑(u⁻¹) : Polynomial (FractionRing (MvPolynomial σ K))) * ↑u) = 1 :=
      Units.inv_mul u
    rw [← h1, hu, hg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  -- 2. 清分母：得到 `C D = ∑ (d-子式) * c' p`，`D ≠ 0`
  obtain ⟨D, hD0, c', hc'⟩ := exists_clear_denominators (K := K) s
    (fun p => (↑(u⁻¹) : Polynomial (FractionRing (MvPolynomial σ K))) * g p)
  have hclear : Polynomial.C D = ∑ p ∈ s, (M.submatrix p.1 p.2).det * c' p := by
    apply Polynomial.map_injective (algebraMap (MvPolynomial σ K)
      (FractionRing (MvPolynomial σ K))) (IsFractionRing.injective _ _)
    rw [Polynomial.map_C, Polynomial.map_sum]
    have hstep : ∑ p ∈ s, Polynomial.map (algebraMap (MvPolynomial σ K)
          (FractionRing (MvPolynomial σ K)))
          ((M.submatrix p.1 p.2).det * c' p)
        = Polynomial.C (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) D) := by
      calc ∑ p ∈ s, Polynomial.map (algebraMap (MvPolynomial σ K)
              (FractionRing (MvPolynomial σ K))) ((M.submatrix p.1 p.2).det * c' p)
          = ∑ p ∈ s, f p * Polynomial.map (algebraMap (MvPolynomial σ K)
              (FractionRing (MvPolynomial σ K))) (c' p) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Polynomial.map_mul]
            have hdet : Polynomial.map (algebraMap (MvPolynomial σ K)
                (FractionRing (MvPolynomial σ K))) ((M.submatrix p.1 p.2).det) = f p := by
              rw [← Polynomial.coe_mapRingHom]
              exact map_det_submatrix M (Polynomial.mapRingHom (algebraMap (MvPolynomial σ K)
                (FractionRing (MvPolynomial σ K)))) p
            rw [hdet]
        _ = ∑ p ∈ s, f p * ((↑(u⁻¹) : Polynomial (FractionRing (MvPolynomial σ K)))
              * g p * Polynomial.C (algebraMap (MvPolynomial σ K)
                (FractionRing (MvPolynomial σ K)) D)) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [← hc' p hp]
        _ = (∑ p ∈ s, f p * ((↑(u⁻¹) : Polynomial (FractionRing (MvPolynomial σ K)))
              * g p)) * Polynomial.C (algebraMap (MvPolynomial σ K)
                (FractionRing (MvPolynomial σ K)) D) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun p _ => by ring
        _ = 1 * Polynomial.C (algebraMap (MvPolynomial σ K)
              (FractionRing (MvPolynomial σ K)) D) := by rw [← hbez]
        _ = Polynomial.C (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) D) :=
            one_mul _
    exact hstep.symm
  -- 3. 取一个使 `D` 不消失的参数点
  obtain ⟨t0, ht0⟩ : ∃ t0 : σ → K, MvPolynomial.eval t0 D ≠ 0 := by
    by_contra h
    simp only [not_exists, ne_eq, not_not] at h
    exact hD0 (MvPolynomial.funext fun x => by rw [h x, map_zero])
  refine ⟨t0, fun lam => ?_⟩
  -- 4. 在该点特化：若秩掉到 `d` 以下，则所有 `d`-子式为零，与 `C D` 的组合矛盾
  set ψ : Polynomial (MvPolynomial σ K) →+* K :=
    Polynomial.eval₂RingHom (MvPolynomial.eval t0) lam
  have hMψ : M.map ⇑ψ = pencil H (fun i j => b i j + ∑ r, t0 r * c r i j) lam :=
    genericPencil_spec H b c t0 lam
  have hψC : ψ (Polynomial.C D) = MvPolynomial.eval t0 D := by
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
  by_contra hlt
  rw [not_le] at hlt
  have hzero : ∀ p ∈ s, ψ ((M.submatrix p.1 p.2).det) = 0 := by
    intro p _
    rw [map_det_submatrix M ψ p, hMψ]
    have hz : ((pencil H (fun i j => b i j + ∑ r, t0 r * c r i j) lam).submatrix
        p.1 p.2).det = 0 := by
      by_contra hne
      exact absurd (le_rank_of_det_submatrix_ne_zero _ p.1 p.2 hne) (not_le.mpr hlt)
    rw [hz]
  have heval : ψ (Polynomial.C D) = ∑ p ∈ s, ψ ((M.submatrix p.1 p.2).det) * ψ (c' p) := by
    rw [hclear, map_sum]
    exact Finset.sum_congr rfl fun p _ => map_mul ψ _ _
  have hDzero : MvPolynomial.eval t0 D = 0 := by
    rw [← hψC, heval]
    exact Finset.sum_eq_zero fun p hp => by rw [hzero p hp, zero_mul]
  exact ht0 hDzero



end Q1.Section05_FibreGeometry.Subsection01_FibreStructure.Criterion
