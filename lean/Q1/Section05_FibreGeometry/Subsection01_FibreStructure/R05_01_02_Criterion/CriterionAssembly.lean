import Mathlib
import Q1.Section05_FibreGeometry.Subsection01_FibreStructure.R05_01_02_Criterion.GridPoint
import Q1.Section05_FibreGeometry.Subsection01_FibreStructure.R05_01_02_Criterion.Criterion
import Q1.Section05_FibreGeometry.Subsection01_FibreStructure.R05_01_02_Criterion.CriterionNecessity
import Q1.Section05_FibreGeometry.Subsection01_FibreStructure.R05_01_02_Criterion.FibreInstance
import Q1.Section05_FibreGeometry.Subsection01_FibreStructure.R05_01_01_FreeRowFibre.Fibre

/-!
05.01.02 结论 45 的装配：函数域 gcd 判据 ⇒ 纤维中存在满足谱条件的点。

`Criterion.le_rank_map_of_isUnit_gcd_minor` 与 `CriterionNecessity.rank_lt_of_gcd_pos`
是"系数域为代数闭域"的两个方向；本文件补上论文 §III 结论 45 中真正连接纤维的部分：

* `map_det_submatrix`：环同态与子式行列式交换；
* `exists_clear_denominators`：`F[λ]`（`F = FractionRing K[X]`）中有限族的公共分母，
  由 `Polynomial.isLocalization` 与 `IsLocalization.exist_integer_multiples` 得到；
* `genericPencil`：纤维参数化的"一般点"矩阵束 `λH - (b + ∑ r, X_r • c_r)`，其系数在
  纤维坐标环 `K[X_r]` 中；
* `genericMinorFamily`：一般点矩阵束在函数域 `F = K(X_r)` 上的全部 `d × d` 子式；
* `genericPencil_spec`：把一般点矩阵束在 `(t₀, λ)` 处求值得到具体的矩阵束；
* `exists_point_of_gcd_unit`：**结论 45 的 (ii) ⇒ (i)**：若一般点矩阵束的全部 `d × d`
  子式在函数域 `F[λ]` 中的 gcd 是单位，则存在参数点 `t₀`，使特化后的矩阵束在所有 `λ`
  处秩至少 `d`。
* `coeff_det_genericPencil_submatrix`：一般点矩阵束的 `d × d` 子式的 `λ^d` 系数等于
  对应 `H` 子式的行列式 `det H_{IJ}`；`leadingCoeff_det_genericPencil_submatrix`
  由此得到（当 `det H_{IJ} ≠ 0` 时）`λ`-首项系数为非零常数，这正是结论 45 的
  (i) ⇒ (ii) 所缺的引理；
* `forall_exists_rank_lt_of_gcd_not_isUnit`：**结论 45 的 (i) ⇒ (ii)** 的逆否形式：
  若全部 `d × d` 子式的 gcd 不是单位，则纤维的每个参数点都是坏的；
* `isUnit_gcd_of_exists_good_point` / `exists_good_point_iff_gcd_isUnit`：**结论 45 的
  (i) ⇒ (ii)** 以及完整的等价形式（全子式族）。

`forall_exists_rank_lt_of_gcd_not_isUnit` 以 `CriterionNecessity.rank_lt_of_gcd_pos`
为逆否步骤，与 `exists_point_of_gcd_unit` 合起来覆盖结论 45 的两个方向。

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

/-! ### 3. 一般点矩阵束 -/

/-- 由仿射参数化 `t ↦ b + ∑ r, t r • c r` 给出的"一般点"矩阵束：
`(genericPencil H b c) i j = λ * H i j - (b i j + ∑ r, X_r * c r i j)`，
系数在纤维坐标环 `K[X_r]` 中。 -/
noncomputable def genericPencil {σ : Type*} [Fintype σ] {q k : ℕ}
    (H b : Fin q → Fin k → K) (c : σ → Fin q → Fin k → K) :
    Matrix (Fin q) (Fin k) (Polynomial (MvPolynomial σ K)) :=
  fun i j => Polynomial.C (MvPolynomial.C (H i j)) * Polynomial.X
    - Polynomial.C (MvPolynomial.C (b i j)
        + ∑ r : σ, MvPolynomial.C (c r i j) * MvPolynomial.X r)

/-- 一般点矩阵束在函数域 `F = K(X_r)` 上的全部 `d × d` 子式，下标为选定的行/列对。
这就是结论 45 中的族（其 gcd 就是 `g`）。 -/
noncomputable def genericMinorFamily {σ : Type*} [Fintype σ] {q k d : ℕ}
    (H b : Fin q → Fin k → K) (c : σ → Fin q → Fin k → K) :
    (Fin d → Fin q) × (Fin d → Fin k) → Polynomial (FractionRing (MvPolynomial σ K)) :=
  fun p => (((genericPencil H b c).map (Polynomial.mapRingHom
    (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))))).submatrix p.1 p.2).det

/-- 一般点矩阵束在参数点 `t₀` 与 `λ` 处的值就是普通的矩阵束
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

/-- **清分母恒等式.** 由 gcd 为单位的 Bézout 组合，一次清掉有限族的分母：
存在非零 `D` 与多项式 `c'`，使 `C D = ∑_p (子式_p) * c'_p`。 -/
theorem exists_clear_identity {σ : Type*} [Fintype σ] {q k d : ℕ}
    (H b : Fin q → Fin k → K) (c : σ → Fin q → Fin k → K)
    (s : Finset ((Fin d → Fin q) × (Fin d → Fin k)))
    (hgcd : IsUnit (s.gcd (genericMinorFamily (K := K) H b c))) :
    ∃ (D : MvPolynomial σ K)
      (c' : (Fin d → Fin q) × (Fin d → Fin k) → Polynomial (MvPolynomial σ K)),
      D ≠ 0 ∧ Polynomial.C D =
        ∑ p ∈ s, ((genericPencil (K := K) H b c).submatrix p.1 p.2).det * c' p := by
  classical
  set M := genericPencil (K := K) H b c with hM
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
  refine ⟨D, c', hD0, ?_⟩
  simpa [hM] using hclear


/-- **由清分母恒等式得到秩条件.** 若 `C D = ∑ (子式) * c'` 且 `D(t₀) ≠ 0`，
则特化矩阵束在每个 `λ` 处秩至少 `d`。 -/
theorem rank_of_clear_identity {σ : Type*} [Fintype σ] {q k d : ℕ}
    (H b : Fin q → Fin k → K) (c : σ → Fin q → Fin k → K)
    (s : Finset ((Fin d → Fin q) × (Fin d → Fin k)))
    (D : MvPolynomial σ K)
    (c' : (Fin d → Fin q) × (Fin d → Fin k) → Polynomial (MvPolynomial σ K))
    (hclear : Polynomial.C D =
      ∑ p ∈ s, ((genericPencil (K := K) H b c).submatrix p.1 p.2).det * c' p)
    (t0 : σ → K) (ht0 : MvPolynomial.eval t0 D ≠ 0) :
    ∀ lam : K, d ≤ (pencil H (fun i j => b i j + ∑ r, t0 r * c r i j) lam).rank := by
  intro lam
  set M := genericPencil (K := K) H b c with hM
  have hclearM : Polynomial.C D = ∑ p ∈ s, (M.submatrix p.1 p.2).det * c' p := by
    simpa [hM] using hclear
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
    rw [hclearM, map_sum]
    exact Finset.sum_congr rfl fun p _ => map_mul ψ _ _
  have hDzero : MvPolynomial.eval t0 D = 0 := by
    rw [← hψC, heval]
    exact Finset.sum_eq_zero fun p hp => by rw [hzero p hp, zero_mul]
  exact ht0 hDzero



/-- **有界有理点（结论 45 的有理版本）.** 设数据在特征零域上，且一般点矩阵束
的全部 `d × d` 子式 gcd 为单位。则存在非零清分母 `D` 与**坐标有界**的参数点
`m : σ → ℕ`（每个坐标不超过 `D` 的总次数），使特化矩阵束在每个 `λ` 处秩至少 `d`。
坐标界只依赖 `D` 的次数，不依赖系数高度。 -/
theorem exists_bounded_point_of_gcd_unit {σ : Type*} [Fintype σ] [CharZero K] [Infinite K]
    {q k d : ℕ}
    (H b : Fin q → Fin k → K) (c : σ → Fin q → Fin k → K)
    (s : Finset ((Fin d → Fin q) × (Fin d → Fin k)))
    (hgcd : IsUnit (s.gcd (genericMinorFamily (K := K) H b c))) :
    ∃ (D : MvPolynomial σ K) (m : σ → ℕ), D ≠ 0 ∧
      (∀ i, m i ≤ D.totalDegree) ∧ ∀ lam : K,
        d ≤ (pencil H (fun i j => b i j + ∑ r, (m r : K) * c r i j) lam).rank := by
  classical
  obtain ⟨D, c', hD0, hclear⟩ := exists_clear_identity H b c s hgcd
  obtain ⟨m, hm, hm0⟩ := exists_eval_ne_zero_on_grid D hD0 (le_refl D.totalDegree)
  exact ⟨D, m, hD0, hm, rank_of_clear_identity H b c s D c' hclear (fun i => (m i : K)) hm0⟩


/-- **结论 45 的充分方向（函数域 gcd ⇒ 存在满足谱条件的纤维参数）.**

设 `H` 是固定的行组，纤维的第二坐标取仿射形式 `A(t) = b + ∑ r, t r • c r`。
若一般点矩阵束 `λH - A(t)` 的全部 `d × d` 子式在函数域 `F = K(X_r)` 上的 gcd 是单位
（即 `deg_λ g = 0`），则存在参数点 `t₀ : σ → K`，使特化后的矩阵束在**每个** `λ` 处秩至少 `d`。
这就是结论 45 中"函数域里算一次 gcd"到"纤维中存在好点"的装配。 -/
theorem exists_point_of_gcd_unit {σ : Type*} [Fintype σ] [Infinite K] {q k d : ℕ}
    (H b : Fin q → Fin k → K) (c : σ → Fin q → Fin k → K)
    (s : Finset ((Fin d → Fin q) × (Fin d → Fin k)))
    (hgcd : IsUnit (s.gcd (genericMinorFamily (K := K) H b c))) :
    ∃ t0 : σ → K, ∀ lam : K,
      d ≤ (pencil H (fun i j => b i j + ∑ r, t0 r * c r i j) lam).rank := by
  obtain ⟨D, c', hD0, hclear⟩ := exists_clear_identity H b c s hgcd
  obtain ⟨t0, ht0⟩ : ∃ t0 : σ → K, MvPolynomial.eval t0 D ≠ 0 := by
    by_contra h
    simp only [not_exists, ne_eq, not_not] at h
    exact hD0 (MvPolynomial.funext fun x => by rw [h x, map_zero])
  exact ⟨t0, rank_of_clear_identity H b c s D c' hclear t0 ht0⟩



/-! ### 5. 一般点矩阵束子式的 `λ`-首项系数 -/

/-- **子式的 `λ^d` 系数.** 一般点矩阵束 `λH - (b + ∑ r, X_r • c r)` 的 `d × d` 子式
按 `λ` 展开时，`λ^d` 的系数是 `H` 对应子式的行列式。

这是"`λ`-首项系数是非零常数"的来源：当 `det H_{IJ} ≠ 0` 时，该子式的 `λ` 次数
恰为 `d` 且首项系数为 `det H_{IJ}`（见 `leadingCoeff_det_genericPencil_submatrix`）。 -/
theorem coeff_det_genericPencil_submatrix {σ : Type*} [Fintype σ] {q k d : ℕ}
    (H b : Fin q → Fin k → K) (c : σ → Fin q → Fin k → K)
    (p : (Fin d → Fin q) × (Fin d → Fin k)) :
    Polynomial.coeff (((genericPencil H b c).submatrix p.1 p.2).det) d
      = MvPolynomial.C (Matrix.det (fun i j => H (p.1 i) (p.2 j))) := by
  classical
  set M : Matrix (Fin d) (Fin d) (Polynomial (MvPolynomial σ K)) :=
    (genericPencil H b c).submatrix p.1 p.2 with hM
  -- 每项的 `λ` 一次系数是 `C (H i j)`
  have hcoeff1 : ∀ i j, Polynomial.coeff (M i j) 1
      = MvPolynomial.C (H (p.1 i) (p.2 j)) := by
    intro i j
    have h : M i j = Polynomial.C (MvPolynomial.C (H (p.1 i) (p.2 j))) * Polynomial.X
        - Polynomial.C (MvPolynomial.C (b (p.1 i) (p.2 j))
            + ∑ r : σ, MvPolynomial.C (c r (p.1 i) (p.2 j)) * MvPolynomial.X r) := rfl
    rw [h, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    simp
  -- 每项的 `λ` 次数至多为一
  have hdeg1 : ∀ i j, (M i j).natDegree ≤ 1 := by
    intro i j
    have h : M i j = Polynomial.C (MvPolynomial.C (H (p.1 i) (p.2 j))) * Polynomial.X
        - Polynomial.C (MvPolynomial.C (b (p.1 i) (p.2 j))
            + ∑ r : σ, MvPolynomial.C (c r (p.1 i) (p.2 j)) * MvPolynomial.X r) := rfl
    rw [h]
    refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
    rw [max_le_iff]
    constructor
    · simpa using Polynomial.natDegree_C_mul_X_pow_le
        (MvPolynomial.C (H (p.1 i) (p.2 j))) 1
    · rw [Polynomial.natDegree_C]
      norm_num
  -- 排列乘积的 `λ^d` 系数是各因子一次系数之积
  have hcoeff_prod : ∀ σp : Equiv.Perm (Fin d),
      Polynomial.coeff (∏ i, M (σp i) i) d
        = ∏ i, MvPolynomial.C (H (p.1 (σp i)) (p.2 i)) := by
    intro σp
    have h := Polynomial.coeff_prod_of_natDegree_le (s := Finset.univ)
      (f := fun i => M (σp i) i) (n := 1) (fun i _ => hdeg1 (σp i) i)
    rw [Finset.card_univ, Fintype.card_fin, mul_one] at h
    rw [h]
    exact Finset.prod_congr rfl fun i _ => hcoeff1 (σp i) i
  -- 行列式按排列展开，逐项取 `λ^d` 系数
  calc Polynomial.coeff (M.det) d
      = ∑ σp : Equiv.Perm (Fin d),
          ((Equiv.Perm.sign σp : ℤ) : MvPolynomial σ K)
            * Polynomial.coeff (∏ i, M (σp i) i) d := by
        rw [Matrix.det_apply', Polynomial.finsetSum_coeff]
        exact Finset.sum_congr rfl fun σp _ => by rw [Polynomial.coeff_intCast_mul]
    _ = ∑ σp : Equiv.Perm (Fin d),
          ((Equiv.Perm.sign σp : ℤ) : MvPolynomial σ K)
            * ∏ i, MvPolynomial.C (H (p.1 (σp i)) (p.2 i)) := by
        exact Finset.sum_congr rfl fun σp _ => by rw [hcoeff_prod σp]
    _ = Matrix.det ((Matrix.of (fun i j => H (p.1 i) (p.2 j))).map MvPolynomial.C) := by
        rw [Matrix.det_apply']
        simp only [Matrix.map_apply, Matrix.of_apply]
    _ = MvPolynomial.C (Matrix.det (fun i j => H (p.1 i) (p.2 j))) := by
        exact (RingHom.map_det (MvPolynomial.C : K →+* MvPolynomial σ K)
          (Matrix.of (fun i j => H (p.1 i) (p.2 j)))).symm

/-- **子式的 `λ` 次数上界.** 一般点矩阵束的每个 `d × d` 子式作为 `λ` 的多项式，
次数至多为 `d`（与 `coeff_det_genericPencil_submatrix` 一起定出首项系数）。 -/
theorem natDegree_det_genericPencil_submatrix_le {σ : Type*} [Fintype σ] {q k d : ℕ}
    (H b : Fin q → Fin k → K) (c : σ → Fin q → Fin k → K)
    (p : (Fin d → Fin q) × (Fin d → Fin k)) :
    ((genericPencil H b c).submatrix p.1 p.2).det.natDegree ≤ d := by
  classical
  set M : Matrix (Fin d) (Fin d) (Polynomial (MvPolynomial σ K)) :=
    (genericPencil H b c).submatrix p.1 p.2 with hM
  have hdeg1 : ∀ i j, (M i j).natDegree ≤ 1 := by
    intro i j
    have h : M i j = Polynomial.C (MvPolynomial.C (H (p.1 i) (p.2 j))) * Polynomial.X
        - Polynomial.C (MvPolynomial.C (b (p.1 i) (p.2 j))
            + ∑ r : σ, MvPolynomial.C (c r (p.1 i) (p.2 j)) * MvPolynomial.X r) := rfl
    rw [h]
    refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
    rw [max_le_iff]
    constructor
    · simpa using Polynomial.natDegree_C_mul_X_pow_le
        (MvPolynomial.C (H (p.1 i) (p.2 j))) 1
    · rw [Polynomial.natDegree_C]
      norm_num
  rw [Matrix.det_apply']
  refine Polynomial.natDegree_sum_le_of_forall_le (s := Finset.univ)
    (f := fun σp : Equiv.Perm (Fin d) =>
      ((Equiv.Perm.sign σp : ℤ) : Polynomial (MvPolynomial σ K)) * ∏ i, M (σp i) i)
    (fun σp _ => ?_)
  have h1 : Polynomial.natDegree ((Equiv.Perm.sign σp : ℤ) : Polynomial (MvPolynomial σ K)) = 0 :=
    Polynomial.natDegree_intCast _
  have h2 : Polynomial.natDegree (∏ i, M (σp i) i) ≤ d := by
    calc Polynomial.natDegree (∏ i, M (σp i) i)
        ≤ ∑ i, Polynomial.natDegree (M (σp i) i) :=
          Polynomial.natDegree_prod_le (s := Finset.univ) (f := fun i => M (σp i) i)
      _ ≤ ∑ _i : Fin d, 1 := Finset.sum_le_sum fun i _ => hdeg1 (σp i) i
      _ = d := by simp
  have hmul := Polynomial.natDegree_mul_le
    (p := ((Equiv.Perm.sign σp : ℤ) : Polynomial (MvPolynomial σ K)))
    (q := ∏ i, M (σp i) i)
  omega

/-- **子式的 `λ`-首项系数.** 若 `H` 的对应 `d × d` 子式非退化（`det H_{IJ} ≠ 0`），
则一般点矩阵束的该子式 `λ` 次数恰为 `d`，且首项系数是非零常数 `det H_{IJ}`。 -/
theorem leadingCoeff_det_genericPencil_submatrix {σ : Type*} [Fintype σ] {q k d : ℕ}
    (H b : Fin q → Fin k → K) (c : σ → Fin q → Fin k → K)
    (p : (Fin d → Fin q) × (Fin d → Fin k))
    (hH : Matrix.det (fun i j => H (p.1 i) (p.2 j)) ≠ 0) :
    ((genericPencil H b c).submatrix p.1 p.2).det.leadingCoeff
      = MvPolynomial.C (Matrix.det (fun i j => H (p.1 i) (p.2 j))) := by
  have hcoeff := coeff_det_genericPencil_submatrix H b c p
  have hne : Polynomial.coeff (((genericPencil H b c).submatrix p.1 p.2).det) d ≠ 0 := by
    rw [hcoeff]
    exact MvPolynomial.C_ne_zero.mpr hH
  have hdeg : ((genericPencil H b c).submatrix p.1 p.2).det.natDegree = d := by
    refine le_antisymm (natDegree_det_genericPencil_submatrix_le H b c p) ?_
    by_contra h
    rw [not_le] at h
    exact hne (Polynomial.coeff_eq_zero_of_natDegree_lt h)
  rw [← Polynomial.coeff_natDegree, hdeg, hcoeff]

/-! ### 6. 结论 45 的 (i) ⇒ (ii) -/

/-- **结论 45 的 (i) ⇒ (ii) 的逆否形式.** 设 `H` 有一个非退化的 `d × d` 子式
（`rank H ≥ d`；由 `leadingCoeff_det_genericPencil_submatrix` 这给出一个 `λ`-首项系数
为非零常数的子式）。若一般点矩阵束的全部 `d × d` 子式在函数域 `F = K(X_r)` 上的 gcd
不是单位（即 `deg_λ g > 0`），则**每个**参数点都是坏的：对每个 `t₀` 都存在 `λ`，
使特化后的矩阵束秩小于 `d`。

证明：把 gcd 取成首一的正次数代表元 `g`，用
`CriterionNecessity.rank_lt_of_gcd_pos`（正次数 gcd + 首项系数为非零常数的子式
⇒ 每点有坏 `λ`）于一般点矩阵束，再用 `genericPencil_spec` 把结果读成纤维参数上的矩阵束。 -/
theorem forall_exists_rank_lt_of_gcd_not_isUnit {σ : Type*} [Fintype σ] {q k d : ℕ}
    (H b : Fin q → Fin k → ℂ) (c : σ → Fin q → Fin k → ℂ)
    (p0 : (Fin d → Fin q) × (Fin d → Fin k))
    (hH0 : Matrix.det (fun i j => H (p0.1 i) (p0.2 j)) ≠ 0)
    (hgcd : ¬ IsUnit ((Finset.univ : Finset ((Fin d → Fin q) × (Fin d → Fin k))).gcd
      (genericMinorFamily (K := ℂ) H b c))) :
    ∀ t0 : σ → ℂ, ∃ lam : ℂ,
      (pencil H (fun i j => b i j + ∑ r, t0 r * c r i j) lam).rank < d := by
  classical
  set g : Polynomial (FractionRing (MvPolynomial σ ℂ)) :=
    (Finset.univ : Finset ((Fin d → Fin q) × (Fin d → Fin k))).gcd
      (genericMinorFamily (K := ℂ) H b c) with hgdef
  -- `p0` 对应的子式非零
  have hminor_ne : ((genericPencil (K := ℂ) H b c).submatrix p0.1 p0.2).det ≠ 0 := by
    intro h
    have hlc := leadingCoeff_det_genericPencil_submatrix (K := ℂ) H b c p0 hH0
    rw [h, Polynomial.leadingCoeff_zero] at hlc
    exact (MvPolynomial.C_ne_zero.mpr hH0) hlc.symm
  -- 子式在 `R = K[X]` 上计算再映到函数域，就是 `genericMinorFamily`
  have hmap : ∀ p : (Fin d → Fin q) × (Fin d → Fin k),
      Polynomial.map (algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ)))
        (((genericPencil (K := ℂ) H b c).submatrix p.1 p.2).det)
        = genericMinorFamily (K := ℂ) H b c p := by
    intro p
    rw [← Polynomial.coe_mapRingHom]
    exact map_det_submatrix (genericPencil (K := ℂ) H b c)
      (Polynomial.mapRingHom (algebraMap (MvPolynomial σ ℂ)
        (FractionRing (MvPolynomial σ ℂ)))) p
  -- gcd 非零：它整除一个非零子式
  have hfam_ne : genericMinorFamily (K := ℂ) H b c p0 ≠ 0 := by
    rw [← hmap p0]
    intro h0
    exact hminor_ne (Polynomial.map_injective
      (f := algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ)))
      (IsFractionRing.injective _ _) (by rw [h0, Polynomial.map_zero]))
  have hg0 : g ≠ 0 := by
    rw [hgdef, Finset.gcd_ne_zero_iff]
    exact ⟨p0, Finset.mem_univ p0, hfam_ne⟩
  -- gcd 在域上是首一的
  have hmonic : g.Monic := by
    have h := Polynomial.monic_normalize (p := g) hg0
    rw [hgdef] at h
    rwa [Finset.normalize_gcd] at h
  -- 非单位 ⇒ 正次数
  have hdeg : 1 ≤ g.natDegree := by
    have hunit : ¬ IsUnit g := by rw [hgdef]; exact hgcd
    have h0 : g.natDegree ≠ 0 := by
      intro hz
      apply hunit
      rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hg0, hz]
      simp
    omega
  -- gcd 整除每个子式
  have hdvd : ∀ p : (Fin d → Fin q) × (Fin d → Fin k),
      g ∣ (minorR (genericPencil (K := ℂ) H b c) p).map
        (algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ))) := by
    intro p
    change g ∣ Polynomial.map (algebraMap (MvPolynomial σ ℂ)
      (FractionRing (MvPolynomial σ ℂ)))
      (((genericPencil (K := ℂ) H b c).submatrix p.1 p.2).det)
    rw [hgdef, hmap p]
    exact Finset.gcd_dvd (Finset.mem_univ p)
  intro t0
  obtain ⟨α, hα⟩ := rank_lt_of_gcd_pos (M := genericPencil (K := ℂ) H b c) (g := g)
    hmonic hdeg hdvd p0 (Matrix.det (fun i j => H (p0.1 i) (p0.2 j))) hH0
    (leadingCoeff_det_genericPencil_submatrix (K := ℂ) H b c p0 hH0) t0
  refine ⟨α, ?_⟩
  rw [← genericPencil_spec (K := ℂ) H b c t0 α]
  exact hα

/-- **结论 45 的 (i) ⇒ (ii).** 若纤维中存在参数点 `t₀`，使特化后的矩阵束在每个 `λ`
处秩至少 `d`，则一般点矩阵束的全部 `d × d` 子式在函数域上的 gcd 是单位
（即 `deg_λ g = 0`）。这是 `forall_exists_rank_lt_of_gcd_not_isUnit` 的直接逆否。 -/
theorem isUnit_gcd_of_exists_good_point {σ : Type*} [Fintype σ] {q k d : ℕ}
    (H b : Fin q → Fin k → ℂ) (c : σ → Fin q → Fin k → ℂ)
    (p0 : (Fin d → Fin q) × (Fin d → Fin k))
    (hH0 : Matrix.det (fun i j => H (p0.1 i) (p0.2 j)) ≠ 0)
    (hgood : ∃ t0 : σ → ℂ, ∀ lam : ℂ,
      d ≤ (pencil H (fun i j => b i j + ∑ r, t0 r * c r i j) lam).rank) :
    IsUnit ((Finset.univ : Finset ((Fin d → Fin q) × (Fin d → Fin k))).gcd
      (genericMinorFamily (K := ℂ) H b c)) := by
  classical
  by_contra hgcd
  obtain ⟨t0, ht0⟩ := hgood
  obtain ⟨lam, hlam⟩ := forall_exists_rank_lt_of_gcd_not_isUnit H b c p0 hH0 hgcd t0
  exact absurd (ht0 lam) (not_le.mpr hlam)

/-- **结论 45（仿射参数化形式）.** 固定非退化的 `d × d` 子式（`rank H ≥ d`），
纤维参数取仿射形式 `A(t) = b + ∑ r, t r • c r`。则
"存在参数点使矩阵束在每个 `λ` 处秩至少 `d`" 与
"一般点矩阵束的全部 `d × d` 子式在函数域上的 gcd 是单位" 等价。

两个方向分别由 `isUnit_gcd_of_exists_good_point` 与 `exists_point_of_gcd_unit`
给出；这是结论 45 的完整等价形式（全子式族 `s = univ`）。 -/
theorem exists_good_point_iff_gcd_isUnit {σ : Type*} [Fintype σ] {q k d : ℕ}
    (H b : Fin q → Fin k → ℂ) (c : σ → Fin q → Fin k → ℂ)
    (p0 : (Fin d → Fin q) × (Fin d → Fin k))
    (hH0 : Matrix.det (fun i j => H (p0.1 i) (p0.2 j)) ≠ 0) :
    (∃ t0 : σ → ℂ, ∀ lam : ℂ,
      d ≤ (pencil H (fun i j => b i j + ∑ r, t0 r * c r i j) lam).rank)
      ↔ IsUnit ((Finset.univ : Finset ((Fin d → Fin q) × (Fin d → Fin k))).gcd
        (genericMinorFamily (K := ℂ) H b c)) := by
  classical
  constructor
  · exact isUnit_gcd_of_exists_good_point H b c p0 hH0
  · intro hgcd
    exact exists_point_of_gcd_unit (K := ℂ) H b c
      (Finset.univ : Finset ((Fin d → Fin q) × (Fin d → Fin k))) hgcd



/-- **有界有理点（给定清分母恒等式）.** 若 `C D = ∑ 子式 * c'` 且 `D ≠ 0`，
则存在坐标 `≤ deg D` 的参数点，使特化矩阵束每点秩至少 `d`。
本定理的假设不含 `FractionRing`，便于在具体域（如 `ℚ`）上实例化。 -/
theorem exists_bounded_point_of_clear_identity {σ : Type*} [Fintype σ] [CharZero K]
    {q k d : ℕ}
    (H b : Fin q → Fin k → K) (c : σ → Fin q → Fin k → K)
    (s : Finset ((Fin d → Fin q) × (Fin d → Fin k)))
    (D : MvPolynomial σ K)
    (c' : (Fin d → Fin q) × (Fin d → Fin k) → Polynomial (MvPolynomial σ K))
    (hD0 : D ≠ 0)
    (hclear : Polynomial.C D =
      ∑ p ∈ s, ((genericPencil (K := K) H b c).submatrix p.1 p.2).det * c' p) :
    ∃ m : σ → ℕ, (∀ i, m i ≤ D.totalDegree) ∧ ∀ lam : K,
      d ≤ (pencil H (fun i j => b i j + ∑ r, (m r : K) * c r i j) lam).rank := by
  classical
  obtain ⟨m, hm, hm0⟩ := exists_eval_ne_zero_on_grid D hD0 (le_refl D.totalDegree)
  exact ⟨m, hm, rank_of_clear_identity H b c s D c' hclear (fun i => (m i : K)) hm0⟩

end Q1.Section05_FibreGeometry.Subsection01_FibreStructure.Criterion
