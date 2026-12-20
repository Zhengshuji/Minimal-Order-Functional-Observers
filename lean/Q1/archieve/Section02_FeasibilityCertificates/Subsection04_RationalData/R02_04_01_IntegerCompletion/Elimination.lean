import Mathlib
import Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.R02_04_01_IntegerCompletion.BitLength
import Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.R02_04_02_RationalBasis.BitLenAdd
import Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.R02_04_02_RationalBasis.RationalBasis

/-!
`Q1/Section02_FeasibilityCertificates/Subsection04_RationalData/R02_04_01_IntegerCompletion/Elimination.lean`

02.04.01 整数补基与位长：**把精确 Gram 行列式选行测试细化为消元程序**。

`BitLength.lean` 的选行测试 `coordinateRowsIndependent` 是 `decide ((A * Aᵀ).det ≠ 0)`：
正确，但要判定一个 `k × k` 行列式。本文件把同一个测试细化成逐行的 **Gram–Schmidt 消元**：
每步只做内积与一次投影（`gsStep`），消去首行方向后在投影后的行集上递归；某步出现零行即拒绝。

主要内容：
* `dot`：有理向量内积及其双线性、正定性（`dot_self_eq_zero`）；
* `gsStep` / `proj`：一步消元投影，`proj` 是 `ℚ`-线性映射，核恰为 `span {a0}`
  （`proj_eq_zero_iff`）；
* `linearIndependent_finSucc_iff_gs`：**消元一步的充要条件**——`Fin (k+1)` 族线性无关，
  当且仅当首行非零且投影后的 `Fin k` 族线性无关；
* `eliminateTestFn` / `eliminateTest`：可执行的消元选行测试，`eliminateTest_spec` 证明它
  与 `LinearIndependent` 等价，`eliminateTest_iff_coordinateRowsIndependent` 证明它与
  Gram 行列式测试给出同一答案；
* `eliminateTest_append_iff_notMem`：独立前缀上追加一行的接受条件（供扫描复用）；
* `scanEliminationCoordinateRows`：用消元测试驱动的选行扫描，规格与
  `scanRationalCoordinateRows_spec` 相同；
* `exists_ordered_completion_of_elimination` / `coordinate_change_of_elimination`：
  把抽象的独立性前提换成可执行的消元证书，并接上既有的清分母 + Cramer 位长换基链；
* `bitLenRat_sum_le` / `bitLenRat_dot_le` / `bitLenRat_pivot_le` / `bitLenRat_gsStep_le`：
  内积与**单步消元**输出的位长界（`m` 与输入位长的显式多项式）。

边界：整体位操作成本不形式化。位长方面只给到**单步**：`bitLenRat_gsStep_le` 说明一次投影
至多把位长放大一个多项式因子；把 `k` 步复合压成多项式需要 Bareiss 的精确除法
（表中元素 = 边界子式的 Sylvester/Desnanot–Jacobi 恒等式），本条未形式化。
-/

namespace Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.IntegerCompletion

open Matrix Finset
open Q1.Section00_EquivalentReformulation.Subsection03_Projections.StructureBound
open Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.AttainablePairs
open Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion

/-! ## 1. 内积 -/

/-- 有理向量内积 `⟪u, v⟫ = ∑ j, u j * v j`。 -/
def dot {m : ℕ} (u v : Fin m → ℚ) : ℚ := ∑ j, u j * v j

theorem dot_add_left {m : ℕ} (u v w : Fin m → ℚ) : dot (u + v) w = dot u w + dot v w := by
  unfold dot
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _ => by simp only [Pi.add_apply]; ring)

theorem dot_smul_left {m : ℕ} (c : ℚ) (u v : Fin m → ℚ) : dot (c • u) v = c * dot u v := by
  unfold dot
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

theorem dot_self_nonneg {m : ℕ} (u : Fin m → ℚ) : 0 ≤ dot u u := by
  unfold dot
  exact Finset.sum_nonneg (fun j _ => mul_self_nonneg (u j))

/-- 内积的正定性：`⟪u, u⟫ = 0` 当且仅当 `u = 0`。 -/
theorem dot_self_eq_zero {m : ℕ} (u : Fin m → ℚ) : dot u u = 0 ↔ u = 0 := by
  unfold dot
  rw [Finset.sum_eq_zero_iff_of_nonneg (f := fun j => u j * u j)
    (fun j _ => mul_self_nonneg (u j))]
  constructor
  · intro h
    funext j
    exact mul_self_eq_zero.mp (h j (Finset.mem_univ j))
  · intro h j _
    rw [h]
    simp

theorem dot_self_pos {m : ℕ} {u : Fin m → ℚ} (hu : u ≠ 0) : 0 < dot u u :=
  lt_of_le_of_ne (dot_self_nonneg u) (fun h => hu ((dot_self_eq_zero u).mp h.symm))

/-! ## 2. 一步消元投影 -/

/-- **一步消元**：从 `v` 中减去它在 `a0` 方向的分量，
`v ↦ v - (⟪v, a0⟫ / ⟪a0, a0⟫) • a0`。

`a0 = 0` 时约定分母为 `0`（除零取 `0`，`v` 原样返回）；该分支正是 `eliminateTest` 立即
拒绝零行的情形，故不影响正确性。 -/
def gsStep {m : ℕ} (a0 v : Fin m → ℚ) : Fin m → ℚ :=
  fun j => v j - (dot v a0 / dot a0 a0) * a0 j

/-- 一步消元作为 `ℚ`-线性映射。 -/
def proj {m : ℕ} (a0 : Fin m → ℚ) : (Fin m → ℚ) →ₗ[ℚ] (Fin m → ℚ) where
  toFun v := gsStep a0 v
  map_add' u v := by
    funext j
    simp only [gsStep, Pi.add_apply, dot_add_left u v a0]
    ring
  map_smul' c u := by
    funext j
    simp only [gsStep, Pi.smul_apply, smul_eq_mul, dot_smul_left c u a0, RingHom.id_apply]
    ring

theorem proj_apply {m : ℕ} (a0 v : Fin m → ℚ) : proj a0 v = gsStep a0 v := rfl

/-- 投影把首行方向整块消掉：`proj a0 a0 = 0`。 -/
theorem proj_self {m : ℕ} (a0 : Fin m → ℚ) : proj a0 a0 = 0 := by
  by_cases h0 : a0 = 0
  · subst h0
    funext j
    simp [proj, gsStep, dot]
  · have hp : dot a0 a0 ≠ 0 := fun h => h0 ((dot_self_eq_zero a0).mp h)
    funext j
    simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, gsStep, Pi.zero_apply]
    rw [div_self hp]
    ring

/-- **投影的核**：`a0 ≠ 0` 时，`proj a0 v = 0` 当且仅当 `v` 落在 `a0` 张成的直线上。 -/
theorem proj_eq_zero_iff {m : ℕ} {a0 : Fin m → ℚ} (h0 : a0 ≠ 0) (v : Fin m → ℚ) :
    proj a0 v = 0 ↔ v ∈ Submodule.span ℚ ({a0} : Set (Fin m → ℚ)) := by
  have hp : dot a0 a0 ≠ 0 := fun h => h0 ((dot_self_eq_zero a0).mp h)
  constructor
  · intro h
    refine (Submodule.mem_span_singleton (R := ℚ) (x := v) (y := a0)).mpr
      ⟨dot v a0 / dot a0 a0, ?_⟩
    funext j
    have hj := congrFun h j
    simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, gsStep, Pi.zero_apply,
      Pi.smul_apply, smul_eq_mul] at hj ⊢
    linarith
  · intro h
    obtain ⟨c, rfl⟩ :=
      (Submodule.mem_span_singleton (R := ℚ) (x := v) (y := a0)).mp h
    funext j
    simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, gsStep, Pi.zero_apply,
      Pi.smul_apply, smul_eq_mul, dot_smul_left c a0 a0]
    field_simp
    ring

/-! ## 3. 消元一步的正确性 -/

/-- **消元一步的充要条件**：`rows : Fin (k+1) → Fin m → ℚ` 线性无关，当且仅当首行非零，
且投影后的 `Fin k` 族线性无关。

依据：`proj (rows 0)` 线性且核为 `span {rows 0}`，故“整族无关”等价于
“首行非零 + 其余行在商空间（即投影后）里无关”。 -/
theorem linearIndependent_finSucc_iff_gs {m k : ℕ} (rows : Fin (k + 1) → Fin m → ℚ) :
    LinearIndependent ℚ rows ↔
      rows 0 ≠ 0 ∧ LinearIndependent ℚ (fun i : Fin k => gsStep (rows 0) (rows i.succ)) := by
  have htail : Fin.tail rows = fun i : Fin k => rows i.succ := rfl
  constructor
  · intro hind
    have h0 : rows 0 ≠ 0 := hind.ne_zero 0
    have hcons := hind
    rw [linearIndependent_finSucc, htail] at hcons
    obtain ⟨hrest, hnot⟩ := hcons
    refine ⟨h0, ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hmem : (∑ i : Fin k, g i • rows i.succ) ∈
        Submodule.span ℚ (Set.range (fun i : Fin k => rows i.succ)) := by
      refine Submodule.sum_mem _ (fun i _ => ?_)
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hproj : proj (rows 0) (∑ i : Fin k, g i • rows i.succ) = 0 := by
      have hg' : (∑ i : Fin k, g i • proj (rows 0) (rows i.succ)) = 0 := by
        simpa only [proj_apply] using hg
      rw [map_sum]
      simpa only [map_smul] using hg'
    have hspan : (∑ i : Fin k, g i • rows i.succ) ∈
        Submodule.span ℚ ({rows 0} : Set (Fin m → ℚ)) := (proj_eq_zero_iff h0 _).mp hproj
    have hzero : (∑ i : Fin k, g i • rows i.succ) = 0 := by
      obtain ⟨c, hc⟩ :=
        (Submodule.mem_span_singleton (R := ℚ) (x := _) (y := rows 0)).mp hspan
      by_cases hc0 : c = 0
      · rw [← hc, hc0, zero_smul]
      · exfalso
        have hmem' : rows 0 ∈
            Submodule.span ℚ (Set.range (fun i : Fin k => rows i.succ)) := by
          have h := Submodule.smul_mem
            (Submodule.span ℚ (Set.range (fun i : Fin k => rows i.succ))) c⁻¹ hmem
          rwa [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul] at h
        exact hnot hmem'
    intro i
    exact (Fintype.linearIndependent_iff.mp hrest) g hzero i
  · rintro ⟨h0, hind⟩
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsplit : (∑ i : Fin (k + 1), g i • rows i) =
        g 0 • rows 0 + ∑ i : Fin k, g i.succ • rows i.succ := by
      rw [Fin.sum_univ_succ]
    rw [hsplit] at hg
    have hproj : g 0 • proj (rows 0) (rows 0) +
        ∑ i : Fin k, g i.succ • proj (rows 0) (rows i.succ) = 0 := by
      have h := congrArg (proj (rows 0)) hg
      simpa only [map_add, map_smul, map_sum, map_zero] using h
    rw [proj_self, smul_zero, zero_add] at hproj
    have hgi : ∀ i : Fin k, g i.succ = 0 :=
      Fintype.linearIndependent_iff.mp hind _ (by simpa only [proj_apply] using hproj)
    have hsum0 : (∑ i : Fin k, g i.succ • rows i.succ) = 0 := by
      refine Finset.sum_eq_zero (fun i _ => ?_)
      rw [hgi i, zero_smul]
    rw [hsum0, add_zero] at hg
    intro i
    cases i using Fin.cases with
    | zero =>
      rcases smul_eq_zero.mp hg with h | h
      · exact h
      · exact absurd h h0
    | succ i => exact hgi i

/-! ## 4. 可执行的消元选行测试 -/

/-- **消元测试（函数形式）**：逐行 Gram–Schmidt 消元，遇到零行即拒绝。 -/
def eliminateTestFn {m : ℕ} : (k : ℕ) → (Fin k → Fin m → ℚ) → Bool
  | 0, _ => true
  | k + 1, rows =>
      if rows 0 = 0 then false
      else eliminateTestFn k (fun i => gsStep (rows 0) (rows i.succ))

/-- **消元测试的正确性**：测试通过当且仅当这些行线性无关。 -/
theorem eliminateTestFn_spec {m : ℕ} :
    (k : ℕ) → (rows : Fin k → Fin m → ℚ) →
      (eliminateTestFn k rows = true ↔ LinearIndependent ℚ rows)
  | 0, rows => by
    have h : LinearIndependent ℚ rows := by
      change LinearIndependent ℚ (fun i : Fin 0 => rows i)
      exact linearIndependent_empty_type
    simp [eliminateTestFn, h]
  | k + 1, rows => by
    have hstep := linearIndependent_finSucc_iff_gs rows
    by_cases h0 : rows 0 = 0
    · have hfalse : eliminateTestFn (k + 1) rows = false := by
        simp [eliminateTestFn, h0]
      rw [hfalse]
      constructor
      · intro h
        exact absurd h (by simp)
      · intro h
        exact ((h.ne_zero 0) h0).elim
    · have hrec : eliminateTestFn (k + 1) rows =
          eliminateTestFn k (fun i => gsStep (rows 0) (rows i.succ)) := by
        simp [eliminateTestFn, h0]
      rw [hrec, eliminateTestFn_spec k _, hstep]
      exact ⟨fun h => ⟨h0, h⟩, fun h => h.2⟩

/-- 列表形式的消元测试（把列表当成其 `get` 族）。 -/
def eliminateTest {m : ℕ} (rows : List (Fin m → ℚ)) : Bool :=
  eliminateTestFn rows.length rows.get

theorem eliminateTest_spec {m : ℕ} (rows : List (Fin m → ℚ)) :
    eliminateTest rows = true ↔ LinearIndependent ℚ rows.get :=
  eliminateTestFn_spec rows.length rows.get

/-- 消元测试与 Gram 行列式测试给出同一答案（复用 `coordinateRowsIndependent_spec`）。 -/
theorem eliminateTest_iff_coordinateRowsIndependent {m : ℕ} (rows : List (Fin m → ℚ)) :
    eliminateTest rows = true ↔ coordinateRowsIndependent rows = true := by
  rw [eliminateTest_spec, coordinateRowsIndependent_spec]

/-- 独立前缀上追加一行的接受条件：等价于新行不在旧行的张成中
（复用 `coordinateRowsIndependent_append_spec`）。 -/
theorem eliminateTest_append_iff_notMem {m : ℕ} (rows : List (Fin m → ℚ)) (v : Fin m → ℚ)
    (hr : LinearIndependent ℚ rows.get) :
    eliminateTest (rows ++ [v]) = true ↔
      v ∉ Submodule.span ℚ {x | x ∈ rows} := by
  rw [eliminateTest_iff_coordinateRowsIndependent,
    coordinateRowsIndependent_append_spec rows v hr]

/-! ## 5. 用消元测试驱动选行扫描 -/

/-- 用消元测试驱动的选行扫描：保持输入顺序，逐行询问一次。 -/
def scanEliminationCoordinateRows {m : ℕ} (kept candidates : List (Fin m → ℚ)) :
    List (Fin m → ℚ) × ℕ :=
  scanCoordinateRows (fun selected v => eliminateTest (selected ++ [v])) kept candidates

/-- 消元扫描的查询数：每个候选恰好一次（复用 `scanCoordinateRows_queries`）。 -/
theorem scanEliminationCoordinateRows_queries {m : ℕ}
    (kept candidates : List (Fin m → ℚ)) :
    (scanEliminationCoordinateRows kept candidates).2 = candidates.length :=
  scanCoordinateRows_queries _ _ _

/-- **消元扫描的正确性**：输出仍线性无关，且张成不变
（与 `scanRationalCoordinateRows_spec` 同一规格，只是把 Gram 行列式测试换成消元测试）。 -/
theorem scanEliminationCoordinateRows_spec {m : ℕ} (kept candidates : List (Fin m → ℚ))
    (hr : LinearIndependent ℚ kept.get) :
    LinearIndependent ℚ (scanEliminationCoordinateRows kept candidates).1.get ∧
      Submodule.span ℚ {x | x ∈ (scanEliminationCoordinateRows kept candidates).1} =
        Submodule.span ℚ {x | x ∈ kept ++ candidates} := by
  induction candidates generalizing kept with
  | nil => simpa [scanEliminationCoordinateRows, scanCoordinateRows] using hr
  | cons v vs ih =>
    cases h : eliminateTest (kept ++ [v]) with
    | true =>
      have hnext := (eliminateTest_spec _).mp h
      have step : (scanEliminationCoordinateRows kept (v :: vs)).1 =
          (scanEliminationCoordinateRows (kept ++ [v]) vs).1 := by
        unfold scanEliminationCoordinateRows
        rw [scanCoordinateRows]
        dsimp only
        rw [if_pos h]
      rw [step]
      simpa only [List.append_assoc, List.singleton_append] using ih (kept ++ [v]) hnext
    | false =>
      have hv : v ∈ Submodule.span ℚ {x | x ∈ kept} := by
        by_contra hn
        have := (eliminateTest_append_iff_notMem kept v hr).mpr hn
        simp [h] at this
      have hspan : Submodule.span ℚ {x | x ∈ kept ++ vs} =
          Submodule.span ℚ {x | x ∈ kept ++ v :: vs} := by
        apply le_antisymm
        · apply Submodule.span_mono
          intro x hx
          simp only [Set.mem_ofPred_eq, List.mem_append, List.mem_cons] at hx ⊢
          tauto
        · apply Submodule.span_le.mpr
          intro x hx
          simp only [Set.mem_ofPred_eq, List.mem_append, List.mem_cons] at hx
          rcases hx with hk | rfl | ht
          · exact Submodule.subset_span (List.mem_append_left _ hk)
          · exact Submodule.span_mono
              (fun _ hy => List.mem_append_left vs hy) hv
          · exact Submodule.subset_span (List.mem_append_right _ ht)
      have step : (scanEliminationCoordinateRows kept (v :: vs)).1 =
          (scanEliminationCoordinateRows kept vs).1 := by
        unfold scanEliminationCoordinateRows
        rw [scanCoordinateRows]
        dsimp only
        rw [if_neg (by simp [h])]
      rw [step]
      exact ⟨(ih kept hr).1, (ih kept hr).2.trans hspan⟩

/-- 扫描只向后追加，保留全部初始前缀（复用 `scanCoordinateRows_extends`）。 -/
theorem scanEliminationCoordinateRows_extends {m : ℕ} (kept candidates : List (Fin m → ℚ)) :
    ∃ added, (scanEliminationCoordinateRows kept candidates).1 = kept ++ added :=
  scanCoordinateRows_extends _ _ _

/-! ## 6. 与既有补基/换基接口的合成 -/

/-- **用可执行的消元证书替代补基前提**：`exists_ordered_completion` 要求的抽象假设
`LinearIndependent ℚ R.row` 可以换成对 `R` 各行运行一次 `eliminateTestFn`。 -/
theorem exists_ordered_completion_of_elimination {m ℓ : ℕ} (hℓ : ℓ ≤ m)
    (R : Matrix (Fin ℓ) (Fin m) ℚ)
    (hR : eliminateTestFn ℓ R.row = true)
    (M : ℕ) (hM : 1 ≤ M)
    (hbound : ∀ i j, (R i j).num.natAbs ≤ M ∧ (R i j).den ≤ M) :
    ∃ B : Matrix (Fin m) (Fin m) ℚ, B.det ≠ 0 ∧
      B.submatrix (Fin.castLE hℓ) id = R ∧
      ∀ i j, (B i j).num.natAbs ≤ M ∧ (B i j).den ≤ M :=
  exists_ordered_completion hℓ R ((eliminateTestFn_spec ℓ R.row).mp hR) M hM hbound

/-- **消元证书 → 坐标变换与输出位长**：把消元证书接上既有的清分母 + Cramer 位长链
（`bounded_change_from_ordered_completion`，其内部为 `integer_completion_coordinate_change`），
得到同时归一化行空间、且有 `m! · (M · M^(m²-1))^m` 逐元素位界的坐标变换。 -/
theorem coordinate_change_of_elimination {m ℓ : ℕ} {ι : Type*} [Fintype ι]
    (X : Matrix ι (Fin m) ℚ) (hℓ : ℓ ≤ m) (R : Matrix (Fin ℓ) (Fin m) ℚ)
    (hR : eliminateTestFn ℓ R.row = true) (M : ℕ) (hM : 1 ≤ M)
    (hbound : ∀ i j, (R i j).num.natAbs ≤ M ∧ (R i j).den ≤ M)
    (hS : rowSpace X = rowSpace R) :
    ∃ Y : Matrix (Fin m) (Fin m) ℚ, IsUnit Y.det ∧
      rowSpace (X * Y) = firstCoordSubmodule (K := ℚ) (m := m) ℓ hℓ ∧
      ∀ i j, (Y i j).num.natAbs ≤ m.factorial * (M * M ^ (m*m-1)) ^ m ∧
        (Y i j).den ≤ m.factorial * (M * M ^ (m*m-1)) ^ m := by
  obtain ⟨B, hd, hprefix, hb⟩ := exists_ordered_completion_of_elimination hℓ R hR M hM hbound
  exact bounded_change_from_ordered_completion X hℓ B M hM
    (fun i j => (hb i j).1) (fun i j => (hb i j).2) hd (by rw [hprefix, hS])

/-! ## 7. 消元每一步要比较的量的位长 -/

open Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.RationalBasis

/-- 有限和的位长界：`n` 项、每项位长不超过 `B`，和的位长不超过 `1 + n * (1 + B)`。 -/
theorem bitLenRat_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℚ) (B : ℕ)
    (h : ∀ i ∈ s, bitLenRat (f i) ≤ B) :
    bitLenRat (s.sum f) ≤ 1 + s.card * (1 + B) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty, Finset.card_empty, bitLenRat_zero]
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 : bitLenRat (f a + s.sum f) ≤ 1 + bitLenRat (f a) + bitLenRat (s.sum f) :=
      bitLenRat_add _ _
    have h2 : bitLenRat (f a) ≤ B := h a (Finset.mem_insert_self a s)
    have h3 : bitLenRat (s.sum f) ≤ 1 + s.card * (1 + B) :=
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have h4 : 1 + bitLenRat (f a) + bitLenRat (s.sum f) ≤
        1 + B + (1 + s.card * (1 + B)) :=
      Nat.add_le_add (Nat.add_le_add_left h2 1) h3
    refine le_trans h1 (le_trans h4 ?_)
    rw [Nat.add_mul, one_mul]
    omega

/-- **内积的位长界**：两行的每个坐标位长不超过 `B`，则内积位长不超过
`1 + m * (1 + 2B)`。这是 `eliminateTest` 每一步唯一需要比较的量（`dot a0 a0` 是否为零）。 -/
theorem bitLenRat_dot_le {m : ℕ} (u v : Fin m → ℚ) (B : ℕ)
    (hu : ∀ j, bitLenRat (u j) ≤ B) (hv : ∀ j, bitLenRat (v j) ≤ B) :
    bitLenRat (dot u v) ≤ 1 + m * (1 + (B + B)) := by
  have h : ∀ j ∈ (Finset.univ : Finset (Fin m)), bitLenRat (u j * v j) ≤ B + B :=
    fun j _ => le_trans (bitLenRat_mul _ _) (Nat.add_le_add (hu j) (hv j))
  have := bitLenRat_sum_le (Finset.univ : Finset (Fin m)) (fun j => u j * v j) (B + B) h
  simpa [dot, Finset.card_univ] using this

/-- 消元测试接受的枢轴判据 `dot a0 a0 ≠ 0` 涉及的数只有多项式位长。 -/
theorem bitLenRat_pivot_le {m : ℕ} (a0 : Fin m → ℚ) (B : ℕ) (hB : ∀ j, bitLenRat (a0 j) ≤ B) :
    bitLenRat (dot a0 a0) ≤ 1 + m * (1 + (B + B)) :=
  bitLenRat_dot_le a0 a0 B hB hB

/-- 倒数的位长不增加：既约形式下取倒数只是分子分母互换。 -/
theorem bitLenRat_inv_le (q : ℚ) : bitLenRat q⁻¹ ≤ bitLenRat q := by
  rcases eq_or_ne q 0 with hq | hq
  · rw [hq, _root_.inv_zero, bitLenRat_zero]
  · have hnum : q.num ≠ 0 := by
      intro h
      apply hq
      rw [← Rat.num_div_den q, h]
      simp
    have hqde : q = ((q.num : ℤ) : ℚ) / ((q.den : ℤ) : ℚ) := by
      push_cast
      exact (Rat.num_div_den q).symm
    calc bitLenRat q⁻¹ = bitLenRat (((q.den : ℤ) : ℚ) / ((q.num : ℤ) : ℚ)) := by
          conv_lhs => rw [hqde, inv_div]
      _ ≤ max (bitLenInt (q.den : ℤ)) (bitLenInt q.num) :=
          bitLenRat_div_int_le _ _ hnum
      _ ≤ bitLenRat q :=
          max_le (by rw [bitLenInt_natCast]; exact nat_size_den_le_bitLenRat q)
            (bitLenInt_num_le_bitLenRat q)

theorem bitLenRat_neg (q : ℚ) : bitLenRat (-q) = bitLenRat q := by
  simp [bitLenRat, bitLenInt_neg]

/-- 差的位长界：`bitLenRat (a - b) ≤ 1 + bitLenRat a + bitLenRat b`。 -/
theorem bitLenRat_sub (a b : ℚ) :
    bitLenRat (a - b) ≤ 1 + bitLenRat a + bitLenRat b := by
  have h := bitLenRat_add a (-b)
  rw [bitLenRat_neg] at h
  simpa only [sub_eq_add_neg] using h

/-- 商的位长界：`bitLenRat (a / b) ≤ bitLenRat a + bitLenRat b`。 -/
theorem bitLenRat_div_le (a b : ℚ) : bitLenRat (a / b) ≤ bitLenRat a + bitLenRat b := by
  rw [div_eq_mul_inv]
  exact le_trans (bitLenRat_mul a b⁻¹) (Nat.add_le_add_left (bitLenRat_inv_le b) _)

/-- **一步消元的元素位长界**：若 `a0`、`v` 的每个坐标位长不超过 `B`，则投影后
`gsStep a0 v` 的每个坐标位长不超过 `1 + 2B + 2(1 + m(1 + 2B))`。

即：消元一步至多把位长放大一个与 `m`、`B` 成多项式的因子；这是“多项式位界”的单步版本。 -/
theorem bitLenRat_gsStep_le {m : ℕ} (a0 v : Fin m → ℚ) (B : ℕ)
    (h0 : ∀ j, bitLenRat (a0 j) ≤ B) (hv : ∀ j, bitLenRat (v j) ≤ B) (j : Fin m) :
    bitLenRat (gsStep a0 v j) ≤ 1 + 2 * B + 2 * (1 + m * (1 + (B + B))) := by
  generalize hCdef : (1 + m * (1 + (B + B))) = C
  have hC : bitLenRat (dot v a0) ≤ C := by
    rw [← hCdef]
    exact bitLenRat_dot_le v a0 B hv h0
  have hP : bitLenRat (dot a0 a0) ≤ C := by
    rw [← hCdef]
    exact bitLenRat_dot_le a0 a0 B h0 h0
  have hq : bitLenRat (dot v a0 / dot a0 a0) ≤ C + C :=
    le_trans (bitLenRat_div_le _ _) (Nat.add_le_add hC hP)
  have hmul : bitLenRat ((dot v a0 / dot a0 a0) * a0 j) ≤ C + C + B :=
    le_trans (bitLenRat_mul _ _) (Nat.add_le_add hq (h0 j))
  have hsub := bitLenRat_sub (v j) ((dot v a0 / dot a0 a0) * a0 j)
  show bitLenRat (v j - (dot v a0 / dot a0 a0) * a0 j) ≤ 1 + 2 * B + 2 * C
  calc bitLenRat (v j - (dot v a0 / dot a0 a0) * a0 j)
      ≤ 1 + bitLenRat (v j) + bitLenRat ((dot v a0 / dot a0 a0) * a0 j) := hsub
    _ ≤ 1 + B + (C + C + B) :=
        Nat.add_le_add (Nat.add_le_add_left (hv j) 1) hmul
    _ = 1 + 2 * B + 2 * C := by omega

end Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.IntegerCompletion
