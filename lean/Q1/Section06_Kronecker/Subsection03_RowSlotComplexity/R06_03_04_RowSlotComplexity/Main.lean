import Mathlib
import Q1.Section06_Kronecker.Subsection03_RowSlotComplexity.R06_03_02_RowSlotComplexity.Main
import Q1.Section06_Kronecker.Subsection03_RowSlotComplexity.R06_03_04_RowSlotComplexity.ScanSolver
import Q1.Section03_ParametricComplexity.Subsection00_FeasibleOrderLegacy.R03_01_01_MinimalOrderTheorem.Main

/-! 06.03.04 的证明起点。剩余步骤见同目录 TODO_LEAN.md。 -/

namespace Q1.Section06_Kronecker.Subsection03_RowSlotComplexity.RowSlotComplexity060304

def truncateSlotMinimum (n : ℕ) (slot : Option ℕ) : Option ℕ :=
  slot.bind fun q => if q ≤ n then some q else none

theorem truncate_some_iff (n q m : ℕ) :
    truncateSlotMinimum n (some q) = some m ↔ q ≤ n ∧ q = m := by
  by_cases h : q ≤ n <;> simp [truncateSlotMinimum, h]

/-- If the unbounded slot solver returns the least feasible order (or certifies emptiness),
truncation returns exactly the least feasible order in the original range. -/
theorem truncate_minimum_spec (P : ℕ → Prop) (n : ℕ) (slot : Option ℕ)
    (correct : match slot with
      | none => ∀ k, ¬ P k
      | some q => P q ∧ ∀ k, P k → q ≤ k) :
    match truncateSlotMinimum n slot with
    | none => ∀ k ≤ n, ¬ P k
    | some q => q ≤ n ∧ P q ∧ ∀ k ≤ n, P k → q ≤ k := by
  cases slot with
  | none => exact fun k _ => correct k
  | some q =>
    change P q ∧ (∀ k, P k → q ≤ k) at correct
    by_cases h : q ≤ n
    · simpa [truncateSlotMinimum, h] using
        (show q ≤ n ∧ P q ∧ ∀ k ≤ n, P k → q ≤ k from
          ⟨h, correct.1, fun k _ hk => correct.2 k hk⟩)
    · simp only [truncateSlotMinimum, Option.bind_some, if_neg h]
      intro k hkn hk
      exact h (le_trans (correct.2 k hk) hkn)


/-- Restrict the returned order and its dependent witness to the input window. -/
def truncateWitness {Witness : ℕ → Type*} (n : ℕ)
    (result : Option (Sigma Witness)) : Option (Sigma Witness) :=
  result.bind (fun x => if x.1 ≤ n then some x else none)

theorem truncateWitness_some_iff {Witness : ℕ → Type*} (n : ℕ) (x y : Sigma Witness) :
    truncateWitness n (some x) = some y ↔ x.1 ≤ n ∧ x = y := by
  by_cases h : x.1 ≤ n <;> simp [truncateWitness, h]

theorem truncateWitness_order_commutes {Witness : ℕ → Type*} (n : ℕ) (s : Option (Sigma Witness)) :
    (truncateWitness n s).map Sigma.fst = truncateSlotMinimum n (s.map Sigma.fst) := by
  cases s with
  | none => rfl
  | some x => by_cases h : x.1 ≤ n <;> simp [truncateWitness, truncateSlotMinimum, h]

theorem truncateWitness_spec {Witness : ℕ → Type*} (P : ℕ → Prop) (good : ∀ q, Witness q → Prop)
    (n : ℕ) (s : Option (Sigma Witness))
    (correct : match s with
      | none => ∀ k, ¬ P k
      | some x => P x.1 ∧ good x.1 x.2 ∧ ∀ k, P k → x.1 ≤ k) :
    match truncateWitness n s with
    | none => ∀ k ≤ n, ¬ P k
    | some x => x.1 ≤ n ∧ P x.1 ∧ good x.1 x.2 ∧ ∀ k ≤ n, P k → x.1 ≤ k := by
  cases s with
  | none => exact fun k _ => correct k
  | some x =>
    by_cases h : x.1 ≤ n
    · simpa [truncateWitness, h] using
        (show x.1 ≤ n ∧ P x.1 ∧ good x.1 x.2 ∧ ∀ k ≤ n, P k → x.1 ≤ k from
          ⟨h, correct.1, correct.2.1, fun k _ => correct.2.2 k⟩)
    · simp only [truncateWitness, Option.bind_some, if_neg h]
      intro k hk hkP
      exact h ((correct.2.2 k hkP).trans hk)


open Matrix
open Module
open Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion
open Q1.Section06_Kronecker.Subsection03_RowSlotComplexity.RowSlotComplexity060302

/-- **06.03.04 Claim 5（矩阵层）**：指定阶 `q` 的补行存在性，
直接由 06.03.02 的 `accepts_iff_has_matrix` 给出。 -/
theorem claim5_exists_rows {K : Type*} [Field K] {p r₀ q n m : ℕ}
    (model : OrderConvention) (Cy : Matrix (Fin p) (Fin n) K)
    (L₀ : Matrix (Fin r₀) (Fin n) K) (M : Matrix (Fin n) (Fin m) K)
    (W : Submodule K (Fin m → K)) (hA : rowSpace (L₀ * M) ≤ W)
    (hW : W ≤ rowSpace M) (hY : rowSpace Cy ≤ (Matrix.vecMulLinear M).ker)
    (hq : r₀ ≤ q) :
    acceptsDimension model (L₀.rank = r₀) ((Matrix.fromRows Cy L₀).rank = p + r₀)
        r₀ (finrank K ↥(rowSpace (L₀ * M))) (finrank K ↥W)
        (finrank K ↥(Matrix.vecMulLinear M).ker) p q ↔
      ∃ R : Matrix (Fin (q - r₀)) (Fin n) K,
        rowSpace (Matrix.fromRows L₀ R * M) = W ∧ matrixRankGuard model Cy L₀ R := by
  have hq' : q = r₀ + (q - r₀) := by omega
  rw [hq']
  rw [Nat.add_sub_cancel_left]
  exact accepts_iff_has_matrix model Cy L₀ M W hA hW hY


open Q1.Section03_ParametricComplexity.Subsection00_FeasibleOrderLegacy.MinimalOrderTheorem

/-- 行见证满足原始两条秩条件。 -/
def SlotGood {K : Type*} [Field K] {p r0 r n : ℕ}
    (C : Matrix (Fin p) (Fin n) K) (A : Matrix (Fin n) (Fin n) K)
    (L0 : Matrix (Fin r0) (Fin n) K) (R : Matrix (Fin r) (Fin n) K) : Prop :=
  let L := Matrix.fromRows L0 R
  rawAlgebraic C (C * A) L (L * A) ∧ rawSpectral C (C * A) L (L * A)

/-- 经典的（非可计算）无界行槽求解器：存在可行自由行数时取 `qMin` 及其见证。 -/
noncomputable def unboundedSlotSolver {K : Type*} [Field K] {p r0 n : ℕ}
    (C : Matrix (Fin p) (Fin n) K) (A : Matrix (Fin n) (Fin n) K)
    (L0 : Matrix (Fin r0) (Fin n) K) :
    Option (Sigma (fun q => Matrix (Fin (q - r0)) (Fin n) K)) := by
  classical
  exact if h : ∃ r, DEC C A L0 r then
    some ⟨qMin C A L0 h, Classical.choose (qMin_attained C A L0 h)⟩
  else none

/-- 无界求解器的规格：无解时穷尽否定，有解时返回最小阶和满足原始条件的见证。 -/
theorem unboundedSlotSolver_spec {K : Type*} [Field K] {p r0 n : ℕ}
    (C : Matrix (Fin p) (Fin n) K) (A : Matrix (Fin n) (Fin n) K)
    (L0 : Matrix (Fin r0) (Fin n) K) :
    match unboundedSlotSolver C A L0 with
    | none => ∀ r, ¬ DEC C A L0 r
    | some x => DEC C A L0 (x.1 - r0) ∧
        SlotGood C A L0 (r := x.1 - r0) x.2 ∧
        ∀ r, DEC C A L0 r → x.1 ≤ r0 + r := by
  classical
  by_cases h : ∃ r, DEC C A L0 r
  · simp [unboundedSlotSolver, h]
    have hspec := Classical.choose_spec (qMin_attained C A L0 h)
    exact ⟨DEC_qMin C A L0 h, by simpa [SlotGood] using hspec, fun r hr =>
      qMin_le C A L0 h (q := r0 + r) (by omega) (by simpa using hr)⟩
  · simp [unboundedSlotSolver, h]
    intro r hr
    exact h ⟨r, hr⟩


/-- 可计算 FIND 的输入接口：按**新增行数** `r` 给出矩阵见证及正确性证明。 -/
structure SlotLifter {K : Type*} [Field K] {p r0 n : ℕ}
    (C : Matrix (Fin p) (Fin n) K) (A : Matrix (Fin n) (Fin n) K)
    (L0 : Matrix (Fin r0) (Fin n) K) where
  lifter : ∀ r : ℕ, Option (Matrix (Fin r) (Fin n) K)
  correct : ∀ r, match lifter r with
    | none => ¬ DEC C A L0 r
    | some R => DEC C A L0 r ∧ SlotGood C A L0 R

/-- 给定提升器时，FIND 在新增行数 `0..N` 内的可计算版本。 -/
def slotScanSolver {K : Type*} [Field K] {p r0 n : ℕ}
    {C : Matrix (Fin p) (Fin n) K} {A : Matrix (Fin n) (Fin n) K}
    {L0 : Matrix (Fin r0) (Fin n) K} (L : SlotLifter C A L0) (N : ℕ) :
    Option (Sigma (fun r => Matrix (Fin r) (Fin n) K)) :=
  scanSolver L.lifter N

/-- `slotScanSolver` 的规格：返回上界内的最小新增行数及见证，或穷尽否定。 -/
theorem slotScanSolver_spec {K : Type*} [Field K] {p r0 n : ℕ}
    {C : Matrix (Fin p) (Fin n) K} {G : Matrix (Fin n) (Fin n) K}
    {L0 : Matrix (Fin r0) (Fin n) K} (L : SlotLifter C G L0) (N : ℕ) :
    match slotScanSolver L N with
    | none => ∀ r ≤ N, ¬ DEC C G L0 r
    | some x => x.1 ≤ N ∧ DEC C G L0 x.1 ∧
        SlotGood C G L0 x.2 ∧ ∀ r < x.1, ¬ DEC C G L0 r := by
  classical
  have hs := scanSolver_spec L.lifter N
  cases hscan : scanSolver L.lifter N with
  | none =>
      rw [hscan] at hs
      simp only [slotScanSolver, hscan]
      intro r hr
      have hnone := hs r hr
      have hc := L.correct r
      rw [hnone] at hc
      exact hc
  | some x =>
      rw [hscan] at hs
      simp only [slotScanSolver, hscan]
      have hx := L.correct x.1
      rw [hs.2.1] at hx
      refine ⟨hs.1, hx.1, hx.2, ?_⟩
      intro r hr
      have hnone := hs.2.2 r hr
      have hc := L.correct r
      rw [hnone] at hc
      exact hc


/-- 用经典选择得到的 `SlotLifter`：证明接口非空，但仍是不可计算的。 -/
noncomputable def classicalSlotLifter {K : Type*} [Field K] {p r0 n : ℕ}
    (C : Matrix (Fin p) (Fin n) K) (A : Matrix (Fin n) (Fin n) K)
    (L0 : Matrix (Fin r0) (Fin n) K) : SlotLifter C A L0 := by
  classical
  refine ⟨?_, ?_⟩
  · intro r
    exact if h : DEC C A L0 r then some (Classical.choose h) else none
  · intro r
    dsimp
    by_cases h : DEC C A L0 r
    · simp [h]
      exact by simpa [SlotGood] using Classical.choose_spec h
    · simp [h]


/-- `classicalSlotLifter` 版的扫描规格。 -/
theorem classicalSlotScan_spec {K : Type*} [Field K] {p r0 n : ℕ}
    (C : Matrix (Fin p) (Fin n) K) (A : Matrix (Fin n) (Fin n) K)
    (L0 : Matrix (Fin r0) (Fin n) K) (N : ℕ) :
    match slotScanSolver (classicalSlotLifter C A L0) N with
    | none => ∀ r ≤ N, ¬ DEC C A L0 r
    | some x => x.1 ≤ N ∧ DEC C A L0 x.1 ∧
        SlotGood C A L0 x.2 ∧ ∀ r < x.1, ¬ DEC C A L0 r :=
  slotScanSolver_spec (classicalSlotLifter C A L0) N


/-- `slotScanSolver` 返回 `none` 当且仅当新增行数 `0..N` 内没有见证。 -/
theorem slotScanSolver_eq_none_iff {K : Type*} [Field K] {p r0 n : ℕ}
    {C : Matrix (Fin p) (Fin n) K} {A : Matrix (Fin n) (Fin n) K}
    {L0 : Matrix (Fin r0) (Fin n) K} (L : SlotLifter C A L0) (N : ℕ) :
    slotScanSolver L N = none ↔ ∀ r ≤ N, L.lifter r = none := by
  simpa [slotScanSolver] using scanSolver_eq_none_iff L.lifter N



/-- 非依赖的候选表示：固定最大行数 `N`，候选记录行数与截断矩阵。
用于避免 `Sigma (fun r => Matrix (Fin r) ...)` 的依赖 cast。 -/
structure SlotCandidate (N n : ℕ) (K : Type*) where
  rows : ℕ
  matrix : Matrix (Fin N) (Fin n) K
  le_rows : rows ≤ N


/-- 从候选 `c` 取出其 `rows` 行，并按 `c.rows = r` 重新索引到 `Fin r`。 -/
def candidateAt {n N : ℕ} {K : Type*} (c : SlotCandidate N n K) (r : ℕ)
    (h : c.rows = r) : Matrix (Fin r) (Fin n) K :=
  c.matrix.submatrix (Fin.castLE (h ▸ c.le_rows)) id

/-- 按列表顺序找第一个 `rows = r` 的候选，返回其 `r` 行矩阵。 -/
def listLifterAux {n N : ℕ} {K : Type*} :
    List (SlotCandidate N n K) → ∀ r : ℕ, Option (Matrix (Fin r) (Fin n) K)
  | [], _ => none
  | c :: cs, r =>
      if h : c.rows = r then some (candidateAt c r h) else listLifterAux cs r

/-- `listLifterAux` 的规格：`none` 时列表中没有该行数，`some` 时给出命中候选。 -/
theorem listLifterAux_spec {n N : ℕ} {K : Type*} (cs : List (SlotCandidate N n K))
    (r : ℕ) :
    match listLifterAux cs r with
    | none => ∀ c ∈ cs, c.rows ≠ r
    | some M => ∃ c ∈ cs, ∃ h : c.rows = r, M = candidateAt c r h := by
  induction cs with
  | nil => simp [listLifterAux]
  | cons c cs ih =>
      by_cases h : c.rows = r
      · simp [listLifterAux, h]
      · simp only [listLifterAux, h, dite_false]
        cases hcs : listLifterAux cs r with
        | none =>
            have ih' : ∀ c' ∈ cs, c'.rows ≠ r := by simpa [hcs] using ih
            intro c' hc'
            rcases List.mem_cons.mp hc' with rfl | hc'
            · exact h
            · exact ih' c' hc'
        | some M =>
            have ih' : ∃ c' ∈ cs, ∃ h' : c'.rows = r, M = candidateAt c' r h' := by
              simpa [hcs] using ih
            obtain ⟨c', hc', h', hM⟩ := ih'
            exact ⟨c', List.mem_cons_of_mem _ hc', h', hM⟩

/-- 由穷尽候选列表构造可计算 `SlotLifter`。 -/
def listSlotLifter {K : Type*} [Field K] {p r0 n N : ℕ}
    (C : Matrix (Fin p) (Fin n) K) (A : Matrix (Fin n) (Fin n) K)
    (L0 : Matrix (Fin r0) (Fin n) K)
    (candidates : List (SlotCandidate N n K))
    (sound : ∀ c ∈ candidates,
      DEC C A L0 c.rows ∧
        SlotGood C A L0 (c.matrix.submatrix (Fin.castLE c.le_rows) id))
    (complete : ∀ r, DEC C A L0 r → ∃ c ∈ candidates, c.rows = r) :
    SlotLifter C A L0 where
  lifter r := listLifterAux candidates r
  correct r := by
    have hs := listLifterAux_spec candidates r
    cases h : listLifterAux candidates r with
    | none =>
        rw [h] at hs
        intro hr
        obtain ⟨c, hc, hcr⟩ := complete r hr
        exact hs c hc hcr
    | some M =>
        rw [h] at hs
        obtain ⟨c, hc, hcr, hM⟩ := hs
        have hsound := sound c hc
        subst r
        refine ⟨?_, ?_⟩
        · simpa using hsound.1
        · rw [hM]
          simpa [candidateAt] using hsound.2


/-- 把恰好 `r` 行的矩阵包装成 `SlotCandidate r n K`。 -/
def SlotCandidate.ofMatrix {n r : ℕ} {K : Type*} (M : Matrix (Fin r) (Fin n) K) :
    SlotCandidate r n K :=
  ⟨r, M, le_rfl⟩

/-- `ofMatrix` 的 `candidateAt` 就是原矩阵。 -/
@[simp] theorem candidateAt_ofMatrix {n r : ℕ} {K : Type*}
    (M : Matrix (Fin r) (Fin n) K) :
    candidateAt (SlotCandidate.ofMatrix M) r rfl = M := rfl


/-- 由长度恰为 `r` 的行向量列表构造候选。 -/
def SlotCandidate.ofRowList {n r : ℕ} {K : Type*} (rows : List (Fin n → K))
    (h : rows.length = r) : SlotCandidate r n K :=
  SlotCandidate.ofMatrix (fun i j => (rows.get (Fin.cast h.symm i)) j)

/-- `ofRowList` 的行数就是列表长度。 -/
@[simp] theorem SlotCandidate.ofRowList_rows {n r : ℕ} {K : Type*}
    (rows : List (Fin n → K)) (h : rows.length = r) :
    (SlotCandidate.ofRowList rows h).rows = r := rfl


/-- 把扫描器输出的行向量列表直接包装成候选（行数等于列表长度）。 -/
def candidateOfRows {n : ℕ} (rows : List (Fin n → ℚ)) :
    SlotCandidate rows.length n ℚ :=
  SlotCandidate.ofRowList rows rfl

@[simp] theorem candidateOfRows_rows {n : ℕ} (rows : List (Fin n → ℚ)) :
    (candidateOfRows rows).rows = rows.length := rfl


/-- ofRowList 的矩阵条目就是列表中对应行的条目。 -/
@[simp] theorem SlotCandidate.ofRowList_matrix {n r : ℕ} {K : Type*}
    (rows : List (Fin n → K)) (h : rows.length = r) (i : Fin r) (j : Fin n) :
    (SlotCandidate.ofRowList rows h).matrix i j =
      (rows.get (Fin.cast h.symm i)) j := rfl


/-- 把长度不超过 `N` 的行列表补零成 `SlotCandidate N n K`。 -/
def SlotCandidate.ofRowListLe {n N : ℕ} {K : Type*} [Zero K] (rows : List (Fin n → K))
    (h : rows.length ≤ N) : SlotCandidate N n K where
  rows := rows.length
  matrix i j := if hi : i.val < rows.length then rows.get ⟨i.val, hi⟩ j else 0
  le_rows := h

@[simp] theorem SlotCandidate.ofRowListLe_rows {n N : ℕ} {K : Type*} [Zero K]
    (rows : List (Fin n → K)) (h : rows.length ≤ N) :
    (SlotCandidate.ofRowListLe rows h).rows = rows.length := rfl

@[simp] theorem SlotCandidate.ofRowListLe_matrix {n N : ℕ} {K : Type*} [Zero K]
    (rows : List (Fin n → K)) (h : rows.length ≤ N) (i : Fin N) (j : Fin n) :
    (SlotCandidate.ofRowListLe rows h).matrix i j =
      if hi : i.val < rows.length then rows.get ⟨i.val, hi⟩ j else 0 := rfl


/-- slotScanSolver 返回 some x 的精确刻画。 -/
theorem slotScanSolver_eq_some_iff {K : Type*} [Field K] {p r0 n : ℕ}
    {C : Matrix (Fin p) (Fin n) K} {A : Matrix (Fin n) (Fin n) K}
    {L0 : Matrix (Fin r0) (Fin n) K} (L : SlotLifter C A L0) (N : ℕ)
    (x : Sigma (fun r => Matrix (Fin r) (Fin n) K)) :
    slotScanSolver L N = some x ↔
      x.1 ≤ N ∧ L.lifter x.1 = some x.2 ∧ ∀ q < x.1, L.lifter q = none := by
  simpa [slotScanSolver] using scanSolver_eq_some_iff L.lifter N x

end Q1.Section06_Kronecker.Subsection03_RowSlotComplexity.RowSlotComplexity060304
