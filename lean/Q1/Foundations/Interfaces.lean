import Architect
import Q1.Observer.Lifting.Definitions
import Q1.Algorithm.BinarySearch.Definitions

namespace Q1.Foundations
open Q1.Observer.Model Q1.Observer.Variants Q1.Observer.Optimization
open Q1.Observer.Lifting Q1.Algorithm.BinarySearch

/-- 先排除空区间。直接截断负上界会把空区间变成 [0,0]。 -/
@[blueprint "def.integerSearch"
  (title := /-- 01.02.03 §3.5 整数窗口 -/)
  (statement := /-- 先排除 $b<a$，否则把两个整数端点截断至自然数后搜索。 -/)
  (hasProof := false) (latexEnv := "definition")]
def integerSearch (accept : ℕ → Bool) (a b : ℤ) : Option ℕ × ℕ :=
  if b < a then (none, 0) else binarySearchMINDEC accept a.toNat b.toNat

abbrev integerSearch_correct_statement : Prop :=
  ∀ {n p r0 : ℕ} (D : SystemData n p r0) (accept : ℕ → Bool)
    (a b : ℤ), (r0 : ℤ) ≤ a → (∀ q, accept q = true ↔ DEC D q) →
    let out := integerSearch accept a b
    (out.1 = none ↔ ¬ ∃ q : ℕ, a ≤ (q : ℤ) ∧ (q : ℤ) ≤ b ∧ DEC D q) ∧
    (∀ m, out.1 = some m → a ≤ (m : ℤ) ∧ (m : ℤ) ≤ b ∧ DEC D m ∧
      ∀ q : ℕ, a ≤ (q : ℤ) → q < m → ¬ DEC D q) ∧
    out.2 ≤ Nat.clog 2 (b - a + 1).toNat + 1

abbrev freeMinimum_statement : Prop :=
  ∀ {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ),
    qMin (fullFreeData A C) = 0 ∧ MINDEC_mu .full (fullFreeData A C) = 0

abbrev fullRankExtension_statement : Prop :=
  ∀ {n p r0 : ℕ} (D : SystemData n p r0), 1 ≤ n → functionalObservable D →
    D.L0.rank = r0 → Feasible D (observableDim D.A D.C)

/-- some 保存总行数和相应维度的实矩阵，none 表示无解。 -/
abbrev Answer (n r0 : ℕ) := Option (Σ q : ℕ, Matrix (Fin (q - r0)) (Fin n) ℝ)

@[blueprint "def.CorrectAnswer"
  (title := /-- 01.03.03 §3.4 输出关系 -/)
  (statement := /-- 失败要求最优值为顶且处处无解，成功要求返回有效的 $(q,R)$ 且最优值为 $q$。 -/)
  (hasProof := false) (latexEnv := "definition")]
def CorrectAnswer {n r0 : ℕ} (opt : WithTop ℕ)
    (valid : ∀ q : ℕ, Matrix (Fin (q - r0)) (Fin n) ℝ → Prop) : Answer n r0 → Prop
  | none => opt = ⊤ ∧ ∀ q R, ¬ valid q R
  | some ⟨q, R⟩ => opt = (q : WithTop ℕ) ∧ valid q R

abbrev slotAnswer_statement : Prop :=
  ∀ {n p r0 : ℕ} (D : SystemData n p r0), D.L0.rank = r0 →
    ∃ out : Answer n r0, CorrectAnswer (OPT D) (ValidRowBlock D) out ∧
      ∀ q R, out = some ⟨q, R⟩ → FIND_min D q R

abbrev modelAnswer_statement : Prop :=
  ∀ {n p r0 : ℕ} (μ : Mod) (D : SystemData n p r0), D.L0.rank = r0 →
    ∃ out : Answer n r0, CorrectAnswer (OPT_mu μ D) (fun q R => R ∈ ModelFIND μ D q) out ∧
      ∀ q R, out = some ⟨q, R⟩ → FIND_min_mu μ D q R

end Q1.Foundations
