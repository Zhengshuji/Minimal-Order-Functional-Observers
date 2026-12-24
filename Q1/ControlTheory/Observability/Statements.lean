import Q1.ControlTheory.Observability.Definitions

namespace Q1.ControlTheory.Observability

/-- 任意域上，前 n 层已包含下一层。 -/
abbrev obsStage_stable_statement : Prop :=
  ∀ {K : Type*} [Field K] {n p : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (C : Matrix (Fin p) (Fin n) K), obsStage A C n = obsStage A C (n + 1)

/-- 可观测行空间在右乘系统矩阵下封闭。 -/
abbrev observableRowSpace_invariant_statement : Prop :=
  ∀ {K : Type*} [Field K] {n p : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (C : Matrix (Fin p) (Fin n) K),
    (observableRowSpace A C).map (Matrix.vecMulLinear A) ≤ observableRowSpace A C

end Q1.ControlTheory.Observability
