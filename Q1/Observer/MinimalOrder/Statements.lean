import Q1.Observer.MinimalOrder.Definitions

/-!
# 02.04.01 最小阶阈值与结构上界：独立陈述
-/

namespace Q1.Observer.MinimalOrder

open Matrix Module
open Q1.LinearAlgebra.RowCore

/-- 02.04.01 §3.4：最小阶阈值定理（总行数形式）。 -/
abbrev qMin_threshold_statement : Prop :=
  ∀ {n p r0 : ℕ} (D : Q1.Observer.Model.SystemData n p r0) (r : ℕ),
    Q1.Observer.Model.Feasible D (r0 + r) ↔ tMin D ≤ (r : WithTop ℕ)

/-- 02.04.01 §3.2：结构上界 `t_min ≤ 2ℓ`，其中 `ℓ = dim row(A N)`。 -/
abbrev tMin_le_two_ell_statement : Prop :=
  ∀ {n p r0 k : ℕ} (D : Q1.Observer.Model.SystemData n p r0)
    (N : Matrix (Fin n) (Fin k) ℝ)
    (hN : N.mulVecLin.range = (Matrix.fromRows (D.C * D.A) D.C).mulVecLin.ker)
    (h : ∃ q, Q1.Observer.Model.Feasible D q),
    tMin D ≤
      ((2 * Module.finrank ℝ ↥(rowSpace (D.A * N)) : ℕ) : WithTop ℕ)

/-- 02.04.01 §3.3：`q₀ = r₀ + 2ℓ` 处的饱和性。 -/
abbrev DEC_saturation_slot_two_ell_statement : Prop :=
  ∀ {n p r0 k : ℕ}
    (D : Q1.Observer.Model.SystemData n p r0)
    (N : Matrix (Fin n) (Fin k) ℝ)
    (hN : N.mulVecLin.range = (Matrix.fromRows (D.C * D.A) D.C).mulVecLin.ker)
    {q : ℕ} (hq : r0 + 2 * Module.finrank ℝ ↥(rowSpace (D.A * N)) ≤ q),
    Q1.Observer.Model.Feasible D (r0 + 2 * Module.finrank ℝ ↥(rowSpace (D.A * N))) ↔
      Q1.Observer.Model.Feasible D q

/-- 02.04.01 §3.3：`q₀ = r₀ + m` 处的饱和性。 -/
abbrev DEC_saturation_slot_targetDim_statement : Prop :=
  ∀ {n p r0 k : ℕ}
    (D : Q1.Observer.Model.SystemData n p r0)
    (N : Matrix (Fin n) (Fin k) ℝ)
    (hN : N.mulVecLin.range = (Matrix.fromRows (D.C * D.A) D.C).mulVecLin.ker)
    (h : ∃ q, Q1.Observer.Model.Feasible D q) {q : ℕ}
    (hq : r0 + targetRelativeDimNat D N h ≤ q),
    Q1.Observer.Model.Feasible D (r0 + targetRelativeDimNat D N h) ↔
      Q1.Observer.Model.Feasible D q

end Q1.Observer.MinimalOrder
