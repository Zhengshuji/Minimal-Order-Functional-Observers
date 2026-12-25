import Architect
import Q1.Observer.MinimalOrder.Statements
import Q1.Observer.MinimalOrder.Proofs.Threshold
import Q1.Observer.MinimalOrder.Proofs.UpperBound

/-!
# 02.04.01 §3.3 饱和阈值（`2ℓ` 版本）

由 `qMin_threshold`，总行数阈值等价于 `tMin ≤ 自由行数`。
若可行，`tMin ≤ 2ℓ`；若不可行，`tMin = ⊤`，两边同时为假。
-/

namespace Q1.Observer.MinimalOrder

open Matrix Module
open Q1.LinearAlgebra.RowCore
open Q1.Observer.Model
open Q1.Observer.Subspace

/-- 02.04.01 §3.3：`q₀ = r₀ + 2ℓ` 处的饱和性。 -/
@[blueprint "minimal.saturationTwoEll"
  (title := /-- 02.04.01 §3.3 饱和阈值（2ℓ） -/)
  (statement := /-- 若 $N$ 的列张成 $\ker[CA;C]$ 且 $q\ge r_0+2\ell$，则 $\mathrm{DEC}(r_0+2\ell)\iff\mathrm{DEC}(q)$，其中 $\ell=\dim\operatorname{row}(AN)$。 -/)
  (proof := /-- 由 §3.4 阈值定理，两边都等价于 tMin ≤ 自由行数。可行时结构上界给 tMin ≤ 2ℓ ≤ q-r₀；不可行时 tMin = ⊤，两边均为假。 -/)
  (hasProof := true) (latexEnv := "claim")]
theorem DEC_saturation_slot_two_ell {n p r0 k : ℕ}
    (D : SystemData n p r0) (N : Matrix (Fin n) (Fin k) ℝ)
    (hN : N.mulVecLin.range = (Matrix.fromRows (D.C * D.A) D.C).mulVecLin.ker)
    {q : ℕ} (hq : r0 + 2 * Module.finrank ℝ ↥(rowSpace (D.A * N)) ≤ q) :
    Feasible D (r0 + 2 * Module.finrank ℝ ↥(rowSpace (D.A * N))) ↔
      Feasible D q := by
  classical
  let ell := Module.finrank ℝ ↥(rowSpace (D.A * N))
  have hleft : Feasible D (r0 + 2 * ell) ↔
      tMin D ≤ ((2 * ell : ℕ) : WithTop ℕ) :=
    qMin_threshold D (2 * ell)
  have hright : Feasible D q ↔ tMin D ≤ ((q - r0 : ℕ) : WithTop ℕ) := by
    have hqeq : r0 + (q - r0) = q := by omega
    have h := qMin_threshold D (q - r0)
    simpa [hqeq] using h
  by_cases hT : ∃ r, Feasible D r
  · rw [hleft, hright]
    have hle : tMin D ≤ ((2 * ell : ℕ) : WithTop ℕ) := by
      simpa [ell] using tMin_le_two_ell D N hN hT
    have hle' : 2 * ell ≤ q - r0 := by
      dsimp [ell] at hq ⊢
      omega
    have hle'' : tMin D ≤ ((q - r0 : ℕ) : WithTop ℕ) :=
      hle.trans (by exact_mod_cast hle')
    exact ⟨fun _ => hle'', fun _ => hle⟩
  · constructor
    · intro h
      exact False.elim (hT ⟨r0 + 2 * Module.finrank ℝ ↥(rowSpace (D.A * N)), h⟩)
    · intro h
      exact False.elim (hT ⟨q, h⟩)

example : DEC_saturation_slot_two_ell_statement := @DEC_saturation_slot_two_ell

end Q1.Observer.MinimalOrder
