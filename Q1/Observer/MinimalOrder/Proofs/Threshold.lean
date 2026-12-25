import Architect
import Q1.Observer.MinimalOrder.Statements
import Q1.Observer.Model.Internal.Feasibility
import Q1.Observer.Search.Proofs.Monotonicity

/-!
# 02.04.01 §3.4 最小阶阈值

把 `Feasible D (r₀+r)` 翻译成首个可行行数的比较：
`firstFeasible D h ≤ r₀+r ↔ firstFeasible D h - r₀ ≤ r`。
非空时用 `qMin = firstFeasible`；空集时 `tMin = ⊤`，不等式不可能成立。
-/

namespace Q1.Observer.MinimalOrder

open Q1.Observer.Model
open Q1.Observer.Subspace

/-- 02.04.01 §3.4：最小阶阈值定理（总行数形式）。 -/
@[blueprint "minimal.threshold"
  (title := /-- 02.04.01 §3.4 最小阶阈值定理 -/)
  (statement := /-- 存在可行设计时 $t_{\min}$ 有限，且对每个 $r\ge0$，$\mathrm{DEC}(r_0+r)$ 等价于 $t_{\min}\le r$；不存在可行设计时两边均不成立。 -/)
  (proof := /-- 可行时把 qMin 写成首个可行行数 q₀：q₀≤r₀+r ↔ q₀-r₀≤r；反向由首个可行行数沿饱和性扩展。无可行设计时 tMin=⊤，不等式为假。 -/)
  (hasProof := true) (latexEnv := "theorem")]
theorem qMin_threshold {n p r0 : ℕ} (D : SystemData n p r0) (r : ℕ) :
    Feasible D (r0 + r) ↔ tMin D ≤ (r : WithTop ℕ) := by
  classical
  constructor
  · intro hf
    let hT : ∃ q, Feasible D q := ⟨r0 + r, hf⟩
    have hqmin : qMin D = (firstFeasible D hT : WithTop ℕ) := qMin_eq_find D hT
    have hfirstFeas := feasible_firstFeasible D hT
    have hfirst_le : firstFeasible D hT ≤ r0 + r := by
      simpa [firstFeasible] using Nat.find_min' hT hf
    have hval : minFreeRows D =
        ((firstFeasible D hT - r0 : ℕ) : WithTop ℕ) := by
      unfold minFreeRows
      rw [hqmin]
      exact (WithTop.coe_sub (a := firstFeasible D hT) (b := r0)).symm
    rw [show tMin D = minFreeRows D from rfl, hval]
    exact_mod_cast (show firstFeasible D hT - r0 ≤ r by omega)
  · intro hmin
    have hT : ∃ q, Feasible D q := by
      by_contra hT
      have htop : qMin D = ⊤ := (qMin_eq_top_iff D).mpr hT
      have : minFreeRows D = ⊤ := by simp [minFreeRows, htop]
      rw [show tMin D = minFreeRows D from rfl, this] at hmin
      simp at hmin
    let q0 := firstFeasible D hT
    have hFeas : Feasible D q0 := feasible_firstFeasible D hT
    have hqmin : qMin D = (q0 : WithTop ℕ) := qMin_eq_find D hT
    have hval : minFreeRows D = ((q0 - r0 : ℕ) : WithTop ℕ) := by
      unfold minFreeRows
      rw [hqmin]
      exact (WithTop.coe_sub (a := q0) (b := r0)).symm
    rw [show tMin D = minFreeRows D from rfl, hval] at hmin
    have hsub : q0 - r0 ≤ r := by exact_mod_cast hmin
    have hle : q0 ≤ r0 + r := by omega
    exact Q1.Observer.Search.DEC_saturation D hFeas.1 hFeas hle

example : qMin_threshold_statement := @qMin_threshold

end Q1.Observer.MinimalOrder
