import Mathlib

/-! 06.03.04 的可计算扫描骨架：在给定上界内按升序寻找第一个见证。 -/

namespace Q1.Section04_KroneckerDynamicProgramming.Subsection04_DynamicProgrammingAndRowSlot.RowSlotMainTheorem

universe u

/-- 在 `0..N` 内按升序扫描 `lifter`，返回第一个见证。 -/
def scanSolver {Witness : ℕ → Type u} (lifter : ∀ q, Option (Witness q)) : ℕ → Option (Sigma Witness)
  | 0 => (lifter 0).map (fun w => ⟨0, w⟩)
  | N + 1 =>
      match scanSolver lifter N with
      | some x => some x
      | none => (lifter (N + 1)).map (fun w => ⟨N + 1, w⟩)

/-- 扫描器只返回 `lifter` 的见证，并且返回的是最小阶。 -/
theorem scanSolver_spec {Witness : ℕ → Type u} (lifter : ∀ q, Option (Witness q)) (N : ℕ) :
    match scanSolver lifter N with
    | none => ∀ q ≤ N, lifter q = none
    | some x => x.1 ≤ N ∧ lifter x.1 = some x.2 ∧ ∀ q < x.1, lifter q = none := by
  induction N with
  | zero =>
      cases h : lifter 0 with
      | none => simp [scanSolver, h]
      | some w => simp [scanSolver, h]
  | succ N ih =>
      cases hs : scanSolver lifter N with
      | some x =>
          rw [hs] at ih
          simp only [scanSolver, hs]
          exact ⟨by omega, ih.2.1, ih.2.2⟩
      | none =>
          rw [hs] at ih
          cases h : lifter (N + 1) with
          | none =>
              simp only [scanSolver, hs, h, Option.map_none]
              intro q hq
              by_cases hqN : q ≤ N
              · exact ih q hqN
              · have hq' : q = N + 1 := by omega
                rw [hq']
                exact h
          | some w =>
              simp only [scanSolver, hs, h, Option.map_some]
              exact ⟨by omega, trivial, fun q hq => ih q (by omega)⟩


theorem scanSolver_spec_P {Witness : ℕ → Type u} (lifter : ∀ q, Option (Witness q))
    (P : ℕ → Prop)
    (h : ∀ q, match lifter q with
      | none => ¬ P q
      | some _ => P q) (N : ℕ) :
    match scanSolver lifter N with
    | none => ∀ q ≤ N, ¬ P q
    | some x => x.1 ≤ N ∧ P x.1 ∧ ∀ q < x.1, ¬ P q := by
  have hs := scanSolver_spec lifter N
  cases hscan : scanSolver lifter N with
  | none =>
      rw [hscan] at hs
      intro q hq
      have hnone := hs q hq
      have hqP := h q
      rw [hnone] at hqP
      exact hqP
  | some x =>
      rw [hscan] at hs
      refine ⟨hs.1, ?_, ?_⟩
      · have hx := h x.1
        rw [hs.2.1] at hx
        exact hx
      · intro q hq
        have hnone := hs.2.2 q hq
        have hqP := h q
        rw [hnone] at hqP
        exact hqP


theorem scanSolver_eq_none_iff {Witness : ℕ → Type u} (lifter : ∀ q, Option (Witness q)) (N : ℕ) :
    scanSolver lifter N = none ↔ ∀ q ≤ N, lifter q = none := by
  constructor
  · intro h q hq
    have hs := scanSolver_spec lifter N
    rw [h] at hs
    exact hs q hq
  · intro h
    induction N with
    | zero => simpa [scanSolver] using h 0 le_rfl
    | succ N ih =>
        have hN : scanSolver lifter N = none := ih (fun q hq => h q (by omega))
        simp [scanSolver, hN, h (N + 1) le_rfl]


/-- `scanSolver` 返回 `some x` 的精确刻画。 -/
theorem scanSolver_eq_some_iff {Witness : ℕ → Type u} (lifter : ∀ q, Option (Witness q))
    (N : ℕ) (x : Sigma Witness) :
    scanSolver lifter N = some x ↔
      x.1 ≤ N ∧ lifter x.1 = some x.2 ∧ ∀ q < x.1, lifter q = none := by
  constructor
  · intro h
    have hs := scanSolver_spec lifter N
    rwa [h] at hs
  · rintro ⟨hxN, hxl, hxmin⟩
    cases h : scanSolver lifter N with
    | none =>
        have hs := scanSolver_spec lifter N
        rw [h] at hs
        have hnone := hs x.1 hxN
        rw [hxl] at hnone
        cases hnone
    | some y =>
        have hs := scanSolver_spec lifter N
        rw [h] at hs
        rcases hs with ⟨hyN, hyl, hymin⟩
        have hfst : x.1 = y.1 := by
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
          · have hnone := hymin x.1 hlt
            rw [hxl] at hnone
            cases hnone
          · have hnone := hxmin y.1 hlt
            rw [hyl] at hnone
            cases hnone
        cases x with
        | mk rx mx =>
        cases y with
        | mk ry my =>
        dsimp at hfst
        subst ry
        dsimp at hxl hyl
        have hm : mx = my := by
          have := hxl.symm.trans hyl
          exact Option.some.inj this
        subst hm
        rfl

end Q1.Section04_KroneckerDynamicProgramming.Subsection04_DynamicProgrammingAndRowSlot.RowSlotMainTheorem
