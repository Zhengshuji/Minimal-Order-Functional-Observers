import Mathlib

/-! 05.01.03 的证明起点。剩余步骤见同目录 TODO_LEAN.md。 -/

namespace Q1.Section05_FibreGeometry.Subsection01_FibreStructure.OneSidedTest050103

theorem accept_sound {C T K : Type*} [Zero K] (D : C → T → K) (bad : Prop)
    (vanishes : bad → ∀ c t, D c t = 0) {c t} (accept : D c t ≠ 0) : ¬bad :=
  fun h => accept (vanishes h c t)

end Q1.Section05_FibreGeometry.Subsection01_FibreStructure.OneSidedTest050103
