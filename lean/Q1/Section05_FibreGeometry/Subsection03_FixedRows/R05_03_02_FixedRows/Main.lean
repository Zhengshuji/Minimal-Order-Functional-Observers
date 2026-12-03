import Mathlib

/-! 05.03.02 的证明起点。剩余步骤见同目录 TODO_LEAN.md。 -/

namespace Q1.Section05_FibreGeometry.Subsection03_FixedRows.FixedRows050302

def fixedIncidence {m d : ℕ} (P : ℂ → Matrix (Fin m) (Fin d) ℂ) :
    Set (ℂ × (Fin d → ℂ)) := {p | p.2 ≠ 0 ∧ (P p.1).mulVec p.2 = 0}

end Q1.Section05_FibreGeometry.Subsection03_FixedRows.FixedRows050302
