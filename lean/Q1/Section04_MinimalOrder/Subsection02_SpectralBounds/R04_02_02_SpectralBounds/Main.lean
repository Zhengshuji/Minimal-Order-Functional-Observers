import Mathlib

/-! 04.02.02 的证明起点。剩余步骤见同目录 TODO_LEAN.md。 -/

namespace Q1.Section04_MinimalOrder.Subsection02_SpectralBounds.SpectralBounds040202

def graphWithInput {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : E →ₗ[ℝ] E) (b : E) : Set (E × E) :=
  {p | ∃ α : ℝ, p.2 = G p.1 + α • b}

end Q1.Section04_MinimalOrder.Subsection02_SpectralBounds.SpectralBounds040202
