import Mathlib

/-! 05.01.03 的证明起点。剩余步骤见同目录 TODO_LEAN.md。 -/

namespace Q1.Section05_FibreGeometry.Subsection01_FibreStructure.OneSidedTest050103

theorem accept_sound {C T K : Type*} [Zero K] (D : C → T → K) (bad : Prop)
    (vanishes : bad → ∀ c t, D c t = 0) {c t} (accept : D c t ≠ 0) : ¬bad :=
  fun h => accept (vanishes h c t)


/-- 公共根 ⇒ 固定尺寸 resultant 为零。`m = n = 0` 时 resultant 为 1，故需非零尺寸条件。 -/
theorem resultant_eq_zero_of_common_root {K : Type*} [Field K]
    (f g : Polynomial K) (m n : ℕ)
    (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n)
    (h : m ≠ 0 ∨ n ≠ 0) (a : K)
    (ha : f.eval a = 0) (hb : g.eval a = 0) :
    f.resultant g m n = 0 := by
  obtain ⟨p, q, _, _, he⟩ :=
    Polynomial.exists_mul_add_mul_eq_C_resultant f g hf hg h
  simpa [ha, hb] using (congrArg (Polynomial.eval a) he).symm

end Q1.Section05_FibreGeometry.Subsection01_FibreStructure.OneSidedTest050103
