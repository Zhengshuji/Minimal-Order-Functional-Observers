import Q1.Complexity.Machine.Definitions
namespace Q1.Complexity.Machine
open Computability
theorem polySizeMap_id {α : Type*} (size : α → ℕ) :
    PolySizeMap size size id := by
  refine ⟨1, 1, by decide, ?_⟩
  intro x
  simp

@[simp] theorem tmPolyMap_id_time {α αΓ : Type} [Fintype αΓ] (encode : α → List αΓ) :
    (tmPolyMap_id encode).time = 1 := rfl

@[simp] theorem tmPolyMap_id_tm {α αΓ : Type} [Fintype αΓ] (encode : α → List αΓ) :
    (tmPolyMap_id encode).tm = Turing.idComputer αΓ := rfl

/-- 恒等映射在任意编码下都是多项式时间可计算的。 -/
theorem isTMPolyMap_id {α αΓ : Type} [Fintype αΓ] (encode : α → List αΓ) :
    IsTMPolyMap encode encode id :=
  ⟨Turing.idComputableInPolyTime encode⟩

end Q1.Complexity.Machine
