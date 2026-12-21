import Mathlib.Computability.TuringMachine.Computable

/-!
`Q1/Tools/Complexity/PolynomialTime.lean`

本项目通用的复杂度接口：多项式界、多项式规模的映射，以及 Mathlib 图灵机模型下的
多项式时间可计算性。这里只定义通用的谓词/证书接口，不把任意的 Lean 函数包装成
“零成本算法”；具体算法的正确性与时间界必须在各自的 Result 中证明。
-/

namespace Q1.Tools.Complexity

open Computability

/-- 把实例编码和解编码拼成恢复函数的输入编码。 -/
def packEncoding {I : Type} {C : I → Type} (encI : I → List Γ')
    (encC : ∀ I, C I → List Γ') : (Σ I, C I) → List Γ' :=
  fun p => encI p.1 ++ [Γ'.ket] ++ encC p.1 p.2

/-- 时间/规模函数的多项式上界。 -/
def PolyBound (T : ℕ → ℕ) : Prop :=
  ∃ C d : ℕ, 0 < C ∧ ∀ n : ℕ, T n ≤ C * (n + 1) ^ d

/-- 在给定输入、输出规模函数下，映射的输出规模具有多项式上界。

注意：这只是“多项式输出规模”，不等同于“多项式时间可计算”；后者见 `IsTMPolyMap`。 -/
def PolySizeMap {α β : Type*} (sizeα : α → ℕ) (sizeβ : β → ℕ) (f : α → β) : Prop :=
  ∃ C d : ℕ, 0 < C ∧ ∀ x : α, sizeβ (f x) ≤ C * (sizeα x + 1) ^ d

theorem polySizeMap_id {α : Type*} (size : α → ℕ) :
    PolySizeMap size size id := by
  refine ⟨1, 1, by decide, ?_⟩
  intro x
  simp

/-- Mathlib 中带编码的多项式时间图灵机证书（编码字母表可以是任意有限类型）。 -/
abbrev TMPolyMap {α β αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ]
    (encodeα : α → List αΓ) (encodeβ : β → List βΓ) (f : α → β) :=
  Turing.TM2ComputableInPolyTime encodeα encodeβ f

/-- “存在一个多项式时间图灵机计算该映射”。 -/
def IsTMPolyMap {α β αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ]
    (encodeα : α → List αΓ) (encodeβ : β → List βΓ) (f : α → β) : Prop :=
  Nonempty (TMPolyMap encodeα encodeβ f)

/-- 恒等映射（写成 `fun x => x`）的证书。 -/
noncomputable def tmPolyMap_id {α αΓ : Type} [Fintype αΓ] (encode : α → List αΓ) :
    TMPolyMap encode encode (fun x => x) :=
  Turing.idComputableInPolyTime encode

@[simp] theorem tmPolyMap_id_time {α αΓ : Type} [Fintype αΓ] (encode : α → List αΓ) :
    (tmPolyMap_id encode).time = 1 := rfl

@[simp] theorem tmPolyMap_id_tm {α αΓ : Type} [Fintype αΓ] (encode : α → List αΓ) :
    (tmPolyMap_id encode).tm = Turing.idComputer αΓ := rfl

/-- 恒等映射在任意编码下都是多项式时间可计算的。 -/
theorem isTMPolyMap_id {α αΓ : Type} [Fintype αΓ] (encode : α → List αΓ) :
    IsTMPolyMap encode encode id :=
  ⟨Turing.idComputableInPolyTime encode⟩

end Q1.Tools.Complexity
