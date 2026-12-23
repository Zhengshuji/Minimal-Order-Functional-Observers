import Architect
import Mathlib
import Q1.Observer.Model.Definitions
import Q1.Complexity.InputEncoding.Definitions
import Q1.Observer.Optimization.Definitions
import Q1.Observer.Variants.Definitions
import Q1.Complexity.Machine.Definitions

/-!
`Q1/Observer/Reductions/Definitions.lean`

01.03.02 的定义层：模型归约对象、实例类、有理数据与编码、候选解编码，以及带时间证书的归约结构。
定理与证明不在本文件；命题见 Statements，证明见 Proofs，辅助引理见 Internal。
-/

/-!
## 数学记号对照

| 纸面 | Lean | 说明 |
|---|---|---|
| 模型 $\mu$ 的实例集 $\mathcal I_\mu$ | `IOInstances`、`FullStackInstances`、`FullInstances`、`OnlySlotInstances`、`SlotStackInstances` | 关于 `SystemData` 的子类型，带对应秩条件 |
| 候选解空间 $\mathcal C_\mu(I)$ | `Candidate D` | `Σ r, Matrix (Fin r) (Fin n) ℝ` |
| 可接受解集 $\mathcal A^\mu(I)$ | `AcceptSet μ D` / `ratAcceptSet μ D` | 最优化由 `FreeMin` 定义 |
| 语义归约/等价 | `ModelReduction`,`ModelEquiv` | 不含时间要求 |
| 多项式时间归约/等价 | `PolyModelReduction` 加 `Nonempty` | 对固定 $(n,p,r_0)$ 的有理实例 |
| 有理实例 | `RatSystemData n p r0` | 字段为 `ℚ` 矩阵 |
| 编码 | `encodeRatIOData`, `encodeRatFullData`, `encodeRatCandidate` | `packEncoding` 拼实例与候选解 |
| $+\infty$ | `⊤ : WithTop ℕ` | 最小行数/最优值 |
| $q$ 与 $r$ | `q` 总行数、`r` 自由行数 | 本结果常用 $q-r_0$ 作为自由行数 |
| $\mathcal L$ 与 $\mathcal L_{\mathrm{in}}$ | `RatSystemData.inputBits`、`inputMaxBits` |  |

约定：`ModelEquiv`/`io_equiv_full` 等只覆盖语义等价；`rat_*_poly` 的编码与 TM2 证书只对每个固定 $(n,p,r_0)$ 的有理实例给出，统一维度量词尚未实现（见成果文档 §5 G1）。编码的纯定义在 `Definitions.lean`，编码长度与解码引理在 `Internal/`，目标定理在 `Proofs/`。
-/

namespace Q1.Observer.Reductions

open Matrix
open Q1.Observer.Model
open Q1.Complexity.InputEncoding
open Q1.Observer.Variants
open Q1.Observer.Optimization
open Q1.LinearAlgebra.RowCore
open Q1.Complexity.Machine
open Computability

/-- 模型族之间的语义归约。 -/
@[blueprint "def.ModelReduction"
  (title := /-- 01.03.02 §3.2 解归约 -/)
  (statement := /-- 实例映射保持可接受解集非空的充要性，恢复映射把每个目标可接受解送回源可接受解。 -/)
  (hasProof := false) (latexEnv := "definition")]
structure ModelReduction {Iμ Iν : Type*} (Cμ : Iμ → Type*) (Cν : Iν → Type*)
    (Aμ : ∀ I, Set (Cμ I)) (Aν : ∀ J, Set (Cν J)) where
  toInst : Iμ → Iν
  toSol : ∀ I, Cν (toInst I) → Cμ I
  nonempty_iff : ∀ I, (Aν (toInst I)).Nonempty ↔ (Aμ I).Nonempty
  maps_acceptable : ∀ I, ∀ x, x ∈ Aν (toInst I) → toSol I x ∈ Aμ I

/-- 模型族之间的语义等价：两个方向都有归约。 -/
def ModelEquiv {Iμ Iν : Type*} (Cμ : Iμ → Type*) (Cν : Iν → Type*)
    (Aμ : ∀ I, Set (Cμ I)) (Aν : ∀ J, Set (Cν J)) : Prop :=
  Nonempty (ModelReduction Cμ Cν Aμ Aν) ∧
    Nonempty (ModelReduction Cν Cμ Aν Aμ)

/-- 当两个模型族的可接受解集逐实例相等且候选空间相同时，恒等归约给出归约。 -/
def modelReduction_of_accept_eq {I : Type*} {C : I → Type*}
    {Aμ Aν : ∀ I, Set (C I)} (h : ∀ I, Aν I = Aμ I) :
    ModelReduction C C Aμ Aν where
  toInst := id
  toSol := fun _ x => x
  nonempty_iff := by
    intro I
    change (Aν I).Nonempty ↔ (Aμ I).Nonempty
    rw [h I]
  maps_acceptable := by
    intro I x hx
    change x ∈ Aν I at hx
    have hx' : x ∈ Aμ I := by
      rwa [h I] at hx
    exact hx'

/-- 把两个 `Fin` 行块按自然顺序堆叠为 `Fin (m + k)` 行矩阵。 -/
def rowStack {R : Type*} {m k n : ℕ} (M : Matrix (Fin m) (Fin n) R)
    (N : Matrix (Fin k) (Fin n) R) : Matrix (Fin (m + k)) (Fin n) R :=
  (Matrix.fromRows M N).reindex finSumFinEquiv (Equiv.refl (Fin n))

/-- 取矩阵前 `r` 行。 -/
def firstRows {R : Type*} {m n : ℕ} (r : ℕ) (h : r ≤ m)
    (M : Matrix (Fin m) (Fin n) R) : Matrix (Fin r) (Fin n) R :=
  M.submatrix (Fin.castLE h) id

/-- 将 `C` 行块并入固定行块，`r₀' = r₀ + p`。 -/
def stackData {n p r0 : ℕ} (D : SystemData n p r0) :
    SystemData n p (r0 + p) where
  A := D.A
  C := D.C
  L0 := rowStack D.L0 D.C

/-- 从固定行块 `[L₀;C]` 中取回前 `r₀` 行，得到原输出独立模型数据。 -/
def unstackData {n p r0 : ℕ} (D : SystemData n p (r0 + p)) :
    SystemData n p r0 where
  A := D.A
  C := D.C
  L0 := firstRows r0 (Nat.le_add_right r0 p) D.L0

/-- 实例 `D` 的候选自由行块空间。 -/
abbrev Candidate {n p r0 : ℕ} (D : SystemData n p r0) : Type :=
  Σ r : ℕ, Matrix (Fin r) (Fin n) ℝ

/-- 模型 `μ` 在实例 `D` 上的最小可行自由行数。 -/
@[blueprint "def.FreeMin"
  (title := /-- 01.03.02 §3.2 最小自由行数 -/)
  (statement := /-- 对模型可行自由行数取带顶最小值，空集取顶。 -/)
  (hasProof := false) (latexEnv := "definition")]
noncomputable def FreeMin {n p r0 : ℕ} (μ : Mod) (D : SystemData n p r0) : WithTop ℕ :=
  minOfNatSet {r : ℕ | FeasibleModel μ D r}

/-- `R` 是模型 `μ` 的最小自由行数处的一个可接受设计。 -/
@[blueprint "def.Accept"
  (title := /-- 01.03.02 §3.2 可接受解 -/)
  (statement := /-- 自由块在模型 $\mu$ 下有效，且其行数达到最小自由行数。 -/)
  (hasProof := false) (latexEnv := "definition")]
def Accept {n p r0 : ℕ} (μ : Mod) (D : SystemData n p r0) (r : ℕ)
    (R : Matrix (Fin r) (Fin n) ℝ) : Prop :=
  ModelValid μ D r R ∧ FreeMin μ D = (r : WithTop ℕ)

/-- 模型 `μ` 在实例 `D` 上的可接受解集。 -/
def AcceptSet {n p r0 : ℕ} (μ : Mod) (D : SystemData n p r0) : Set (Candidate D) :=
  {x | Accept μ D x.1 x.2}

/-- 输出独立模型到扩张行满秩模型的语义等价。 -/
abbrev IOInstances (n p r0 : ℕ) : Type :=
  {D : SystemData n p r0 // D.C.rank = p}

/-- 固定行块为某个 `[L₀;C]` 的扩张行满秩模型实例（即输出独立实例在行堆叠下的像）。 -/
abbrev FullStackInstances (n p r0 : ℕ) : Type :=
  {D : SystemData n p (r0 + p) //
    D.C.rank = p ∧ D = stackData (unstackData D)}

/-- 行满秩模型到规定行模型的语义等价（在 `rank L₀ = r₀` 的实例类上）。 -/
abbrev FullInstances (n p r0 : ℕ) : Type :=
  {D : SystemData n p r0 // D.L0.rank = r0}

/-- 仅需规定行模型的实例类。 -/
abbrev OnlySlotInstances (n p r0 : ℕ) : Type :=
  {D : SystemData n p r0 //
    D.C.rank = p ∧ D.L0.rank = r0 ∧
      (Matrix.fromRows D.C D.L0).rank = p + r0}

/-- 仅需规定行模型的 `[L₀;C]` 像实例类。 -/
abbrev SlotStackInstances (n p r0 : ℕ) : Type :=
  {D : SystemData n p (r0 + p) //
    D.C.rank = p ∧ D = stackData (unstackData D) ∧
      (unstackData D).L0.rank = r0 ∧
      (Matrix.fromRows (unstackData D).C (unstackData D).L0).rank = p + r0}

/-- 带位长计算的有理系统数据。实际模型使用实数矩阵；这里的有理数据层用于
01.01.02 的位长尺度与 01.03.02 的复杂度/规模估计。 -/
structure RatSystemData (n p r0 : ℕ) where
  A : Matrix (Fin n) (Fin n) ℚ
  C : Matrix (Fin p) (Fin n) ℚ
  L0 : Matrix (Fin r0) (Fin n) ℚ

/-- 有理系统数据的输入总位长 $\mathcal L$。 -/
def RatSystemData.inputBits {n p r0 : ℕ} (D : RatSystemData n p r0) : ℕ :=
  Q1.Complexity.InputEncoding.inputBits D.A D.C D.L0

/-- 有理系统数据的最大分量位长尺度。 -/
def RatSystemData.inputMaxBits {n p r0 : ℕ} (D : RatSystemData n p r0) : ℕ :=
  Q1.Complexity.InputEncoding.inputMaxBits
    D.A D.C D.L0

/-- 有理实例前端的行堆叠：把 `C` 并入固定行块，`r₀' = r₀ + p`。 -/
def ratStackData {n p r0 : ℕ} (D : RatSystemData n p r0) :
    RatSystemData n p (r0 + p) where
  A := D.A
  C := D.C
  L0 := rowStack D.L0 D.C

/-- 固定行块前 `r₀` 行（反向删去 `C` 块时使用）。 -/
def ratUnstackData {n p r0 : ℕ} (D : RatSystemData n p (r0 + p)) :
    RatSystemData n p r0 where
  A := D.A
  C := D.C
  L0 := D.L0.submatrix (Fin.castLE (Nat.le_add_right r0 p)) id

/-- 有理系统数据逐项嵌入 `ℝ`，得到 01.01.01 的实系统数据。 -/
noncomputable def RatSystemData.toReal {n p r0 : ℕ} (D : RatSystemData n p r0) :
    SystemData n p r0 where
  A := D.A.map (fun q : ℚ => (q : ℝ))
  C := D.C.map (fun q : ℚ => (q : ℝ))
  L0 := D.L0.map (fun q : ℚ => (q : ℝ))

/-- 有理候选解：自由行数与自由行矩阵均在 `ℚ` 上。 -/
abbrev RatCandidate (n : ℕ) : Type :=
  Σ r : ℕ, Matrix (Fin r) (Fin n) ℚ

/-- 有理系统数据在模型 `μ` 下的可接受性（通过逐项嵌入实数）。 -/
@[blueprint "def.ratAccept"
  (title := /-- 01.03.02 §3.2 有理候选 -/)
  (statement := /-- 将有理实例和有理自由块嵌入实数后检查可接受性。最小值仍在实模型中计算。 -/)
  (hasProof := false) (latexEnv := "definition")]
def ratAccept {n p r0 : ℕ} (μ : Mod) (D : RatSystemData n p r0)
    (x : RatCandidate n) : Prop :=
  Accept μ D.toReal x.1 (x.2.map (fun q : ℚ => (q : ℝ)))

/-- 有理系统数据在模型 `μ` 下的可接受解集。 -/
def ratAcceptSet {n p r0 : ℕ} (μ : Mod) (D : RatSystemData n p r0) :
    Set (RatCandidate n) :=
  {x | ratAccept μ D x}

/-- 有理输出独立模型实例。 -/
abbrev RatIOInstances (n p r0 : ℕ) : Type :=
  {D : RatSystemData n p r0 // (D.toReal).C.rank = p}

/-- 有理固定行块 `[L₀;C]` 的扩张行满秩实例（有理层像）。 -/
abbrev RatFullStackInstances (n p r0 : ℕ) : Type :=
  {D : RatSystemData n p (r0 + p) //
    (D.toReal).C.rank = p ∧ D = ratStackData (ratUnstackData D)}

/-- 有理行满秩实例：`L₀` 在实数嵌入后行满秩。 -/
abbrev RatFullInstances (n p r0 : ℕ) : Type :=
  {D : RatSystemData n p r0 // (D.toReal).L0.rank = r0}

/-- 有理仅需规定行实例类。 -/
abbrev RatOnlySlotInstances (n p r0 : ℕ) : Type :=
  {D : RatSystemData n p r0 //
    (D.toReal).C.rank = p ∧ (D.toReal).L0.rank = r0 ∧
      (Matrix.fromRows (D.toReal).C (D.toReal).L0).rank = p + r0}

/-- 有理仅需规定行实例的 `[L₀;C]` 像实例类。 -/
abbrev RatSlotStackInstances (n p r0 : ℕ) : Type :=
  {D : RatSystemData n p (r0 + p) //
    (D.toReal).C.rank = p ∧ D = ratStackData (ratUnstackData D) ∧
      (ratUnstackData D).toReal.L0.rank = r0 ∧
      (Matrix.fromRows (ratUnstackData D).toReal.C
        (ratUnstackData D).toReal.L0).rank = p + r0}

/-- 自然数的二进制位（最低位在前），映射到 `Γ'` 的 `bit` 字符。 -/
def natBits (n : ℕ) : List Γ' :=
  (Nat.bits n).map Γ'.bit

/-- 以 `comma` 结尾的自然数字段。 -/
def fieldNat (n : ℕ) : List Γ' :=
  natBits n ++ [Γ'.comma]

/-- 从最低位在前的一段布尔串恢复自然数。 -/
def ofBits : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * ofBits bs

/-- 去掉第一个 `comma` 前的字段，并返回剩余输入。 -/
def takeField : List Γ' → List Γ' × List Γ'
  | [] => ([], [])
  | x :: xs =>
      if x = Γ'.comma then ([], xs)
      else
        let q := takeField xs
        (x :: q.1, q.2)

/-- 有理数的符号字段：负数记 `1`，否则记 `0`。 -/
def negFlag (q : ℚ) : ℕ :=
  if q.num < 0 then 1 else 0

/-- 有理数的三段编码：符号、绝对分子、分母。 -/
def ratFields (q : ℚ) : List Γ' :=
  fieldNat (negFlag q) ++ fieldNat q.num.natAbs ++ fieldNat q.den

/-- 从 `Γ'` 位串还原自然数。 -/
def decodeNatBits (l : List Γ') : ℕ :=
  ofBits (l.map sectionΓ'Bool)

/-- 解析三个自然数字段，得到符号、绝对分子与分母。 -/
def decodeRatFields (l : List Γ') : ℚ × List Γ' :=
  let p₁ := takeField l
  let p₂ := takeField p₁.2
  let p₃ := takeField p₂.2
  let sign := decodeNatBits p₁.1
  let mag := decodeNatBits p₂.1
  let den := decodeNatBits p₃.1
  let z : ℤ := if sign = 0 then (mag : ℤ) else -(mag : ℤ)
  (((z : ℚ) / (den : ℚ)), p₃.2)

/-- 按指标顺序编码一行。 -/
def encodeRowFields : (n : ℕ) → (Fin n → ℚ) → List Γ'
  | 0, _ => []
  | k + 1, row => ratFields (row 0) ++ encodeRowFields k (fun i => row i.succ)

/-- 解析一行，返回剩余输入。 -/
def decodeRowFields : (n : ℕ) → List Γ' → (Fin n → ℚ) × List Γ'
  | 0, l => (fun i => Fin.elim0 i, l)
  | k + 1, l =>
      let p := decodeRatFields l
      let q := decodeRowFields k p.2
      (Fin.cons p.1 q.1, q.2)

/-- 按行优先顺序编码有理矩阵。 -/
def encodeMatrixFields : (m n : ℕ) → Matrix (Fin m) (Fin n) ℚ → List Γ'
  | 0, _, _ => []
  | k + 1, n, M =>
      encodeRowFields n (M 0) ++
        encodeMatrixFields k n (fun i j => M i.succ j)

/-- 按行优先顺序解析有理矩阵，返回剩余输入。 -/
def decodeMatrixFields : (m n : ℕ) → List Γ' →
    Matrix (Fin m) (Fin n) ℚ × List Γ'
  | 0, _, l => (fun i => Fin.elim0 i, l)
  | k + 1, n, l =>
      let p := decodeRowFields n l
      let q := decodeMatrixFields k n p.2
      (Fin.cons p.1 (fun i => q.1 i), q.2)

/-- 实例头部的三个维度字段。 -/
def encodeHeader (n p r0 : ℕ) : List Γ' :=
  fieldNat n ++ fieldNat p ++ fieldNat r0

/-- 固定行块实例的前缀块：维度头与 `C` 的编码（不含顶层 `ket`）。 -/
def encodePrefix (n p r0 : ℕ) (C : Matrix (Fin p) (Fin n) ℚ) : List Γ' :=
  encodeHeader n p r0 ++ encodeMatrixFields p n C

/-- 实例后缀：`A` 与 `L₀` 的编码。 -/
def encodeTail {n r0 : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (L0 : Matrix (Fin r0) (Fin n) ℚ) : List Γ' :=
  encodeMatrixFields n n A ++ encodeMatrixFields r0 n L0

/-- 输出独立有理实例的编码：`C` 尾部前缀块、`ket`、`A` 与 `L₀`。 -/
def encodeRatIOData {n p r0 : ℕ} (D : RatSystemData n p r0) : List Γ' :=
  encodePrefix n p r0 D.C ++ [Γ'.ket] ++ encodeTail D.A D.L0

/-- 固定行块 `[L₀;C]` 有理实例的编码：把同一个前缀块写两次。 -/
def encodeRatFullData {n p r0 : ℕ} (D : RatSystemData n p (r0 + p)) : List Γ' :=
  let D0 := ratUnstackData D
  encodePrefix n p r0 D0.C ++ [Γ'.ket] ++
    encodePrefix n p r0 D0.C ++ [Γ'.ket] ++ encodeTail D0.A D0.L0

/-- 以固定维度解码 io 实例编码，返回实例数据与剩余字符串。 -/
def decodeRatIOData (n p r0 : ℕ) (l : List Γ') : RatSystemData n p r0 × List Γ' :=
  let l₁ := List.drop (encodeHeader n p r0).length l
  let qC := decodeMatrixFields p n l₁
  match qC.2 with
  | Γ'.ket :: rest =>
      let qA := decodeMatrixFields n n rest
      let qL := decodeMatrixFields r0 n qA.2
      (⟨qA.1, qC.1, qL.1⟩, qL.2)
  | _ =>
      (⟨fun _ _ => 0, qC.1, fun _ _ => 0⟩, qC.2)

/-- 解码 `[L₀;C]` 型编码的前缀，再把源实例编码解码后堆叠回目标数据。 -/
def decodeRatFullDataRaw (n p r0 : ℕ) (l : List Γ') :
    RatSystemData n p (r0 + p) × List Γ' :=
  let l₁ := List.drop (encodeHeader n p r0).length l
  let qC := decodeMatrixFields p n l₁
  match qC.2 with
  | Γ'.ket :: rest =>
      let qS := decodeRatIOData n p r0 rest
      (ratStackData qS.1, qS.2)
  | _ =>
      (ratStackData ⟨fun _ _ => 0, qC.1, fun _ _ => 0⟩, qC.2)

/-- 有理候选解的编码：自由行数加上矩阵的逐项字段编码。 -/
def encodeRatCandidate {n : ℕ} (x : RatCandidate n) : List Γ' :=
  fieldNat x.1 ++ encodeMatrixFields x.1 n x.2

/-- 解码有理候选解编码。 -/
def decodeRatCandidate (n : ℕ) (l : List Γ') : RatCandidate n × List Γ' :=
  let p := takeField l
  let r := decodeNatBits p.1
  let q := decodeMatrixFields r n p.2
  (⟨r, q.1⟩, q.2)

/-- 带多项式时间证书的模型归约。 -/
@[blueprint "def.PolyModelReduction"
  (uses := [ModelReduction])
  (title := /-- 01.03.02 §3.2 多项式归约 -/)
  (statement := /-- 为实例变换和打包后的解恢复提供指定编码上的多项式时间机器证书，并满足解归约条件。 -/)
  (hasProof := false) (latexEnv := "definition")]
structure PolyModelReduction {Iμ Iν : Type} (Cμ : Iμ → Type) (Cν : Iν → Type)
    (Aμ : ∀ I, Set (Cμ I)) (Aν : ∀ J, Set (Cν J))
    (encIμ : Iμ → List Γ') (encIν : Iν → List Γ')
    (encCμ : ∀ I, Cμ I → List Γ') (encCν : ∀ J, Cν J → List Γ') where
  sem : ModelReduction Cμ Cν Aμ Aν
  instTM : TMPolyMap encIμ encIν sem.toInst
  solTM : TMPolyMap
    (packEncoding encIμ (fun I => encCν (sem.toInst I)))
    (packEncoding encIμ encCμ)
    (fun p : (Σ I : Iμ, Cν (sem.toInst I)) => ⟨p.1, sem.toSol p.1 p.2⟩)

end Q1.Observer.Reductions
