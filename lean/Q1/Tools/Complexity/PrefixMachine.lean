import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Fin.VecNotation
import Q1.Tools.Complexity.PrefixBlock

/-!
`Q1/Tools/Complexity/PrefixMachine.lean`

有限字母表 `Γ'` 上的前缀块机器。当前实现“删除第一个 `ket` 前缀块”的
TM2 机器：输入词以 `ket` 为顶层块分隔符，机器丢弃直到第一个 `ket` 为止的
前缀并输出其余部分；若不存在 `ket`，输出空词。该文件给出机器定义及逐状态
运行引理；运行时间的多项式封装随后补上。
-/

namespace Q1.Tools.Complexity

open Computability
open Matrix
open StateTransition

/-- 删除前缀机器的控制标签。 -/
inductive DropLabel
  | drop
  deriving DecidableEq

instance : Fintype DropLabel where
  elems := {DropLabel.drop}
  complete := by
    intro x
    cases x
    simp

/-- 删除前缀机器的程序。 -/
def dropProgram : DropLabel → Turing.TM2.Stmt (fun _ : Fin 1 => Γ') DropLabel (Option Γ')
  | .drop =>
      .pop (0 : Fin 1) (fun _ a => a) <|
        .branch (fun r => decide (r = some Γ'.ket))
          (.load (fun _ => none) .halt)
          (.branch Option.isNone
            (.load (fun _ => none) .halt)
            (.goto (fun _ => .drop)))

/-- 删除前缀机器。 -/
abbrev dropMachine : Turing.FinTM2 where
  K := Fin 1
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := 0
  k₁ := 0
  Γ := fun _ => Γ'
  Λ := DropLabel
  main := .drop
  ΛFin := inferInstance
  σ := Option Γ'
  initialState := none
  σFin := inferInstance
  Γk₀Fin := inferInstance
  m := dropProgram

instance : Fintype dropMachine.K := dropMachine.kFin
instance : DecidableEq dropMachine.K := dropMachine.kDecidableEq
instance : Subsingleton dropMachine.K := inferInstanceAs (Subsingleton (Fin 1))

/-- 单栈索引类型的唯一元素。 -/
theorem dropK_eq_k0 (k : dropMachine.K) : k = dropMachine.k₀ :=
  Subsingleton.elim k dropMachine.k₀

/-- 用显式 `DecidableEq` 实例写出的 `Function.update` 同点求值。 -/
theorem function_update_same {α β : Type*} (inst : DecidableEq α)
    (f : α → β) (a : α) (b : β) :
    @Function.update α (fun _ => β) inst f a b a = b := by
  letI : DecidableEq α := inst
  simp

/-- 在单元素索引类型上，`Function.update` 退化为常值函数（对任意显式实例成立）。 -/
@[simp] theorem update_subsingleton_const {K β : Type*} [Subsingleton K]
    (inst : DecidableEq K) (f : K → β) (k0 : K) (a : β) :
    @Function.update K (fun _ => β) inst f k0 a = fun _ : K => a := by
  funext k
  have hk : k = k0 := Subsingleton.elim k k0
  rw [hk]
  exact function_update_same inst f k0 a

/-- 机器配置的显式构造器。 -/
def dropCfg (label : Option DropLabel) (state : Option Γ') (input : List Γ') :
    dropMachine.Cfg where
  l := label
  var := state
  stk := fun _ => input

/-- TM2 配置由标签、内部状态和栈函数决定。 -/
theorem tm2Cfg_ext {K : Type} {Γ : K → Type*} {Λ σ : Type*}
    {a b : Turing.TM2.Cfg Γ Λ σ}
    (hl : a.l = b.l) (hv : a.var = b.var)
    (hs : ∀ k, a.stk k = b.stk k) : a = b := by
  rcases a with ⟨al, av, as⟩
  rcases b with ⟨bl, bv, bs⟩
  simp only at hl hv hs
  have hsfun : as = bs := funext hs
  rw [hl, hv, hsfun]

theorem dropMachine_initList_stk (l : List Γ') :
    (Turing.initList dropMachine l).stk = fun _ : dropMachine.K => l := by
  funext k
  rw [dropK_eq_k0 k]
  simp [Turing.initList, dropMachine]

theorem dropCfg_init (l : List Γ') :
    dropCfg (some DropLabel.drop) none l = Turing.initList dropMachine l := by
  apply tm2Cfg_ext
  · rfl
  · rfl
  · intro k
    rw [dropMachine_initList_stk]
    rfl

theorem dropMachine_step_empty (state : Option Γ') :
    dropMachine.step (dropCfg (some DropLabel.drop) state []) =
      some (dropCfg none none []) := by
  simp [dropMachine, dropProgram, dropCfg, Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, update_subsingleton_const]
  rfl

theorem dropMachine_step_sep (state : Option Γ') (v : List Γ') :
    dropMachine.step (dropCfg (some DropLabel.drop) state (Γ'.ket :: v)) =
      some (dropCfg none none v) := by
  simp [dropMachine, dropProgram, dropCfg, Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, update_subsingleton_const]
  rfl

theorem dropMachine_step_cons (state : Option Γ') (x : Γ') (xs : List Γ')
    (hx : x ≠ Γ'.ket) :
    dropMachine.step (dropCfg (some DropLabel.drop) state (x :: xs)) =
      some (dropCfg (some DropLabel.drop) (some x) xs) := by
  simp [dropMachine, dropProgram, dropCfg, Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, update_subsingleton_const, hx]
  rfl

/-- 一步执行到给定配置的运行证据。 -/
def evalsToInTime_one {σ : Type*} {f : σ → Option σ} {a b : σ}
    (h : f a = some b) : EvalsToInTime f a (some b) 1 := by
  refine ⟨⟨1, ?_⟩, le_rfl⟩
  change Option.bind (some a) f = some b
  rw [Option.bind_some]
  exact h

/-- 放宽运行步数上界。 -/
def evalsToInTime_weaken {σ : Type*} {f : σ → Option σ} {a : σ}
    {b : Option σ} {m₁ m₂ : ℕ} (h : EvalsToInTime f a b m₁) (hle : m₁ ≤ m₂) :
    EvalsToInTime f a b m₂ :=
  ⟨h.toEvalsTo, le_trans h.steps_le_m hle⟩

/-- 从任意内部状态开始，删除前缀机器在至多 `|l|+1` 步输出 `dropPrefix`。 -/
def dropMachine_cfg_outputs (l : List Γ') (state : Option Γ') :
    EvalsToInTime dropMachine.step
      (dropCfg (some DropLabel.drop) state l)
      (some (dropCfg none none (dropPrefix Γ'.ket l)))
      (l.length + 1) := by
  induction l generalizing state with
  | nil =>
      have h := evalsToInTime_one (dropMachine_step_empty state)
      simpa [dropPrefix_nil] using h
  | cons x xs ih =>
      by_cases hx : x = Γ'.ket
      · subst x
        have h := evalsToInTime_one (dropMachine_step_sep state xs)
        have hw := evalsToInTime_weaken h (by omega : 1 ≤ xs.length + 2)
        simpa [dropPrefix_cons_sep] using hw
      · have h1 := evalsToInTime_one (dropMachine_step_cons state x xs hx)
        have h2 := ih (some x)
        have hcomp := EvalsToInTime.trans dropMachine.step 1 (xs.length + 1)
          (dropCfg (some DropLabel.drop) state (x :: xs))
          (dropCfg (some DropLabel.drop) (some x) xs)
          (some (dropCfg none none (dropPrefix Γ'.ket xs))) h1 h2
        simpa [dropPrefix_cons_of_ne Γ'.ket xs hx] using hcomp

theorem dropMachine_haltList_stk (v : List Γ') :
    (Turing.haltList dropMachine v).stk = fun _ : dropMachine.K => v := by
  funext k
  rw [dropK_eq_k0 k]
  simp [Turing.haltList, dropMachine]

theorem dropCfg_halt (v : List Γ') :
    Turing.haltList dropMachine v = dropCfg none none v := by
  apply tm2Cfg_ext
  · rfl
  · rfl
  · intro k
    rw [dropMachine_haltList_stk]
    rfl

/-- 删除前缀机器对任意输入词 `l` 输出 `dropPrefix Γ'.ket l`，时间为 `|l|+1`。 -/
def dropMachine_outputsInTime (l : List Γ') :
    Turing.TM2OutputsInTime dropMachine l
      (some (dropPrefix Γ'.ket l)) (l.length + 1) := by
  have h := dropMachine_cfg_outputs l none
  simpa [Turing.TM2OutputsInTime, dropCfg_init, dropCfg_halt] using h

/-- 删除前缀机器的时间多项式。 -/
noncomputable def dropTime : Polynomial ℕ :=
  Polynomial.X + Polynomial.C 1

theorem dropTime_eval (n : ℕ) : dropTime.eval n = n + 1 := by
  simp [dropTime]

/-- 删除前缀机器作为 `Γ'` 词上的多项式时间图灵机证书。 -/
noncomputable def dropPrefixPolyTime :
    Turing.TM2ComputableInPolyTime
      (id : List Γ' → List Γ') (id : List Γ' → List Γ')
      (dropPrefix Γ'.ket) where
  tm := dropMachine
  inputAlphabet := Equiv.refl Γ'
  outputAlphabet := Equiv.refl Γ'
  time := dropTime
  outputsFun := fun l => by
    simpa [dropTime] using dropMachine_outputsInTime l

/-- 复制前缀机器的控制标签。 -/
inductive CopyLabel
  | scan
  | restore1
  | restore2
  deriving DecidableEq

instance : Fintype CopyLabel where
  elems := {.scan, .restore1, .restore2}
  complete := by
    intro x
    cases x <;> simp

def copyReadSym (r : Option Γ') : Γ' :=
  r.getD Γ'.blank

/-- 复制前缀机器的程序。 -/
def copyProgram : CopyLabel →
    Turing.TM2.Stmt (fun _ : Fin 3 => Γ') CopyLabel (Option Γ')
  | .scan =>
      .pop (0 : Fin 3) (fun _ a => a) <|
        .branch Option.isNone
          (.goto (fun _ => .restore1))
          (.push (1 : Fin 3) copyReadSym <|
            .push (2 : Fin 3) copyReadSym <|
              .branch (fun r => decide (r = some Γ'.ket))
                (.goto (fun _ => .restore1))
                (.goto (fun _ => .scan)))
  | .restore1 =>
      .pop (1 : Fin 3) (fun _ a => a) <|
        .branch Option.isNone
          (.goto (fun _ => .restore2))
          (.push (0 : Fin 3) copyReadSym <|
            .goto (fun _ => .restore1))
  | .restore2 =>
      .pop (2 : Fin 3) (fun _ a => a) <|
        .branch Option.isNone
          .halt
          (.push (0 : Fin 3) copyReadSym <|
            .goto (fun _ => .restore2))

/-- 复制前缀机器。 -/
abbrev copyMachine : Turing.FinTM2 where
  K := Fin 3
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := 0
  k₁ := 0
  Γ := fun _ => Γ'
  Λ := CopyLabel
  main := .scan
  ΛFin := inferInstance
  σ := Option Γ'
  initialState := none
  σFin := inferInstance
  Γk₀Fin := inferInstance
  m := copyProgram

/-- 复制前缀机器的显式配置构造器。 -/
def copyCfg (label : Option CopyLabel) (state : Option Γ')
    (io tmp1 tmp2 : List Γ') : copyMachine.Cfg where
  l := label
  var := state
  stk := ![io, tmp1, tmp2]

instance : Fintype copyMachine.K := copyMachine.kFin
instance : DecidableEq copyMachine.K := copyMachine.kDecidableEq

theorem copyMachine_initList_stk (l : List Γ') :
    (Turing.initList copyMachine l).stk = ![l, [], []] := by
  funext k
  fin_cases k <;> simp [Turing.initList, copyMachine]

theorem copyMachine_haltList_stk (l : List Γ') :
    (Turing.haltList copyMachine l).stk = ![l, [], []] := by
  funext k
  fin_cases k <;> simp [Turing.haltList, copyMachine]

theorem copyCfg_init (l : List Γ') :
    copyCfg (some CopyLabel.scan) none l [] [] = Turing.initList copyMachine l := by
  apply tm2Cfg_ext
  · rfl
  · rfl
  · intro k
    rw [copyMachine_initList_stk]
    rfl

theorem copyCfg_halt (v : List Γ') :
    Turing.haltList copyMachine v = copyCfg none none v [] [] := by
  apply tm2Cfg_ext
  · rfl
  · rfl
  · intro k
    rw [copyMachine_haltList_stk]
    rfl

theorem copyMachine_step_scan_empty (state : Option Γ') (tmp1 tmp2 : List Γ') :
    copyMachine.step (copyCfg (some CopyLabel.scan) state [] tmp1 tmp2) =
      some (copyCfg (some CopyLabel.restore1) none [] tmp1 tmp2) := by
  simp [copyMachine, copyProgram, copyCfg, Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux]
  apply congrArg some
  apply tm2Cfg_ext
  · rfl
  · rfl
  · intro k
    fin_cases k <;> simp [Function.update, copyReadSym]

theorem copyMachine_step_scan_sep (state : Option Γ') (v tmp1 tmp2 : List Γ') :
    copyMachine.step (copyCfg (some CopyLabel.scan) state (Γ'.ket :: v) tmp1 tmp2) =
      some (copyCfg (some CopyLabel.restore1) (some Γ'.ket) v
        (Γ'.ket :: tmp1) (Γ'.ket :: tmp2)) := by
  simp [copyMachine, copyProgram, copyCfg, Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux]
  apply congrArg some
  apply tm2Cfg_ext
  · rfl
  · rfl
  · intro k
    fin_cases k <;> simp [Function.update, copyReadSym]

theorem copyMachine_step_scan_cons (state : Option Γ') (x : Γ') (xs tmp1 tmp2 : List Γ')
    (hx : x ≠ Γ'.ket) :
    copyMachine.step (copyCfg (some CopyLabel.scan) state (x :: xs) tmp1 tmp2) =
      some (copyCfg (some CopyLabel.scan) (some x) xs (x :: tmp1) (x :: tmp2)) := by
  simp [copyMachine, copyProgram, copyCfg, Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, hx]
  apply congrArg some
  apply tm2Cfg_ext
  · rfl
  · rfl
  · intro k
    fin_cases k <;> simp [Function.update, copyReadSym]

theorem copyMachine_step_restore1_empty (state : Option Γ') (io tmp2 : List Γ') :
    copyMachine.step (copyCfg (some CopyLabel.restore1) state io [] tmp2) =
      some (copyCfg (some CopyLabel.restore2) none io [] tmp2) := by
  simp [copyMachine, copyProgram, copyCfg, Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux]
  apply congrArg some
  apply tm2Cfg_ext
  · rfl
  · rfl
  · intro k
    fin_cases k <;> simp [Function.update, copyReadSym]

theorem copyMachine_step_restore1_cons (state : Option Γ') (io : List Γ') (x : Γ')
    (xs tmp2 : List Γ') :
    copyMachine.step (copyCfg (some CopyLabel.restore1) state io (x :: xs) tmp2) =
      some (copyCfg (some CopyLabel.restore1) (some x) (x :: io) xs tmp2) := by
  simp [copyMachine, copyProgram, copyCfg, Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux]
  apply congrArg some
  apply tm2Cfg_ext
  · rfl
  · rfl
  · intro k
    fin_cases k <;> simp [Function.update, copyReadSym]

theorem copyMachine_step_restore2_empty (state : Option Γ') (io tmp1 : List Γ') :
    copyMachine.step (copyCfg (some CopyLabel.restore2) state io tmp1 []) =
      some (copyCfg none none io tmp1 []) := by
  simp [copyMachine, copyProgram, copyCfg, Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux]
  apply congrArg some
  apply tm2Cfg_ext
  · rfl
  · rfl
  · intro k
    fin_cases k <;> simp [Function.update, copyReadSym]

theorem copyMachine_step_restore2_cons (state : Option Γ') (io tmp1 : List Γ')
    (x : Γ') (xs : List Γ') :
    copyMachine.step (copyCfg (some CopyLabel.restore2) state io tmp1 (x :: xs)) =
      some (copyCfg (some CopyLabel.restore2) (some x) (x :: io) tmp1 xs) := by
  simp [copyMachine, copyProgram, copyCfg, Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux]
  apply congrArg some
  apply tm2Cfg_ext
  · rfl
  · rfl
  · intro k
    fin_cases k <;> simp [Function.update, copyReadSym]

/-- 扫描阶段：从输入首部读到第一个 `ket`（含），并在两个临时栈中积累其逆序。 -/
def copyMachine_scan_sep : ∀ (u : List Γ') (_h : Γ'.ket ∉ u)
    (state : Option Γ') (v tmp1 tmp2 : List Γ'),
    EvalsToInTime copyMachine.step
      (copyCfg (some CopyLabel.scan) state (u ++ Γ'.ket :: v) tmp1 tmp2)
      (some (copyCfg (some CopyLabel.restore1) (some Γ'.ket) v
        (List.reverse (u ++ [Γ'.ket]) ++ tmp1)
        (List.reverse (u ++ [Γ'.ket]) ++ tmp2)))
      ((u ++ [Γ'.ket]).length) := by
  intro u
  induction u with
  | nil =>
      intro _ state v tmp1 tmp2
      have hstep := copyMachine_step_scan_sep state v tmp1 tmp2
      simpa [List.reverse_cons, List.append_assoc] using evalsToInTime_one hstep
  | cons x xs ih =>
      intro h state v tmp1 tmp2
      have hx : x ≠ Γ'.ket := by
        intro hx
        exact h (by simp [hx])
      have hxs : Γ'.ket ∉ xs := by
        intro hm
        exact h (by simp [hm])
      have h1 := evalsToInTime_one
        (copyMachine_step_scan_cons state x (xs ++ Γ'.ket :: v) tmp1 tmp2 hx)
      have h2 := ih hxs (some x) v (x :: tmp1) (x :: tmp2)
      have hcomp := EvalsToInTime.trans copyMachine.step 1
        ((xs ++ [Γ'.ket]).length)
        (copyCfg (some CopyLabel.scan) state (x :: (xs ++ Γ'.ket :: v)) tmp1 tmp2)
        (copyCfg (some CopyLabel.scan) (some x) (xs ++ Γ'.ket :: v)
          (x :: tmp1) (x :: tmp2))
        (some (copyCfg (some CopyLabel.restore1) (some Γ'.ket) v
          (List.reverse (xs ++ [Γ'.ket]) ++ (x :: tmp1))
          (List.reverse (xs ++ [Γ'.ket]) ++ (x :: tmp2)))) h1 h2
      simpa [List.reverse_cons, List.append_assoc] using hcomp

/-- 扫描阶段：输入中没有 `ket` 时扫描整个输入并多走一步确认结束。 -/
def copyMachine_scan_no_sep : ∀ (u : List Γ') (_h : Γ'.ket ∉ u)
    (state : Option Γ') (tmp1 tmp2 : List Γ'),
    EvalsToInTime copyMachine.step
      (copyCfg (some CopyLabel.scan) state u tmp1 tmp2)
      (some (copyCfg (some CopyLabel.restore1) none [] 
        (List.reverse u ++ tmp1) (List.reverse u ++ tmp2)))
      (u.length + 1) := by
  intro u
  induction u with
  | nil =>
      intro _ state tmp1 tmp2
      have hstep := copyMachine_step_scan_empty state tmp1 tmp2
      simpa using evalsToInTime_one hstep
  | cons x xs ih =>
      intro h state tmp1 tmp2
      have hx : x ≠ Γ'.ket := by
        intro hx
        exact h (by simp [hx])
      have hxs : Γ'.ket ∉ xs := by
        intro hm
        exact h (by simp [hm])
      have h1 := evalsToInTime_one
        (copyMachine_step_scan_cons state x xs tmp1 tmp2 hx)
      have h2 := ih hxs (some x) (x :: tmp1) (x :: tmp2)
      have hcomp := EvalsToInTime.trans copyMachine.step 1 (xs.length + 1)
        (copyCfg (some CopyLabel.scan) state (x :: xs) tmp1 tmp2)
        (copyCfg (some CopyLabel.scan) (some x) xs (x :: tmp1) (x :: tmp2))
        (some (copyCfg (some CopyLabel.restore1) none [] 
          (List.reverse xs ++ (x :: tmp1)) (List.reverse xs ++ (x :: tmp2)))) h1 h2
      simpa [List.reverse_cons, List.append_assoc] using hcomp

/-- 恢复第一阶段：把 `tmp1` 逆序倒回 `io`。 -/
def copyMachine_restore1 : ∀ (state : Option Γ') (io tmp1 tmp2 : List Γ'),
    EvalsToInTime copyMachine.step
      (copyCfg (some CopyLabel.restore1) state io tmp1 tmp2)
      (some (copyCfg (some CopyLabel.restore2) none 
        (List.reverse tmp1 ++ io) [] tmp2))
      (tmp1.length + 1) := by
  intro state io tmp1 tmp2
  induction tmp1 generalizing state io with
  | nil =>
      have hstep := copyMachine_step_restore1_empty state io tmp2
      simpa using evalsToInTime_one hstep
  | cons x xs ih =>
      have h1 := evalsToInTime_one
        (copyMachine_step_restore1_cons state io x xs tmp2)
      have h2 := ih (some x) (x :: io)
      have hcomp := EvalsToInTime.trans copyMachine.step 1 (xs.length + 1)
        (copyCfg (some CopyLabel.restore1) state io (x :: xs) tmp2)
        (copyCfg (some CopyLabel.restore1) (some x) (x :: io) xs tmp2)
        (some (copyCfg (some CopyLabel.restore2) none
          (List.reverse xs ++ (x :: io)) [] tmp2)) h1 h2
      simpa [List.reverse_cons, List.append_assoc] using hcomp

/-- 恢复第二阶段：把 `tmp2` 逆序倒回 `io` 并停机。 -/
def copyMachine_restore2 : ∀ (state : Option Γ') (io tmp1 tmp2 : List Γ'),
    EvalsToInTime copyMachine.step
      (copyCfg (some CopyLabel.restore2) state io tmp1 tmp2)
      (some (copyCfg none none (List.reverse tmp2 ++ io) tmp1 []))
      (tmp2.length + 1) := by
  intro state io tmp1 tmp2
  induction tmp2 generalizing state io with
  | nil =>
      have hstep := copyMachine_step_restore2_empty state io tmp1
      simpa using evalsToInTime_one hstep
  | cons x xs ih =>
      have h1 := evalsToInTime_one
        (copyMachine_step_restore2_cons state io tmp1 x xs)
      have h2 := ih (some x) (x :: io)
      have hcomp := EvalsToInTime.trans copyMachine.step 1 (xs.length + 1)
        (copyCfg (some CopyLabel.restore2) state io tmp1 (x :: xs))
        (copyCfg (some CopyLabel.restore2) (some x) (x :: io) tmp1 xs)
        (some (copyCfg none none (List.reverse xs ++ (x :: io)) tmp1 [])) h1 h2
      simpa [List.reverse_cons, List.append_assoc] using hcomp

/-- 输入含 `ket` 时，复制前缀机器输出 `dupPrefix`（含分隔符前缀复制一次）。 -/
def copyMachine_outputs_of_append (u : List Γ') (h : Γ'.ket ∉ u) (v : List Γ') :
    EvalsToInTime copyMachine.step
      (copyCfg (some CopyLabel.scan) none (u ++ Γ'.ket :: v) [] [])
      (some (copyCfg none none (dupPrefix Γ'.ket (u ++ Γ'.ket :: v)) [] []))
      (3 * (u ++ Γ'.ket :: v).length + 3) := by
  let w := u ++ [Γ'.ket]
  have hscan : EvalsToInTime copyMachine.step
      (copyCfg (some CopyLabel.scan) none (u ++ Γ'.ket :: v) [] [])
      (some (copyCfg (some CopyLabel.restore1) (some Γ'.ket) v
        (List.reverse w) (List.reverse w))) w.length := by
    simpa [w] using copyMachine_scan_sep u h none v [] []
  have hrest1 := copyMachine_restore1 (some Γ'.ket) v
    (List.reverse w) (List.reverse w)
  have h12 : EvalsToInTime copyMachine.step
      (copyCfg (some CopyLabel.scan) none (u ++ Γ'.ket :: v) [] [])
      (some (copyCfg (some CopyLabel.restore2) none
        (List.reverse (List.reverse w) ++ v) [] (List.reverse w)))
      (w.length + ((List.reverse w).length + 1)) := by
    have hraw := EvalsToInTime.trans copyMachine.step w.length
      ((List.reverse w).length + 1)
      (copyCfg (some CopyLabel.scan) none (u ++ Γ'.ket :: v) [] [])
      (copyCfg (some CopyLabel.restore1) (some Γ'.ket) v
        (List.reverse w) (List.reverse w))
      (some (copyCfg (some CopyLabel.restore2) none
        (List.reverse (List.reverse w) ++ v) [] (List.reverse w))) hscan hrest1
    simpa [Nat.add_comm] using hraw
  have hrest2 := copyMachine_restore2 none
    (List.reverse (List.reverse w) ++ v) [] (List.reverse w)
  have hcomp : EvalsToInTime copyMachine.step
      (copyCfg (some CopyLabel.scan) none (u ++ Γ'.ket :: v) [] [])
      (some (copyCfg none none
        (List.reverse (List.reverse w) ++ (List.reverse (List.reverse w) ++ v)) [] []))
      (w.length + ((List.reverse w).length + 1) + ((List.reverse w).length + 1)) := by
    have hraw := EvalsToInTime.trans copyMachine.step
      (w.length + ((List.reverse w).length + 1)) ((List.reverse w).length + 1)
      (copyCfg (some CopyLabel.scan) none (u ++ Γ'.ket :: v) [] [])
      (copyCfg (some CopyLabel.restore2) none
        (List.reverse (List.reverse w) ++ v) [] (List.reverse w))
      (some (copyCfg none none
        (List.reverse (List.reverse w) ++ (List.reverse (List.reverse w) ++ v)) [] []))
      h12 hrest2
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hraw
  have hle : w.length + ((List.reverse w).length + 1) +
      ((List.reverse w).length + 1) ≤ 3 * (u ++ Γ'.ket :: v).length + 3 := by
    simp [w, List.length_reverse]
    omega
  have hw := evalsToInTime_weaken hcomp hle
  rw [dupPrefix_append_sep Γ'.ket u v h]
  simpa [w, List.append_assoc, List.reverse_reverse] using hw

/-- 输入不含 `ket` 时，复制前缀机器把整个词复制一次。 -/
def copyMachine_outputs_of_no_sep (l : List Γ') (h : Γ'.ket ∉ l) :
    EvalsToInTime copyMachine.step
      (copyCfg (some CopyLabel.scan) none l [] [])
      (some (copyCfg none none (dupPrefix Γ'.ket l) [] []))
      (3 * l.length + 3) := by
  have hscan : EvalsToInTime copyMachine.step
      (copyCfg (some CopyLabel.scan) none l [] [])
      (some (copyCfg (some CopyLabel.restore1) none []
        (List.reverse l) (List.reverse l))) (l.length + 1) := by
    simpa [List.append_nil] using copyMachine_scan_no_sep l h none [] []
  have hrest1 := copyMachine_restore1 none [] (List.reverse l) (List.reverse l)
  have h12 : EvalsToInTime copyMachine.step
      (copyCfg (some CopyLabel.scan) none l [] [])
      (some (copyCfg (some CopyLabel.restore2) none
        (List.reverse (List.reverse l) ++ []) [] (List.reverse l)))
      (l.length + 1 + ((List.reverse l).length + 1)) := by
    have hraw := EvalsToInTime.trans copyMachine.step (l.length + 1)
      ((List.reverse l).length + 1)
      (copyCfg (some CopyLabel.scan) none l [] [])
      (copyCfg (some CopyLabel.restore1) none [] (List.reverse l) (List.reverse l))
      (some (copyCfg (some CopyLabel.restore2) none
        (List.reverse (List.reverse l) ++ []) [] (List.reverse l))) hscan hrest1
    simpa [Nat.add_comm] using hraw
  have hrest2 := copyMachine_restore2 none
    (List.reverse (List.reverse l) ++ []) [] (List.reverse l)
  have hcomp : EvalsToInTime copyMachine.step
      (copyCfg (some CopyLabel.scan) none l [] [])
      (some (copyCfg none none
        (List.reverse (List.reverse l) ++
          (List.reverse (List.reverse l) ++ [])) [] []))
      (l.length + 1 + ((List.reverse l).length + 1) +
        ((List.reverse l).length + 1)) := by
    have hraw := EvalsToInTime.trans copyMachine.step
      (l.length + 1 + ((List.reverse l).length + 1))
      ((List.reverse l).length + 1)
      (copyCfg (some CopyLabel.scan) none l [] [])
      (copyCfg (some CopyLabel.restore2) none
        (List.reverse (List.reverse l) ++ []) [] (List.reverse l))
      (some (copyCfg none none
        (List.reverse (List.reverse l) ++
          (List.reverse (List.reverse l) ++ [])) [] [])) h12 hrest2
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hraw
  rw [dupPrefix_of_not_mem Γ'.ket l h]
  have htime : l.length + (l.length + (l.length + 3)) = 3 * l.length + 3 := by
    omega
  simpa [List.reverse_reverse, List.append_assoc, List.length_reverse,
    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, htime] using hcomp

/-- 复制前缀机器对任意输入词 `l` 输出 `dupPrefix Γ'.ket l`，时间为 `3| l |+3`。 -/
noncomputable def copyMachine_outputsInTime (l : List Γ') :
    EvalsToInTime copyMachine.step
      (copyCfg (some CopyLabel.scan) none l [] [])
      (some (copyCfg none none (dupPrefix Γ'.ket l) [] []))
      (3 * l.length + 3) := by
  classical
  by_cases h : Γ'.ket ∈ l
  · let hex := exists_append_of_mem Γ'.ket h
    let u := Classical.choose hex
    let hv := Classical.choose_spec hex
    let v := Classical.choose hv
    let huv := Classical.choose_spec hv
    have hu : Γ'.ket ∉ u := huv.1
    have hl : l = u ++ Γ'.ket :: v := huv.2
    have h1 := copyMachine_outputs_of_append u hu v
    simpa [hl] using h1
  · exact copyMachine_outputs_of_no_sep l h

/-- 复制前缀机器的 `TM2OutputsInTime` 封装。 -/
noncomputable def copyMachine_tmOutputsInTime (l : List Γ') :
    Turing.TM2OutputsInTime copyMachine l (some (dupPrefix Γ'.ket l))
      (3 * l.length + 3) := by
  have h := copyMachine_outputsInTime l
  simpa [Turing.TM2OutputsInTime, copyCfg_init, copyCfg_halt] using h

/-- 复制前缀机器的时间多项式。 -/
noncomputable def copyTime : Polynomial ℕ :=
  Polynomial.C 3 * Polynomial.X + Polynomial.C 3

theorem copyTime_eval (n : ℕ) : copyTime.eval n = 3 * n + 3 := by
  simp [copyTime]

/-- 复制前缀机器作为 `Γ'` 词上的多项式时间图灵机证书。 -/
noncomputable def copyPrefixPolyTime :
    Turing.TM2ComputableInPolyTime
      (id : List Γ' → List Γ') (id : List Γ' → List Γ')
      (dupPrefix Γ'.ket) where
  tm := copyMachine
  inputAlphabet := Equiv.refl Γ'
  outputAlphabet := Equiv.refl Γ'
  time := copyTime
  outputsFun := fun l => by
    simpa [copyTime] using copyMachine_tmOutputsInTime l

/-- 把 `Γ'` 词上的多项式时间机器证书提升为任意编码类型之间的证书。

只要语义映射与词映射在编码层交换，机器本身和多项式时间界都可以原样复用。 -/
def liftWordPolyTime {α β : Type} (eα : α → List Γ') (eβ : β → List Γ')
    (f : α → β) (wordMap : List Γ' → List Γ')
    (cert : Turing.TM2ComputableInPolyTime
      (id : List Γ' → List Γ') (id : List Γ' → List Γ') wordMap)
    (comm : ∀ a, wordMap (eα a) = eβ (f a)) :
    Turing.TM2ComputableInPolyTime eα eβ f where
  tm := cert.tm
  inputAlphabet := cert.inputAlphabet
  outputAlphabet := cert.outputAlphabet
  time := cert.time
  outputsFun := fun a => by
    simpa [comm a] using cert.outputsFun (eα a)

end Q1.Tools.Complexity
