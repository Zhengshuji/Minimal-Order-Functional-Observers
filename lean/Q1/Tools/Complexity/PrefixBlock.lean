import Mathlib.Computability.Encoding

/-!
`Q1/Tools/Complexity/PrefixBlock.lean`

与具体问题无关的前缀块词函数：在 `Γ'` 词上按第一个 `ket` 切分，
实现“复制前缀块”与“删除前缀块”。后续的 TM2 机器应当计算这里的
`dupPrefix` 与 `dropPrefix`。
-/

namespace Q1.Tools.Complexity

open Computability

/-- 按第一个分隔符切分：若存在分隔符，返回“含分隔符的前缀”和其余后缀。 -/
def splitPrefix (sep : Γ') : List Γ' → List Γ' × List Γ'
  | [] => ([], [])
  | x :: xs =>
      if x = sep then ([x], xs)
      else
        let p := splitPrefix sep xs
        (x :: p.1, p.2)

/-- 复制第一个含分隔符的前缀块；无分隔符时复制整个词，空词仍为空。 -/
def dupPrefix (sep : Γ') (l : List Γ') : List Γ' :=
  let p := splitPrefix sep l
  p.1 ++ l

/-- 删除第一个含分隔符的前缀块；无分隔符时返回空词。 -/
def dropPrefix (sep : Γ') (l : List Γ') : List Γ' :=
  (splitPrefix sep l).2

theorem splitPrefix_append_of_not_mem (sep : Γ') (u v : List Γ') (h : sep ∉ u) :
    splitPrefix sep (u ++ sep :: v) = (u ++ [sep], v) := by
  induction u with
  | nil =>
      simp [splitPrefix]
  | cons x xs ih =>
      have hx : x ≠ sep := by
        intro hx
        exact h (by simp [hx])
      have hxs : sep ∉ xs := by
        intro hm
        exact h (by simp [hm])
      simp [splitPrefix, hx, ih hxs]

/-- 复制前缀块后的规范形式。 -/
theorem dupPrefix_append_sep (sep : Γ') (u v : List Γ') (h : sep ∉ u) :
    dupPrefix sep (u ++ sep :: v) = u ++ sep :: (u ++ sep :: v) := by
  unfold dupPrefix
  rw [splitPrefix_append_of_not_mem sep u v h]
  simp [List.append_assoc]

/-- 删除第一个前缀块后的规范形式。 -/
theorem dropPrefix_append_sep (sep : Γ') (u v : List Γ') (h : sep ∉ u) :
    dropPrefix sep (u ++ sep :: v) = v := by
  unfold dropPrefix
  rw [splitPrefix_append_of_not_mem sep u v h]

/-- 不含分隔符时，`splitPrefix` 返回整个词和空后缀。 -/
theorem splitPrefix_of_not_mem (sep : Γ') (l : List Γ') (h : sep ∉ l) :
    splitPrefix sep l = (l, []) := by
  induction l with
  | nil => simp [splitPrefix]
  | cons x xs ih =>
      have hx : x ≠ sep := by
        intro hx
        exact h (by simp [hx])
      have hxs : sep ∉ xs := by
        intro hm
        exact h (by simp [hm])
      have hsplit := ih hxs
      simp [splitPrefix, hx, hsplit]

theorem dupPrefix_of_not_mem (sep : Γ') (l : List Γ') (h : sep ∉ l) :
    dupPrefix sep l = l ++ l := by
  unfold dupPrefix
  rw [splitPrefix_of_not_mem sep l h]

/-- 含分隔符的词可唯一地拆成“不含分隔符的前缀 + 分隔符 + 后缀”。 -/
theorem exists_append_of_mem (sep : Γ') {l : List Γ'} (h : sep ∈ l) :
    ∃ u v : List Γ', sep ∉ u ∧ l = u ++ sep :: v := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
      by_cases hx : x = sep
      · subst x
        exact ⟨[], xs, by simp, rfl⟩
      · have hsx : sep ≠ x := by
          intro h'
          exact hx h'.symm
        have hmem : sep ∈ xs := by
          rcases List.mem_cons.mp h with h' | h'
          · exact absurd h' hsx
          · exact h'
        rcases ih hmem with ⟨u, v, hu, hl⟩
        exact ⟨x :: u, v, by simp [hx, hsx, hu], by simp [hl]⟩

theorem dropPrefix_nil (sep : Γ') : dropPrefix sep [] = [] := by
  simp [dropPrefix, splitPrefix]

theorem dropPrefix_cons_sep (sep : Γ') (xs : List Γ') :
    dropPrefix sep (sep :: xs) = xs := by
  simp [dropPrefix, splitPrefix]

theorem dropPrefix_cons_of_ne (sep : Γ') {x : Γ'} (xs : List Γ') (hx : x ≠ sep) :
    dropPrefix sep (x :: xs) = dropPrefix sep xs := by
  simp [dropPrefix, splitPrefix, hx]

/-- 若无分隔符，`dropPrefix` 为空词。 -/
theorem dropPrefix_of_not_mem (sep : Γ') (l : List Γ') (h : sep ∉ l) :
    dropPrefix sep l = [] := by
  induction l with
  | nil => simp [dropPrefix, splitPrefix]
  | cons x xs ih =>
      have hx : x ≠ sep := by
        intro hx
        exact h (by simp [hx])
      have hxs : sep ∉ xs := by
        intro hm
        exact h (by simp [hm])
      have hsplit : (splitPrefix sep xs).2 = [] := by
        simpa [dropPrefix] using ih hxs
      simp [dropPrefix, splitPrefix, hx, hsplit]

end Q1.Tools.Complexity
