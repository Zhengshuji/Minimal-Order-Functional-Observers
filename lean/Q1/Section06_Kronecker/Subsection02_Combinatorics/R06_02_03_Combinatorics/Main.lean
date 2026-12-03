import Mathlib

/-! 前缀状态、合法后缀与最大末项压缩。 -/

namespace Q1.Section06_Kronecker.Subsection02_Combinatorics.DegreeCompression

structure PrefixState where
  count : ℕ
  lastDegree : ℕ
  totalDegree : ℕ
  deriving DecidableEq

def PrefixState.extend (s : PrefixState) (e : ℕ) : PrefixState :=
  ⟨s.count + 1, e, s.totalDegree + e⟩

theorem extension_weight (s : PrefixState) (e : ℕ) :
    (s.extend e).totalDegree + (s.extend e).count =
      s.totalDegree + s.count + (e + 1) := by simp [PrefixState.extend]; omega

/-- 后续每一步只依赖降序约束及新状态的列数、累计次数与末项。 -/
def LegalSuffix (test : ℕ → ℕ → ℕ → Prop) (s : PrefixState) : List ℕ → Prop
  | [] => True
  | e :: tail => e ≤ s.lastDegree ∧ test (s.count + 1) (s.totalDegree + e) e ∧
      LegalSuffix test (s.extend e) tail

/-- 在列数和累计次数相同时，较大的末项接纳较小末项的全部合法后缀。 -/
theorem legalSuffix_of_le_last (test : ℕ → ℕ → ℕ → Prop) {s t : PrefixState}
    (hc : s.count = t.count) (hd : s.totalDegree = t.totalDegree)
    (hl : s.lastDegree ≤ t.lastDegree) (tail : List ℕ) :
    LegalSuffix test s tail → LegalSuffix test t tail := by
  cases tail with
  | nil => exact id
  | cons e rest =>
    rintro ⟨he, ht, hr⟩
    have same : s.extend e = t.extend e := by simp [PrefixState.extend, hc, hd]
    exact ⟨he.trans hl, by simpa [hc, hd] using ht, same ▸ hr⟩


/-- 一步合法性：非增、列数未超、累计次数未超、前缀判据成立。 -/
def Allowed (test : ℕ → ℕ → ℕ → Prop) (maxCount budget : ℕ)
    (s : PrefixState) (e : ℕ) : Prop :=
  e ≤ s.lastDegree ∧ s.count < maxCount ∧ s.totalDegree + e ≤ budget ∧
    test (s.count + 1) (s.totalDegree + e) e

/-- 从状态 `s` 出发的完整可行延拓（DP 路径）。 -/
def Reachable (test : ℕ → ℕ → ℕ → Prop) (maxCount budget : ℕ)
    (s : PrefixState) : List ℕ → Prop
  | [] => True
  | e :: rest => Allowed test maxCount budget s e ∧
      Reachable test maxCount budget (s.extend e) rest

/-- **结论 69(d)（抽象支配引理）**：同一列数、同一累计次数下，末项较大的状态
接受末项较小状态的全部延拓。 -/
theorem reachable_of_le_last (test : ℕ → ℕ → ℕ → Prop) (maxCount budget : ℕ)
    {s t : PrefixState} (hc : s.count = t.count) (hd : s.totalDegree = t.totalDegree)
    (hl : s.lastDegree ≤ t.lastDegree) (l : List ℕ) :
    Reachable test maxCount budget s l → Reachable test maxCount budget t l := by
  induction l generalizing s t with
  | nil => intro _; trivial
  | cons e rest ih =>
    rintro ⟨ha, hr⟩
    have he : e ≤ t.lastDegree := ha.1.trans hl
    have hcount : t.count < maxCount := by simpa [hc] using ha.2.1
    have htotal : t.totalDegree + e ≤ budget := by simpa [hd] using ha.2.2.1
    have htest : test (t.count + 1) (t.totalDegree + e) e := by
      simpa [hc, hd] using ha.2.2.2
    have hsame : s.extend e = t.extend e := by simp [PrefixState.extend, hc, hd]
    exact ⟨⟨he, hcount, htotal, htest⟩, hsame ▸ hr⟩

/-- **结论 69(b)（同状态合并）**：到达同一状态的两条路径有相同的延拓集合。 -/
theorem reachable_congr (test : ℕ → ℕ → ℕ → Prop) (maxCount budget : ℕ)
    {s t : PrefixState} (h : s = t) (l : List ℕ) :
    Reachable test maxCount budget s l ↔ Reachable test maxCount budget t l := by
  rw [h]

end Q1.Section06_Kronecker.Subsection02_Combinatorics.DegreeCompression

