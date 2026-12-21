import Mathlib

/-!
# Correctness of the finite splitting-type table

The algebraic prefix test is supplied as a Boolean function of the new
length, last degree, and degree sum. This file verifies retention of one
valid path per state and preservation of all attainable source dimensions.
-/

namespace Q1.Section04_KroneckerDynamicProgramming.Subsection04_DynamicProgrammingAndRowSlot.BasicDynamicProgramming.PinnedDP

structure State where
  count : ℕ
  last : ℕ
  total : ℕ
  deriving DecidableEq

structure Entry where
  state : State
  reversed : List ℕ

structure Config where
  maxDegree : ℕ
  maxCount : ℕ
  degreeBudget : ℕ
  prefixOK : ℕ → ℕ → ℕ → Bool

def initial (cfg : Config) : Entry :=
  ⟨⟨0, cfg.maxDegree, 0⟩, []⟩

def advance (s : State) (e : ℕ) : State :=
  ⟨s.count + 1, e, s.total + e⟩

def extend (entry : Entry) (e : ℕ) : Entry :=
  ⟨advance entry.state e, e :: entry.reversed⟩

def Allowed (cfg : Config) (s : State) (e : ℕ) : Prop :=
  e ≤ s.last ∧ s.count < cfg.maxCount ∧ s.total + e ≤ cfg.degreeBudget ∧
    cfg.prefixOK (s.count + 1) e (s.total + e) = true

instance (cfg : Config) (s : State) (e : ℕ) : Decidable (Allowed cfg s e) := by
  unfold Allowed
  infer_instance

/-- A legal degree list together with its state and reverse list for readback. -/
inductive Valid (cfg : Config) : ℕ → Entry → Prop
  | start : Valid cfg 0 (initial cfg)
  | step {j : ℕ} {entry : Entry} {e : ℕ} :
      Valid cfg j entry → e ≤ cfg.maxDegree → Allowed cfg entry.state e →
      Valid cfg (j + 1) (extend entry e)

def candidates (cfg : Config) (rows : List Entry) : List Entry :=
  rows.flatMap fun entry =>
    ((List.range (cfg.maxDegree + 1)).filter fun e => decide (Allowed cfg entry.state e)).map
      (extend entry)

theorem mem_candidates {cfg : Config} {rows : List Entry} {entry : Entry} :
    entry ∈ candidates cfg rows ↔
      ∃ old ∈ rows, ∃ e, (e ≤ cfg.maxDegree ∧ Allowed cfg old.state e) ∧ extend old e = entry := by
  simp [candidates, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range]

/-- Keep one entry for each state, giving preference to the rightmost entry. -/
def merge : List Entry → List Entry
  | [] => []
  | entry :: rows =>
      let kept := merge rows
      if entry.state ∈ kept.map Entry.state then kept else entry :: kept

theorem mem_of_mem_merge {entry : Entry} {rows : List Entry} (h : entry ∈ merge rows) :
    entry ∈ rows := by
  induction rows with
  | nil => simp [merge] at h
  | cons head tail ih =>
      by_cases hd : head.state ∈ (merge tail).map Entry.state
      · exact List.mem_cons_of_mem _ (ih (by simpa [merge, hd] using h))
      · have h' : entry ∈ head :: merge tail := by simpa [merge, hd] using h
        rcases List.mem_cons.mp h' with hEq | hTail
        · subst entry
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih hTail)

theorem mem_merge_states {s : State} {rows : List Entry} :
    s ∈ (merge rows).map Entry.state ↔ s ∈ rows.map Entry.state := by
  induction rows generalizing s with
  | nil => simp [merge]
  | cons head tail ih =>
      by_cases hd : head.state ∈ (merge tail).map Entry.state
      · have ht := (ih (s := head.state)).mp hd
        have hmerge : merge (head :: tail) = merge tail := by simp [merge, hd]
        rw [hmerge, List.map_cons, List.mem_cons, ih]
        exact ⟨Or.inr, fun h => h.elim (fun eq => eq.symm ▸ ht) id⟩
      · simp [merge, hd, ih]

def table (cfg : Config) : ℕ → List Entry
  | 0 => [initial cfg]
  | j + 1 => merge (candidates cfg (table cfg j))

/-- Every stored reverse list gives a valid readback. -/
theorem table_sound {cfg : Config} {j : ℕ} {entry : Entry}
    (h : entry ∈ table cfg j) : Valid cfg j entry := by
  induction j generalizing entry with
  | zero =>
      have he : entry = initial cfg := by simpa [table] using h
      subst entry
      exact Valid.start
  | succ j ih =>
      have h' : entry ∈ merge (candidates cfg (table cfg j)) := h
      obtain ⟨old, hold, e, ⟨he, ha⟩, rfl⟩ :=
        mem_candidates.mp (mem_of_mem_merge h')
      exact Valid.step (ih hold) he ha

/-- Merging can replace a path, but retains its final state. -/
theorem table_complete {cfg : Config} {j : ℕ} {entry : Entry}
    (h : Valid cfg j entry) : entry.state ∈ (table cfg j).map Entry.state := by
  induction h with
  | start => simp [table]
  | @step j old e _ he ha ih =>
      obtain ⟨rep, hrep, hstate⟩ := List.mem_map.mp ih
      have har : Allowed cfg rep.state e := by rw [hstate]; exact ha
      have hc : extend rep e ∈ candidates cfg (table cfg j) :=
        mem_candidates.mpr ⟨rep, hrep, e, ⟨he, har⟩, rfl⟩
      apply mem_merge_states.mpr
      exact List.mem_map.mpr ⟨extend rep e, hc, congrArg (fun s => advance s e) hstate⟩

theorem table_state_iff {cfg : Config} {j : ℕ} {s : State} :
    s ∈ (table cfg j).map Entry.state ↔ ∃ entry, Valid cfg j entry ∧ entry.state = s := by
  constructor
  · intro h
    obtain ⟨entry, he, hs⟩ := List.mem_map.mp h
    exact ⟨entry, table_sound he, hs⟩
  · rintro ⟨entry, he, rfl⟩
    exact table_complete he

/-- The readback length and sum agree with its table key. -/
theorem Valid.tally {cfg : Config} {j : ℕ} {entry : Entry}
    (h : Valid cfg j entry) :
    entry.state.count = j ∧ entry.reversed.length = j ∧ entry.state.total = entry.reversed.sum := by
  induction h with
  | start => simp [initial]
  | @step j old e _ _ _ ih =>
      obtain ⟨hc, hl, hs⟩ := ih
      simp [extend, advance, hc, hl, hs, Nat.add_comm]

/-- The dimension represented by a reachable state. -/
def sourceDim (sourceSize : ℕ) (s : State) : ℕ :=
  sourceSize - (s.total + s.count)

theorem table_dimension_iff {cfg : Config} {j sourceSize w : ℕ} :
    w ∈ (table cfg j).map (fun entry => sourceDim sourceSize entry.state) ↔
      ∃ entry, Valid cfg j entry ∧ sourceDim sourceSize entry.state = w := by
  constructor
  · intro h
    obtain ⟨entry, he, hw⟩ := List.mem_map.mp h
    exact ⟨entry, table_sound he, hw⟩
  · rintro ⟨entry, he, hw⟩
    obtain ⟨rep, hr, hs⟩ := List.mem_map.mp (table_complete he)
    exact List.mem_map.mpr ⟨rep, hr, (congrArg (sourceDim sourceSize) hs).trans hw⟩

/-- Reversed prefixes are suffixes of the stored list. -/
def ReadbackOK (cfg : Config) : List ℕ → Prop
  | [] => True
  | e :: previous =>
      ReadbackOK cfg previous ∧ e ≤ cfg.maxDegree ∧
        e ≤ previous.headD cfg.maxDegree ∧ previous.length < cfg.maxCount ∧
        previous.sum + e ≤ cfg.degreeBudget ∧
        cfg.prefixOK (previous.length + 1) e (previous.sum + e) = true

def entryOf (cfg : Config) (degrees : List ℕ) : Entry :=
  ⟨⟨degrees.length, degrees.headD cfg.maxDegree, degrees.sum⟩, degrees⟩

private theorem entryOf_cons (cfg : Config) (e : ℕ) (degrees : List ℕ) :
    entryOf cfg (e :: degrees) = extend (entryOf cfg degrees) e := by
  simp [entryOf, extend, advance, Nat.add_comm]

theorem Valid.readback {cfg : Config} {j : ℕ} {entry : Entry}
    (h : Valid cfg j entry) :
    entry = entryOf cfg entry.reversed ∧ ReadbackOK cfg entry.reversed := by
  induction h with
  | start => exact ⟨rfl, True.intro⟩
  | @step j old e _ he ha ih =>
      obtain ⟨hentry, hread⟩ := ih
      constructor
      · change extend old e = entryOf cfg (e :: old.reversed)
        rw [entryOf_cons]
        exact congrArg (fun row => extend row e) hentry
      · change ReadbackOK cfg (e :: old.reversed)
        have hstate : old.state = (entryOf cfg old.reversed).state := congrArg Entry.state hentry
        have hallowed : Allowed cfg (entryOf cfg old.reversed).state e := by
          rw [← hstate]
          exact ha
        exact ⟨hread, he, hallowed⟩

theorem valid_of_readback {cfg : Config} {degrees : List ℕ}
    (h : ReadbackOK cfg degrees) : Valid cfg degrees.length (entryOf cfg degrees) := by
  induction degrees with
  | nil => exact Valid.start
  | cons e previous ih =>
      obtain ⟨hprev, he, ha⟩ := h
      rw [entryOf_cons]
      exact Valid.step (ih hprev) he ha

/-- The attainable dimensions depend exactly on the legal degree lists. -/
theorem table_readback_dimension_iff {cfg : Config} {j sourceSize w : ℕ} :
    w ∈ (table cfg j).map (fun entry => sourceDim sourceSize entry.state) ↔
      ∃ degrees : List ℕ, degrees.length = j ∧ ReadbackOK cfg degrees ∧
        sourceSize - (degrees.sum + degrees.length) = w := by
  rw [table_dimension_iff]
  constructor
  · rintro ⟨row, hvalid, hw⟩
    obtain ⟨hc, hl, hs⟩ := hvalid.tally
    exact ⟨row.reversed, hl, hvalid.readback.2, by simpa [sourceDim, hc, hl, hs] using hw⟩
  · rintro ⟨degrees, rfl, hread, hw⟩
    exact ⟨entryOf cfg degrees, valid_of_readback hread, hw⟩

/-- The prefix test from the paper, with its three numeric profiles supplied. -/
def splittingConfig (b aMax aSum : ℕ) (capacity genericRank detDegree : ℕ → ℕ) : Config :=
  ⟨aMax, b, aSum, fun j e s => decide (j ≤ capacity e ∧ (genericRank e = j → s = detDegree e))⟩

theorem Valid.bounded {cfg : Config} {j : ℕ} {entry : Entry} (h : Valid cfg j entry) :
    entry.state.count ≤ cfg.maxCount ∧ entry.state.total ≤ cfg.degreeBudget := by
  cases h with
  | start => simp [initial]
  | step _ _ ha => exact ⟨Nat.succ_le_of_lt ha.2.1, ha.2.2.1⟩

/-- With the paper's source size the natural-number subtraction is exact. -/
theorem Valid.sourceDim_exact {cfg : Config} {j : ℕ} {entry : Entry}
    (h : Valid cfg j entry) :
    sourceDim (cfg.degreeBudget + cfg.maxCount) entry.state +
      (entry.state.total + entry.state.count) = cfg.degreeBudget + cfg.maxCount := by
  obtain ⟨hc, hs⟩ := h.bounded
  exact Nat.sub_add_cancel (Nat.add_le_add hs hc)

/-- One transition implements the numerical prefix test including the
tight-prefix determinant equality. -/
theorem splittingConfig_allowed_iff (b aMax aSum : ℕ)
    (capacity genericRank detDegree : ℕ → ℕ) (s : State) (e : ℕ) :
    Allowed (splittingConfig b aMax aSum capacity genericRank detDegree) s e ↔
      e ≤ s.last ∧ s.count < b ∧ s.total + e ≤ aSum ∧
      s.count + 1 ≤ capacity e ∧
      (genericRank e = s.count + 1 → s.total + e = detDegree e) := by
  simp only [Allowed, splittingConfig, decide_eq_true_eq, and_assoc]

end Q1.Section04_KroneckerDynamicProgramming.Subsection04_DynamicProgrammingAndRowSlot.BasicDynamicProgramming.PinnedDP

