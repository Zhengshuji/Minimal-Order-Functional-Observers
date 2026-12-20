import Mathlib
import Q1.Section04_KroneckerDynamicProgramming.Subsection01_KroneckerDecomposition.R04_01_01_KroneckerDecomposition.RightBlockChain

namespace Q1.Section04_KroneckerDynamicProgramming.Subsection01_KroneckerDecomposition.KroneckerDecomposition.RightBlockModel

open Module
open Q1.Section04_KroneckerDynamicProgramming.Subsection01_KroneckerDecomposition.KroneckerDecomposition.RightBlockChain

variable {K : Type*} [Field K]

/-- `L_a` 模型块：前 `n` 个坐标之外为零的子空间。 -/
def modelChain (a n : ℕ) : Submodule K (Fin (a + 1) → K) where
  carrier := {x | ∀ i : Fin (a + 1), n ≤ i.val → x i = 0}
  zero_mem' := by intro i _; simp
  add_mem' := by
    intro x y hx hy i hi
    simp [hx i hi, hy i hi]
  smul_mem' := by
    intro c x hx i hi
    simp [hx i hi]

lemma mem_modelChain {a n : ℕ} {x : Fin (a + 1) → K} :
    x ∈ modelChain (K := K) a n ↔ ∀ i : Fin (a + 1), n ≤ i.val → x i = 0 :=
  Iff.rfl

lemma modelChain_mono (a : ℕ) : Monotone (modelChain (K := K) a) := by
  intro m n hmn x hx i hi
  exact hx i (le_trans hmn hi)

lemma modelChain_zero (a : ℕ) : modelChain (K := K) a 0 = ⊥ := by
  ext x
  rw [mem_modelChain, Submodule.mem_bot]
  constructor
  · intro h
    funext i
    exact h i (Nat.zero_le _)
  · intro h i _
    rw [h]
    simp

lemma modelChain_eq_top {a n : ℕ} (hn : a + 1 ≤ n) : modelChain (K := K) a n = ⊤ := by
  ext x
  rw [mem_modelChain]
  constructor
  · intro _; trivial
  · intro _ i hi
    exact absurd hi (by omega)

lemma modelChain_ne_bot {a n : ℕ} (hn : 1 ≤ n) : modelChain (K := K) a n ≠ ⊥ := by
  intro h
  have hmem : (Pi.single (0 : Fin (a + 1)) (1 : K)) ∈ modelChain (K := K) a n := by
    rw [mem_modelChain]
    intro i hi
    have hi0 : i ≠ 0 := by
      intro h0
      subst h0
      simp at hi
      omega
    rw [Pi.single_eq_of_ne (by simpa using hi0)]
  rw [h, Submodule.mem_bot] at hmem
  have := congrFun hmem 0
  simp at this

lemma modelChain_eq_bot_iff {a n : ℕ} :
    modelChain (K := K) a n = ⊥ ↔ n = 0 := by
  constructor
  · intro h
    by_contra hn
    exact modelChain_ne_bot (K := K) (by omega) h
  · intro h
    subst h
    exact modelChain_zero a

def modelA (a : ℕ) : (Fin (a + 1) → K) →ₗ[K] (Fin a → K) where
  toFun x i := x i.succ
  map_add' x y := by funext i; rfl
  map_smul' c x := by funext i; rfl

def modelB (a : ℕ) : (Fin (a + 1) → K) →ₗ[K] (Fin a → K) where
  toFun x i := x i.castSucc
  map_add' x y := by funext i; rfl
  map_smul' c x := by funext i; rfl

@[simp] lemma modelA_apply {a : ℕ} (x : Fin (a + 1) → K) (i : Fin a) :
    modelA (K := K) a x i = x i.succ := rfl

@[simp] lemma modelB_apply {a : ℕ} (x : Fin (a + 1) → K) (i : Fin a) :
    modelB (K := K) a x i = x i.castSucc := rfl

def shiftUp (a : ℕ) (x : Fin (a + 1) → K) : Fin (a + 1) → K :=
  fun j => if h : j.val < a then x ⟨j.val + 1, by omega⟩ else 0

lemma shiftUp_apply_lt {a : ℕ} (x : Fin (a + 1) → K) (j : Fin (a + 1))
    (h : j.val < a) : shiftUp a x j = x ⟨j.val + 1, by omega⟩ := by
  simp only [shiftUp]
  rw [dif_pos h]

lemma shiftUp_apply_ge {a : ℕ} (x : Fin (a + 1) → K) (j : Fin (a + 1))
    (h : ¬ j.val < a) : shiftUp a x j = 0 := by
  simp only [shiftUp]
  rw [dif_neg h]

lemma shiftUp_apply_castSucc {a : ℕ} (x : Fin (a + 1) → K) (i : Fin a) :
    shiftUp a x i.castSucc = x i.succ := by
  have h : i.castSucc.val < a := by
    rw [Fin.val_castSucc]
    exact i.isLt
  rw [shiftUp_apply_lt _ _ h]
  congr 1

lemma eq_succ_of_ne_zero {a : ℕ} {i : Fin (a + 1)} (h : i ≠ 0) :
    ∃ j : Fin a, j.succ = i := by
  have hpos : 0 < i.val := by
    rcases Nat.eq_zero_or_pos i.val with h0 | h0
    · exact absurd (Fin.ext h0) h
    · exact h0
  refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
  ext
  rw [Fin.val_succ, Fin.val_mk]
  omega

lemma shiftUp_mem_modelChain {a n : ℕ} {x : Fin (a + 1) → K}
    (hx : x ∈ modelChain (K := K) a (n + 1)) :
    shiftUp a x ∈ modelChain (K := K) a n := by
  rw [mem_modelChain]
  intro j hj
  by_cases h : j.val < a
  · rw [shiftUp_apply_lt _ _ h]
    apply hx
    simp only [Fin.val_mk]
    omega
  · rw [shiftUp_apply_ge _ _ h]

theorem modelChain_succ (a n : ℕ) :
    modelChain (K := K) a (n + 1)
      = Submodule.comap (modelA (K := K) a)
          (Submodule.map (modelB (K := K) a) (modelChain (K := K) a n)) := by
  apply le_antisymm
  · intro x hx
    rw [Submodule.mem_comap, Submodule.mem_map]
    exact ⟨shiftUp a x, shiftUp_mem_modelChain hx, by
      funext i
      rw [modelB_apply, modelA_apply, shiftUp_apply_castSucc]⟩
  · intro x hx
    rw [Submodule.mem_comap, Submodule.mem_map] at hx
    obtain ⟨z, hz, hzx⟩ := hx
    rw [mem_modelChain]
    intro i hi
    have hi0 : i ≠ 0 := by
      intro h0
      rw [h0] at hi
      simp at hi
    obtain ⟨j, hj⟩ := eq_succ_of_ne_zero hi0
    subst hj
    have h1 : modelB (K := K) a z j = modelA (K := K) a x j := by rw [hzx]
    rw [modelB_apply, modelA_apply] at h1
    have h2 : z j.castSucc = 0 := by
      apply hz
      rw [Fin.val_castSucc]
      have := hi
      rw [Fin.val_succ] at this
      omega
    rw [← h1]
    exact h2

theorem rightKernelChain_model (a n : ℕ) :
    rightKernelChain (modelA (K := K) a) (modelB (K := K) a) n = modelChain (K := K) a n := by
  induction n with
  | zero => rw [rightKernelChain, modelChain_zero]
  | succ n ih => rw [rightKernelChain, ih, modelChain_succ]

def extendFn {a n : ℕ} (h : n ≤ a + 1) (y : Fin n → K) : Fin (a + 1) → K :=
  fun i => if hi : i.val < n then y ⟨i.val, hi⟩ else 0

def extend {a n : ℕ} (h : n ≤ a + 1) : (Fin n → K) →ₗ[K] (Fin (a + 1) → K) where
  toFun := extendFn h
  map_add' x y := by
    funext i
    simp only [extendFn, Pi.add_apply]
    split <;> simp
  map_smul' c x := by
    funext i
    simp only [extendFn, Pi.smul_apply]
    split <;> simp

lemma extend_apply_of_lt {a n : ℕ} (h : n ≤ a + 1) (y : Fin n → K) (i : Fin (a + 1))
    (hi : i.val < n) : extend h y i = y ⟨i.val, hi⟩ := by
  simp [extend, extendFn, dif_pos hi]

lemma extend_apply_of_ge {a n : ℕ} (h : n ≤ a + 1) (y : Fin n → K) (i : Fin (a + 1))
    (hi : ¬ i.val < n) : extend h y i = 0 := by
  simp [extend, extendFn, dif_neg hi]

lemma extend_mem {a n : ℕ} (h : n ≤ a + 1) (y : Fin n → K) :
    extend h y ∈ modelChain (K := K) a n := by
  rw [mem_modelChain]
  intro i hi
  exact extend_apply_of_ge h y i (by omega)

lemma extend_injective {a n : ℕ} (h : n ≤ a + 1) : Function.Injective (extend (K := K) h) := by
  intro x y hxy
  funext j
  have := congrFun hxy ⟨j.val, by omega⟩
  rw [extend_apply_of_lt h x ⟨j.val, by omega⟩ j.isLt,
    extend_apply_of_lt h y ⟨j.val, by omega⟩ j.isLt] at this
  exact this

lemma modelChain_le_range {a n : ℕ} (h : n ≤ a + 1) :
    modelChain (K := K) a n ≤ LinearMap.range (extend (K := K) h) := by
  intro x hx
  refine ⟨fun j : Fin n => x ⟨j.val, by omega⟩, ?_⟩
  funext i
  by_cases hi : i.val < n
  · rw [extend_apply_of_lt h _ i hi]
  · rw [extend_apply_of_ge h _ i hi]
    exact (hx i (by omega)).symm

lemma finrank_modelChain_of_le {a n : ℕ} (h : n ≤ a + 1) :
    finrank K (modelChain (K := K) a n) = n := by
  have hrange : LinearMap.range (extend (K := K) h) = modelChain (K := K) a n := by
    apply le_antisymm
    · rintro _ ⟨y, rfl⟩
      exact extend_mem h y
    · exact modelChain_le_range h
  rw [← hrange]
  have hinj : Function.Injective (extend (K := K) h) := extend_injective h
  have hker : LinearMap.ker (extend (K := K) h) = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  have h := LinearMap.finrank_range_add_finrank_ker (extend (K := K) h)
  rw [hker, finrank_bot, add_zero] at h
  rw [h]
  simp

theorem finrank_modelChain (a n : ℕ) :
    finrank K (modelChain (K := K) a n) = min n (a + 1) := by
  by_cases h : n ≤ a + 1
  · rw [finrank_modelChain_of_le h, min_eq_left h]
  · rw [modelChain_eq_top (by omega), finrank_top, min_eq_right (by omega)]
    simp

/-- 多块直和的链子空间：逐块 `modelChain`。 -/
def sumChain (a : ι → ℕ) (n : ℕ) :
    Submodule K ((i : ι) → Fin (a i + 1) → K) :=
  Submodule.pi Set.univ (fun i => modelChain (K := K) (a i) n)

lemma mem_sumChain {a : ι → ℕ} {n : ℕ} {x : (i : ι) → Fin (a i + 1) → K} :
    x ∈ sumChain (K := K) a n ↔ ∀ i, x i ∈ modelChain (K := K) (a i) n := by
  simp [sumChain]

/-- 直和链与逐块链的乘积分量的线性等价。 -/
noncomputable def sumChainEquiv (a : ι → ℕ) (n : ℕ) :
    sumChain (K := K) a n ≃ₗ[K] ((i : ι) → modelChain (K := K) (a i) n) where
  toFun x i := ⟨x.val i, (mem_sumChain.mp x.2) i⟩
  invFun y := ⟨fun i => (y i).val, by
    rw [mem_sumChain]
    intro i
    exact (y i).2⟩
  left_inv x := by
    ext i
    rfl
  right_inv y := by
    ext i
    rfl
  map_add' x y := by
    ext i
    rfl
  map_smul' c x := by
    ext i
    rfl

theorem finrank_sumChain [Fintype ι] (a : ι → ℕ) (n : ℕ) :
    finrank K (sumChain (K := K) a n) = ∑ i, min n (a i + 1) := by
  rw [(sumChainEquiv (K := K) a n).finrank_eq, Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl (fun i _ => finrank_modelChain (a i) n)

lemma sum_sub_sum_eq_sum_sub [DecidableEq ι] (f g : ι → ℕ) (s : Finset ι) (h : ∀ i ∈ s, g i ≤ f i) :
    (∑ i ∈ s, f i) - (∑ i ∈ s, g i) = ∑ i ∈ s, (f i - g i) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
      have h1 : g a ≤ f a := h a (Finset.mem_insert_self a s)
      have h2 : ∀ i ∈ s, g i ≤ f i := fun i hi => h i (Finset.mem_insert_of_mem hi)
      have hS : (∑ i ∈ s, g i) ≤ ∑ i ∈ s, f i := Finset.sum_le_sum h2
      have ih' := ih h2
      omega

lemma min_sub_min_pred (a j : ℕ) (hj : 1 ≤ j) :
    min j (a + 1) - min (j - 1) (a + 1) = if j - 1 ≤ a then 1 else 0 := by
  by_cases h : j - 1 ≤ a
  · rw [if_pos h]
    have h1 : min j (a + 1) = j := Nat.min_eq_left (by omega)
    have h2 : min (j - 1) (a + 1) = j - 1 := Nat.min_eq_left (by omega)
    omega
  · rw [if_neg h]
    have h1 : min j (a + 1) = a + 1 := Nat.min_eq_right (by omega)
    have h2 : min (j - 1) (a + 1) = a + 1 := Nat.min_eq_right (by omega)
    omega

lemma sum_min_sub [Fintype ι] [DecidableEq ι] (a : ι → ℕ) {j : ℕ} (hj : 1 ≤ j) :
    (∑ i, (min j (a i + 1) - min (j - 1) (a i + 1)))
      = (Finset.univ.filter (fun i => j - 1 ≤ a i)).card := by
  rw [Finset.sum_congr rfl (fun i _ => min_sub_min_pred (a i) j hj)]
  rw [Finset.card_filter]

theorem sumChain_increment [Fintype ι] [DecidableEq ι] (a : ι → ℕ) {j : ℕ} (hj : 1 ≤ j) :
    finrank K (sumChain (K := K) a j) - finrank K (sumChain (K := K) a (j - 1))
      = (Finset.univ.filter (fun i => j - 1 ≤ a i)).card := by
  rw [finrank_sumChain, finrank_sumChain]
  rw [sum_sub_sum_eq_sum_sub (fun i => min j (a i + 1)) (fun i => min (j - 1) (a i + 1))
    (Finset.univ) (fun i _ => min_le_min (Nat.sub_le j 1) le_rfl)]
  exact sum_min_sub a hj

/-- 过滤计数差：`#{f = k} = #{k ≤ f} − #{k+1 ≤ f}`。 -/
lemma card_filter_eq_sub [DecidableEq ι] (f : ι → ℕ) (s : Finset ι) (k : ℕ) :
    (s.filter (fun x => f x = k)).card
      = (s.filter (fun x => k ≤ f x)).card - (s.filter (fun x => k + 1 ≤ f x)).card := by
  have hdisj : Disjoint (s.filter (fun x => f x = k)) (s.filter (fun x => k + 1 ≤ f x)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_filter] at hx hx'
    omega
  have hunion : s.filter (fun x => k ≤ f x)
      = s.filter (fun x => f x = k) ∪ s.filter (fun x => k + 1 ≤ f x) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hx, h⟩
      rcases eq_or_lt_of_le h with h' | h'
      · exact Or.inl ⟨hx, h'.symm⟩
      · exact Or.inr ⟨hx, h'⟩
    · rintro (⟨hx, h⟩ | ⟨hx, h⟩)
      · exact ⟨hx, by omega⟩
      · exact ⟨hx, by omega⟩
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [← hunion] at hcard
  omega

/-- 多块直和的块重数：`#{a_i = k} = d_{k+1} − d_{k+2}`（用维数表示）。 -/
theorem sumChain_blockCount [Fintype ι] [DecidableEq ι] (a : ι → ℕ) (k : ℕ) :
    (Finset.univ.filter (fun i => a i = k)).card
      = (finrank K (sumChain (K := K) a (k + 1)) - finrank K (sumChain (K := K) a k))
        - (finrank K (sumChain (K := K) a (k + 2)) - finrank K (sumChain (K := K) a (k + 1))) := by
  rw [card_filter_eq_sub (fun i => a i) Finset.univ k]
  have h1 : (Finset.univ.filter (fun i => k ≤ a i)).card
      = finrank K (sumChain (K := K) a (k + 1)) - finrank K (sumChain (K := K) a k) := by
    have := sumChain_increment (K := K) (a := a) (j := k + 1) (by omega)
    simpa using this.symm
  have h2 : (Finset.univ.filter (fun i => k + 1 ≤ a i)).card
      = finrank K (sumChain (K := K) a (k + 2)) - finrank K (sumChain (K := K) a (k + 1)) := by
    have := sumChain_increment (K := K) (a := a) (j := k + 2) (by omega)
    simpa using this.symm
  rw [h1, h2]

end Q1.Section04_KroneckerDynamicProgramming.Subsection01_KroneckerDecomposition.KroneckerDecomposition.RightBlockModel
