import Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.R03_01_02_BezoutWindow.WindowAuxiliary

/-!
`Q1/Section02_FeasibilityCertificates/Subsection02_SpectralForms/R02_02_02_WindowMatrix/Main.lean`

01.01.04 结论 12（窗口关系）：`row Z = {coef (∑ g_i f_i) : deg g_i < ω}`，
以及窗口映射在次数 `< 2ω` 上的单射性。
-/

open Polynomial Matrix
open scoped BigOperators
open Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion

set_option linter.unusedSectionVars false

namespace Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.BezoutWindow.WindowMatrix

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]

/-- 可达窗口的集合：`deg g_i < ω` 时 `∑ g_i f_i` 的系数窗口。 -/
noncomputable def windowSet (f : ι → K[X]) (ω : ℕ) : Set (Fin (2 * ω) → K) :=
  {v | ∃ g : ι → K[X], (∀ i, (g i).natDegree < ω) ∧
        v = Polynomial.toFn (2 * ω) (∑ i, g i * f i)}

/-- `ω ≥ 1` 时可达窗口构成子模。 -/
noncomputable def windowSubmodule (f : ι → K[X]) (hω : 1 ≤ ω) :
    Submodule K (Fin (2 * ω) → K) where
  carrier := windowSet f ω
  zero_mem' := by
    rw [windowSet]
    refine ⟨fun _ => 0, ?_, ?_⟩
    · intro i
      simp only [Polynomial.natDegree_zero]
      exact lt_of_lt_of_le Nat.zero_lt_one hω
    · simp
  add_mem' := by
    rw [windowSet]
    rintro v w ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
    refine ⟨g + h, ?_, ?_⟩
    · intro i
      exact lt_of_le_of_lt (Polynomial.natDegree_add_le (g i) (h i)) (max_lt (hg i) (hh i))
    · rw [← map_add]
      congr 1
      simp [add_mul, Finset.sum_add_distrib]
  smul_mem' := by
    rw [windowSet]
    rintro c v ⟨g, hg, rfl⟩
    refine ⟨c • g, ?_, ?_⟩
    · intro i
      exact lt_of_le_of_lt (Polynomial.natDegree_smul_le c (g i)) (hg i)
    · rw [← map_smul]
      congr 1
      simp only [Finset.smul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      simp [smul_eq_C_mul, mul_assoc]

/-- 前向：`deg g_i < ω` 时 `coef (∑ g_i f_i)` 是 `Z` 的行的线性组合。 -/
theorem toFn_sum_mem_rowSpace (f : ι → K[X]) {g : ι → K[X]}
    (hg : ∀ i, (g i).natDegree < ω) :
    Polynomial.toFn (2 * ω) (∑ i, g i * f i)
      ∈ rowSpace (windowMatrix f ω) := by
  classical
  have hg_exp : ∀ i, g i = ∑ j : Fin ω,
      Polynomial.C ((g i).coeff (j : ℕ)) * (X : K[X]) ^ (j : ℕ) := by
    intro i
    rw [Fin.sum_univ_eq_sum_range
      (fun j : ℕ => Polynomial.C ((g i).coeff j) * (X : K[X]) ^ j) ω]
    exact Polynomial.as_sum_range_C_mul_X_pow' (g i) (hg i)
  have hmul : ∀ i, Polynomial.toFn (2 * ω) (g i * f i)
      = ∑ j : Fin ω, (g i).coeff (j : ℕ) •
          Polynomial.toFn (2 * ω) ((X : K[X]) ^ (j : ℕ) * f i) := by
    intro i
    conv_lhs => rw [hg_exp i]
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [mul_assoc, ← smul_eq_C_mul, map_smul]
  have hmain : Polynomial.toFn (2 * ω) (∑ i, g i * f i)
      = ∑ p : ι × Fin ω, (g p.1).coeff (p.2 : ℕ) • windowMatrix f ω p := by
    calc Polynomial.toFn (2 * ω) (∑ i, g i * f i)
        = ∑ i, Polynomial.toFn (2 * ω) (g i * f i) := by rw [map_sum]
      _ = ∑ i, ∑ j : Fin ω, (g i).coeff (j : ℕ) •
            Polynomial.toFn (2 * ω) ((X : K[X]) ^ (j : ℕ) * f i) :=
          Finset.sum_congr rfl fun i _ => hmul i
      _ = ∑ p : ι × Fin ω, (g p.1).coeff (p.2 : ℕ) • windowMatrix f ω p := by
          rw [← Finset.univ_product_univ, Finset.sum_product]
          exact Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => by rw [windowMatrix_row]
  rw [hmain]
  exact Submodule.sum_mem _ fun p _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self p))

/-- 前向的矩阵形式：`coef (∑ g_i f_i)` 是 `y ᵥ* Z`。 -/
theorem exists_vecMul_windowMatrix (f : ι → K[X]) {g : ι → K[X]}
    (hg : ∀ i, (g i).natDegree < ω) :
    ∃ y : ι × Fin ω → K,
      y ᵥ* windowMatrix f ω = Polynomial.toFn (2 * ω) (∑ i, g i * f i) := by
  classical
  rw [← mem_rowSpace_iff_exists_vecMul]
  exact toFn_sum_mem_rowSpace f hg

/-- 后向：`Z` 的每一行都是某个 `deg g_i < ω` 的 `∑ g_i f_i` 的窗口。 -/
theorem row_mem_windowSet (f : ι → K[X]) (ω : ℕ) (p : ι × Fin ω) :
    windowMatrix f ω p ∈ windowSet f ω := by
  classical
  have hω : 0 < ω := lt_of_le_of_lt (Nat.zero_le _) p.2.isLt
  rw [windowSet]
  refine ⟨fun i => if i = p.1 then (X : K[X]) ^ (p.2 : ℕ) else 0, ?_, ?_⟩
  · intro i
    by_cases h : i = p.1
    · subst h
      simp
    · simp [h, hω]
  · have hsum : (∑ i, (if i = p.1 then (X : K[X]) ^ (p.2 : ℕ) else 0) * f i)
        = (X : K[X]) ^ (p.2 : ℕ) * f p.1 := by
      rw [Finset.sum_eq_single p.1]
      · simp
      · intro b _ hb
        simp [hb]
      · intro hmem
        exact absurd (Finset.mem_univ p.1) hmem
    rw [hsum, windowMatrix_row]

/-- **结论 12（集合形式）**：`ω ≥ 1` 时 `row Z` 恰是可达窗口的集合。 -/
theorem rowSpace_windowMatrix_eq_windowSet (f : ι → K[X]) (hω : 1 ≤ ω) :
    (rowSpace (windowMatrix f ω) : Set (Fin (2 * ω) → K)) = windowSet f ω := by
  apply Set.Subset.antisymm
  · intro v hv
    have hspan : Submodule.span K (Set.range (windowMatrix f ω)) ≤ windowSubmodule f hω :=
      Submodule.span_le.mpr (by
        rintro _ ⟨p, rfl⟩
        exact row_mem_windowSet f ω p)
    exact hspan hv
  · rintro v ⟨g, hg, rfl⟩
    exact toFn_sum_mem_rowSpace f hg

/-- **结论 12（成员形式）**：`v ∈ row Z` 当且仅当 `v` 是某个可达窗口。 -/
theorem mem_rowSpace_iff_exists_window (f : ι → K[X]) (hω : 1 ≤ ω)
    (v : Fin (2 * ω) → K) :
    v ∈ rowSpace (windowMatrix f ω) ↔
      ∃ g : ι → K[X], (∀ i, (g i).natDegree < ω) ∧
        v = Polynomial.toFn (2 * ω) (∑ i, g i * f i) := by
  constructor
  · intro hv
    have hv' : v ∈ windowSet f ω := by
      rw [← rowSpace_windowMatrix_eq_windowSet f hω]
      exact hv
    exact hv'
  · rintro ⟨g, hg, rfl⟩
    exact toFn_sum_mem_rowSpace f hg

/-- 长度 `N` 的窗口区分次数 `< N` 的多项式。 -/
theorem toFn_injective_of_natDegree_lt {N : ℕ} {p q : K[X]}
    (hp : p.natDegree < N) (hq : q.natDegree < N)
    (h : Polynomial.toFn N p = Polynomial.toFn N q) : p = q := by
  classical
  rw [← Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt hp,
    ← Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt hq, h]

/-- 次数 `< 2ω` 上窗口映射单射。 -/
theorem toFn_injOn_degree_lt_two_mul (ω : ℕ) :
    Set.InjOn (Polynomial.toFn (R := K) (2 * ω)) {p : K[X] | p.natDegree < 2 * ω} := by
  intro p hp q hq h
  exact toFn_injective_of_natDegree_lt hp hq h

end Q1.Section03_ParametricComplexity.Subsection01_GeneralTools.BezoutWindow.WindowMatrix
