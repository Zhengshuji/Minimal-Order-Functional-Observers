import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.Degrees

/-!
`Q1/Section05_FibreGeometry/Subsection01_FibreStructure/R05_01_02_Criterion/GridPoint.lean`

结论 48 的**取点**部分：非零多元多项式在网格 `{0,…,δ}^N` 上有非零点，
其中 `δ` 是它的总次数。网格坐标是有界自然数，因此位长只依赖 `δ`。

对特征零的域成立（`ℚ` 是特例）；正特征的 `ℕ → K` 不是单射，网格会退化。
-/

namespace Q1.Section05_FibreGeometry.Subsection01_FibreStructure.Criterion

open MvPolynomial

/-- 非零多元多项式总有一个支撑中的单项式达到 `totalDegree`。 -/
theorem exists_coeff_totalDegree {σ R : Type*} [CommRing R]
    {p : MvPolynomial σ R} (hp : p ≠ 0) :
    ∃ t ∈ p.support, t.degree = p.totalDegree := by
  classical
  have hne : p.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    exact hp ((support_eq_empty).mp h)
  obtain ⟨t, ht, htsup⟩ :=
    Finset.exists_mem_eq_sup p.support hne (fun m : σ →₀ ℕ => m.degree)
  refine ⟨t, ht, ?_⟩
  rw [MvPolynomial.totalDegree_eq, ← htsup]
  congr 1
  funext m
  simp [Finsupp.degree_apply, Finsupp.card_toMultiset, Finsupp.sum]

/-- 网格取点引理，变量下标为 `Fin N`。 -/
theorem exists_eval_ne_zero_on_grid_fin {K : Type*} [Field K] [CharZero K] {N : ℕ}
    (p : MvPolynomial (Fin N) K) (hp : p ≠ 0)
    {δ : ℕ} (hdeg : p.totalDegree ≤ δ) :
    ∃ m : Fin N → ℕ, (∀ i, m i ≤ δ) ∧
      MvPolynomial.eval (fun i => (m i : K)) p ≠ 0 := by
  classical
  obtain ⟨t, ht, htd⟩ := exists_coeff_totalDegree hp
  set S : Fin N → Finset K :=
    fun _ => (Finset.range (δ + 1)).image (fun n : ℕ => (n : K)) with hS
  have hcard : ∀ i, (S i).card = δ + 1 := by
    intro i
    rw [hS]
    simp only
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have htS : ∀ i, t i < (S i).card := by
    intro i
    rw [hcard i]
    have hle : t i ≤ t.degree := Finsupp.le_degree i t
    rw [htd] at hle
    omega
  obtain ⟨x, hx, hx0⟩ := combinatorial_nullstellensatz_exists_eval_nonzero p t
    (mem_support_iff.mp ht) htd.symm S htS
  choose m hm using fun i => Finset.mem_image.mp (hx i)
  refine ⟨m, ?_, ?_⟩
  · intro i
    have hlt : m i < δ + 1 := Finset.mem_range.mp (hm i).1
    omega
  · have hxm : x = fun i => (m i : K) := funext fun i => ((hm i).2).symm
    rw [← hxm]
    exact hx0

/-- **网格取点引理.** 设 `p : K[X_s : s ∈ σ]` 非零、总次数 `≤ δ`，`K` 特征零，
`σ` 有限。则存在自然数坐标 `m : σ → ℕ`，每个 `m s ≤ δ`，使 `p(m) ≠ 0`。 -/
theorem exists_eval_ne_zero_on_grid {K : Type*} [Field K] [CharZero K]
    {σ : Type*} [Fintype σ] (p : MvPolynomial σ K) (hp : p ≠ 0)
    {δ : ℕ} (hdeg : p.totalDegree ≤ δ) :
    ∃ m : σ → ℕ, (∀ i, m i ≤ δ) ∧
      MvPolynomial.eval (fun i => (m i : K)) p ≠ 0 := by
  classical
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let p' : MvPolynomial (Fin (Fintype.card σ)) K := renameEquiv K e p
  have hp' : p' ≠ 0 := by simpa [p'] using (renameEquiv K e).injective.ne hp
  have hdeg' : p'.totalDegree ≤ δ := by
    change (renameEquiv K e p).totalDegree ≤ δ
    rw [totalDegree_renameEquiv]
    exact hdeg
  obtain ⟨m', hm', hm0'⟩ := exists_eval_ne_zero_on_grid_fin p' hp' hdeg'
  refine ⟨fun i => m' (e i), fun i => hm' (e i), ?_⟩
  change MvPolynomial.eval (fun i => (m' (e i) : K)) p ≠ 0
  have hcomp : (fun i => (m' (e i) : K)) = (fun j => (m' j : K)) ∘ e := rfl
  rw [hcomp, ← eval_rename]
  exact hm0'

end Q1.Section05_FibreGeometry.Subsection01_FibreStructure.Criterion
