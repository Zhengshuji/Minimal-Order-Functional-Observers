import Q1.Section04_KroneckerDynamicProgramming.Subsection01_KroneckerDecomposition.R04_01_01_KroneckerDecomposition.RightBlockModel

/-!
# Block-count summary for a multi-block model

For a family of right blocks with orders `a : ι → ℕ`, this file records the
three summary quantities used in 04.01.01:

* `b`, the number of blocks;
* `a_Σ = ∑ i, a i`, the sum of block orders;
* `m_k = #{i | a i = k}`, the multiplicity of order `k`.

The statements are for the model direct sum `sumChain a n`; the bridge from a
general matrix pencil to this model is still the geometric part of 04.01.01.
-/

namespace Q1.Section04_KroneckerDynamicProgramming.Subsection01_KroneckerDecomposition.KroneckerDecomposition.RightBlockModel

open Module
variable {K : Type*} [Field K]

/-- Number of right blocks in a multi-block model. -/
def blockCountTotal {ι : Type*} [Fintype ι] (_a : ι → ℕ) : ℕ :=
  Fintype.card ι

/-- Sum of the right-block orders. -/
def blockOrderSum {ι : Type*} [Fintype ι] (a : ι → ℕ) : ℕ :=
  ∑ i, a i

/-- Multiplicity of right blocks of order `k`. -/
def blockMultiplicity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℕ) (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun i => a i = k)).card

/-- At filtration level one, each block contributes one dimension. -/
theorem finrank_sumChain_one {ι : Type*} [Fintype ι] (a : ι → ℕ) :
    finrank K (sumChain (K := K) a 1) = blockCountTotal a := by
  rw [finrank_sumChain]
  simp [blockCountTotal]

/-- At a sufficiently large filtration level, the block dimension is
`b + a_Σ`. -/
theorem finrank_sumChain_blockSummary {ι : Type*} [Fintype ι] (a : ι → ℕ) :
    finrank K (sumChain (K := K) a (blockOrderSum a + 1)) =
      blockCountTotal a + blockOrderSum a := by
  rw [finrank_sumChain]
  have hmin : ∀ i, min (blockOrderSum a + 1) (a i + 1) = a i + 1 := by
    intro i
    apply min_eq_right
    have hle : a i ≤ blockOrderSum a := by
      unfold blockOrderSum
      exact Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)
    omega
  simp_rw [hmin]
  rw [Finset.sum_add_distrib]
  have hsum : (∑ _i : ι, (1 : ℕ)) = Fintype.card ι := by simp
  rw [hsum]
  unfold blockCountTotal blockOrderSum
  exact Nat.add_comm _ _

/-- The multiplicity `m_k` is expressed through two successive filtration
increments. -/
theorem blockMultiplicity_eq_sumChain_blockCount {ι : Type*} [Fintype ι]
    [DecidableEq ι] (a : ι → ℕ) (k : ℕ) :
    blockMultiplicity a k =
      (finrank K (sumChain (K := K) a (k + 1)) - finrank K (sumChain (K := K) a k)) -
        (finrank K (sumChain (K := K) a (k + 2)) - finrank K (sumChain (K := K) a (k + 1))) := by
  simpa [blockMultiplicity] using sumChain_blockCount (K := K) a k

end Q1.Section04_KroneckerDynamicProgramming.Subsection01_KroneckerDecomposition.KroneckerDecomposition.RightBlockModel
