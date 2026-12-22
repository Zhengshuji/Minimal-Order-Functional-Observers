import Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.R01_01_01_SystemModel.Internal.Feasibility

namespace Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.SystemModel

open Matrix
open Q1.Tools.LinearAlgebra.Subsection01_Compression.CompressionCriterion
open Q1.Tools.LinearAlgebra.Subsection02_Subspaces.Sandwich
variable {K : Type*} [Field K]

theorem obsStage_mono {n p : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (C : Matrix (Fin p) (Fin n) K) : Monotone (obsStage A C) := by
  apply monotone_nat_of_le_succ
  intro i
  induction i with
  | zero => exact bot_le
  | succ i ih =>
      exact sup_le_sup_left (Submodule.map_mono ih) _

theorem obsStage_one {n p : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (C : Matrix (Fin p) (Fin n) K) :
    obsStage A C 1 = rowSpace C := by
  simp [obsStage]

/-- 若某一步稳定，则以后都稳定。 -/
theorem obsStage_stable_of_eq {n p : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (C : Matrix (Fin p) (Fin n) K) {i : ℕ}
    (h : obsStage A C i = obsStage A C (i + 1)) :
    ∀ j ≥ i, obsStage A C j = obsStage A C (j + 1) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact h
  | succ j _ ih =>
      calc
        obsStage A C (j + 1)
            = rowSpace C ⊔ (obsStage A C j).map (Matrix.vecMulLinear A) := rfl
        _ = rowSpace C ⊔ (obsStage A C (j + 1)).map (Matrix.vecMulLinear A) := by rw [ih]
        _ = obsStage A C (j + 1 + 1) := rfl

/-- 环境维数为 `n` 时，第 `n` 步后的滤过已经稳定。 -/
theorem obsStage_stable {n p : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (C : Matrix (Fin p) (Fin n) K) :
    obsStage A C n = obsStage A C (n + 1) := by
  classical
  let S := obsStage A C
  by_contra hne
  have hlt : ∀ i ≤ n, S i < S (i + 1) := by
    intro i hi
    have hle := obsStage_mono A C (Nat.le_succ i)
    refine lt_of_le_of_ne hle ?_
    intro heq
    apply hne
    exact (obsStage_stable_of_eq A C heq) n hi
  have hfin (i : ℕ) (hi : i ≤ n) : i ≤ Module.finrank K ↥(S i) := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
        have hlti := hlt i (by omega)
        have hf := Submodule.finrank_lt_finrank_of_lt hlti
        have hile := ih (by omega)
        omega
  have hn := hfin n le_rfl
  have hstrict := Submodule.finrank_lt_finrank_of_lt (hlt n le_rfl)
  have hS : n + 1 ≤ Module.finrank K ↥(S (n + 1)) := by omega
  have hle : Module.finrank K ↥(S (n + 1)) ≤ Module.finrank K (Fin n → K) :=
    Submodule.finrank_le _
  have hdim : Module.finrank K (Fin n → K) = n := by simp
  omega

/-- 第 `j` 步滤过等于前 `j` 个可观测块的行空间上确界。 -/
theorem obsStage_eq_iSup {n p : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (C : Matrix (Fin p) (Fin n) K) (j : ℕ) :
    obsStage A C j = ⨆ i : Fin j, rowSpace (C * A ^ (i : ℕ)) := by
  induction j with
  | zero => simp [obsStage]
  | succ j ih =>
      rw [obsStage, ih, Submodule.map_iSup]
      apply le_antisymm
      · apply sup_le
        · have h0 := le_iSup (fun i : Fin (j + 1) => rowSpace (C * A ^ (i : ℕ))) 0
          simpa using h0
        · apply iSup_le
          intro i
          have hcomp :
              (rowSpace (C * A ^ (i : ℕ))).map (Matrix.vecMulLinear A)
                = rowSpace (C * A ^ ((i : ℕ) + 1)) := by
            rw [← rowSpace_mul_eq_map, Matrix.mul_assoc, ← pow_succ]
          rw [hcomp]
          exact le_iSup (fun l : Fin (j + 1) => rowSpace (C * A ^ (l : ℕ))) i.succ
      · apply iSup_le
        intro i
        refine Fin.cases ?_ (fun l => ?_) i
        · change rowSpace (C * A ^ (0 : ℕ)) ≤ _
          simpa using (le_sup_left : rowSpace C ≤
            rowSpace C ⊔ (⨆ l : Fin j, rowSpace (C * A ^ ((l : ℕ) + 1))))
        · change rowSpace (C * A ^ ((l : ℕ) + 1)) ≤ _
          rw [pow_succ, ← Matrix.mul_assoc, rowSpace_mul_eq_map]
          exact le_sup_of_le_right
            (le_iSup (fun i : Fin j => (rowSpace (C * A ^ (i : ℕ))).map (Matrix.vecMulLinear A)) l)

/-- 可观测块行矩阵的行空间等于前 `n` 个可观测块的行空间上确界。 -/
theorem observableRowSpace_eq_iSup {n p : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (C : Matrix (Fin p) (Fin n) K) :
    observableRowSpace A C = ⨆ i : Fin n, rowSpace (C * A ^ (i : ℕ)) := by
  classical
  rw [observableRowSpace]
  apply le_antisymm
  · rw [rowSpace, Submodule.span_le]
    rintro _ ⟨⟨k, i⟩, rfl⟩
    exact (le_iSup (fun l : Fin n => rowSpace (C * A ^ (l : ℕ))) k)
      (Submodule.subset_span ⟨i, rfl⟩)
  · apply iSup_le
    intro k
    rw [rowSpace, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨(k, i), rfl⟩

theorem observableRowSpace_eq_obsStage {n p : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (C : Matrix (Fin p) (Fin n) K) :
    observableRowSpace A C = obsStage A C n := by
  rw [observableRowSpace_eq_iSup, obsStage_eq_iSup]

theorem observableRowSpace_invariant {n p : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (C : Matrix (Fin p) (Fin n) K) :
    (observableRowSpace A C).map (Matrix.vecMulLinear A) ≤ observableRowSpace A C := by
  rw [observableRowSpace_eq_obsStage]
  have hstable := obsStage_stable A C
  have hle : (obsStage A C n).map (Matrix.vecMulLinear A) ≤ obsStage A C (n + 1) := by
    rw [obsStage]
    exact le_sup_right
  rw [← hstable] at hle
  exact hle

theorem generator_le_observableRowSpace {n p : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin p) (Fin n) K) :
    rowSpace C ≤ observableRowSpace A C := by
  rw [observableRowSpace_eq_obsStage]
  calc
    rowSpace C = obsStage A C 1 := (obsStage_one A C).symm
    _ ≤ obsStage A C n := obsStage_mono A C hn

/-- 可观测行空间在三项行空间和中的饱和性：`row L = O` 时，对每个 `z`，
`row(zL-LA) ⊔ row(CA) ⊔ row(C) = O`。 -/
theorem rowSpace_pencil_sup_eq_observable {n p : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin p) (Fin n) K)
    {qType : Type*} [Fintype qType] (L : Matrix qType (Fin n) K)
    (hL : rowSpace L = observableRowSpace A C) (z : K) :
    rowSpace (z • L - L * A) ⊔ rowSpace (C * A) ⊔ rowSpace C =
      observableRowSpace A C := by
  classical
  let O := observableRowSpace A C
  have hC : rowSpace C ≤ O := generator_le_observableRowSpace hn A C
  have hA : O.map (Matrix.vecMulLinear A) ≤ O := observableRowSpace_invariant A C
  have hCA : rowSpace (C * A) ≤ O := by
    rw [rowSpace_mul_eq_map]
    exact (Submodule.map_mono hC).trans hA
  have hLmap : rowSpace (L * A) = O.map (Matrix.vecMulLinear A) := by
    rw [rowSpace_mul_eq_map, hL]
  have hPencil : rowSpace (z • L - L * A) ≤ O := by
    rw [rowSpace_pencil_eq_map, hL]
    rw [Submodule.map_le_iff_le_comap]
    intro x hx
    show (z • (LinearMap.id : (Fin n → K) →ₗ[K] (Fin n → K))
        - Matrix.vecMulLinear A) x ∈ O
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
    exact O.sub_mem (O.smul_mem z hx) (hA ⟨x, hx, rfl⟩)
  have hle : rowSpace (z • L - L * A) ⊔ rowSpace (C * A) ⊔ rowSpace C ≤ O :=
    sup_le (sup_le hPencil hCA) hC
  refine le_antisymm hle ?_
  let N := rowSpace (z • L - L * A) ⊔ rowSpace (C * A) ⊔ rowSpace C
  have hCN : rowSpace C ≤ N := le_sup_right
  have hstageN : ∀ i, i ≤ n → obsStage A C i ≤ N := by
    intro i
    induction i with
    | zero => intro _; exact bot_le
    | succ i ih =>
        intro hi
        have hstageO : obsStage A C i ≤ O := by
          have hleO := obsStage_mono A C (show i ≤ n by omega)
          rwa [← observableRowSpace_eq_obsStage] at hleO
        rw [obsStage]
        apply sup_le hCN
        rw [Submodule.map_le_iff_le_comap]
        intro x hx
        have hxN : x ∈ N := ih (by omega) hx
        have hxO : x ∈ O := hstageO hx
        have hdiff : (z • (LinearMap.id : (Fin n → K) →ₗ[K] (Fin n → K))
            - Matrix.vecMulLinear A) x ∈ rowSpace (z • L - L * A) := by
          rw [rowSpace_pencil_eq_map, hL]
          exact Submodule.mem_map.mpr ⟨x, hxO, rfl⟩
        have hdiffN : z • x - Matrix.vecMulLinear A x ∈ N := by
          have hPleN : rowSpace (z • L - L * A) ≤ N := by
            exact le_sup_left.trans le_sup_left
          have hmem : (z • (LinearMap.id : (Fin n → K) →ₗ[K] (Fin n → K))
              - Matrix.vecMulLinear A) x ∈ N := hPleN hdiff
          simpa [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply] using hmem
        have hzxN : z • x ∈ N := N.smul_mem z hxN
        have hAx : Matrix.vecMulLinear A x ∈ N := by
          have hcalc : Matrix.vecMulLinear A x = z • x - (z • x - Matrix.vecMulLinear A x) := by
            abel
          rw [hcalc]
          exact N.sub_mem hzxN hdiffN
        exact hAx
  have hON : O ≤ N := by
    change observableRowSpace A C ≤ N
    rw [observableRowSpace_eq_obsStage]
    exact hstageN n le_rfl
  exact hON

/-- 若行空间等于可观测行空间，则两条秩条件成立。 -/
theorem rankConditions_of_observable {n p : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin p) (Fin n) K)
    {qType : Type*} [Fintype qType] (L : Matrix qType (Fin n) K)
    (hL : rowSpace L = observableRowSpace A C) :
    rawAlgebraic C (C * A) L (L * A) ∧ rawSpectral C (C * A) L (L * A) := by
  classical
  let O := observableRowSpace A C
  let D : Matrix (Fin p ⊕ Fin p) (Fin n) K := Matrix.fromRows (C * A) C
  have hC : rowSpace C ≤ O := generator_le_observableRowSpace hn A C
  have hA : O.map (Matrix.vecMulLinear A) ≤ O := observableRowSpace_invariant A C
  have hCA : rowSpace (C * A) ≤ O := by
    rw [rowSpace_mul_eq_map]
    exact (Submodule.map_mono hC).trans hA
  have hD : rowSpace D ≤ O := by
    rw [rowSpace_fromRows]
    exact sup_le hCA hC
  have hLA : rowSpace (L * A) ≤ O := by
    rw [rowSpace_mul_eq_map, hL]
    exact hA
  constructor
  · unfold rawAlgebraic
    rw [rawAlgebraic_iff_rowSpace L A D]
    have hR : rowSpace L ⊔ rowSpace D = O := by
      rw [hL, sup_eq_left.mpr hD]
    rw [hR]
    exact hLA
  · intro z
    have hN := rowSpace_pencil_sup_eq_observable hn A C L hL z
    have hDsup : rowSpace (Matrix.fromRows (C * A) C) = rowSpace (C * A) ⊔ rowSpace C :=
      rowSpace_fromRows (C * A) C
    have hrow1 : rowSpace (Matrix.fromRows (z • L - L * A) D) = O := by
      rw [rowSpace_fromRows, hDsup, ← sup_assoc, hN]
    have hrow2 : rowSpace (Matrix.fromRows L D) = O := by
      rw [rowSpace_fromRows, hDsup, ← sup_assoc, hL]
      rw [sup_eq_left.mpr hCA, sup_eq_left.mpr hC]
    have hEq : rowSpace (Matrix.fromRows (z • L - L * A) D) =
        rowSpace (Matrix.fromRows L D) := by rw [hrow1, hrow2]
    rw [rank_eq_finrank_rowSpace, rank_eq_finrank_rowSpace, hEq]

end Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.SystemModel
