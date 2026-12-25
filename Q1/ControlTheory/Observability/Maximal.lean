import Mathlib
import Q1.ControlTheory.Observability.Invariance
import Q1.LinearAlgebra.RowPair.Definitions
import Q1.LinearAlgebra.RowPair.Internal.Projections
import Q1.LinearAlgebra.RowSpace.Actions
import Q1.ControlTheory.Observability.Pair.Definitions

/-!
# 可观测行空间与行对压缩的最大性

从旧归档 `Tools/Observable.lean` 移植到新的可观测性/行对路径。这里保留一般线性映射
`observableSpace` 的刻画（观测滤过的并、右作用不变、移位恒等式），并在矩阵层面给出
`matrixObservable`、`matrixObservablePairs` 及其最大性。旧路径只用于移植对照。
-/

/-! The observable row space and its compression under the row-pair map. -/

namespace Q1.ControlTheory.Observability.Maximal

open Module Matrix
open Q1.LinearAlgebra.RowCore
open Q1.LinearAlgebra.RowPair
open Q1.LinearAlgebra.RowSpace

open Module Matrix

variable {K E F : Type*} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup F] [Module K F]

theorem comap_map_observable {E V : Type*} [AddCommGroup E] [Module K E]
    [AddCommGroup V] [Module K V] (ρ : E →ₗ[K] V) (O : Submodule K E)
    (hker : LinearMap.ker ρ ≤ O) : (O.map ρ).comap ρ = O := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y, hy, he⟩ := Submodule.mem_map.mp hx
    have hz : x - y ∈ LinearMap.ker ρ := by
      rw [LinearMap.mem_ker, map_sub, he, sub_self]
    simpa using O.add_mem (hker hz) hy
  · intro x hx
    exact Submodule.mem_map.mpr ⟨x, hx, rfl⟩

/-- Rank–nullity for the restriction to the observable row space. -/
theorem finrank_map_observable {E V : Type*} [AddCommGroup E] [Module K E]
    [AddCommGroup V] [Module K V] [FiniteDimensional K E]
    (ρ : E →ₗ[K] V) (O : Submodule K E) (hker : LinearMap.ker ρ ≤ O) :
    finrank K ↥(O.map ρ) + finrank K ↥(LinearMap.ker ρ) = finrank K ↥O := by
  have h := LinearMap.finrank_range_add_finrank_ker (ρ.comp O.subtype)
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp,
    (Submodule.comapSubtypeEquivOfLe hker).finrank_eq] at h
  exact h

theorem generator_le_observable (A : End K E) (C : Submodule K E) :
    C ≤ observableSpace A C := by
  have h := le_iSup (fun i : ℕ => C.map (A ^ i : End K E)) 0
  rw [pow_zero, show (1 : End K E) = LinearMap.id from rfl, Submodule.map_id] at h
  exact h

theorem observable_invariant (A : End K E) (C : Submodule K E) :
    (observableSpace A C).map A ≤ observableSpace A C := by
  unfold observableSpace
  rw [Submodule.map_iSup]
  apply iSup_le
  intro i
  rw [← Submodule.map_comp]
  change C.map (A * A ^ i : End K E) ≤ _
  rw [← pow_succ']
  exact le_iSup (fun j : ℕ => C.map (A ^ j : End K E)) (i + 1)

/-- Adding the output generators to the image of any shifted observable
operator recovers the observable subspace. -/
theorem observable_shift_sup (A : End K E) (C : Submodule K E) (lam : K) :
    (observableSpace A C).map (lam • LinearMap.id - A : End K E) ⊔ C = observableSpace A C := by
  let O := observableSpace A C
  let S := O.map (lam • LinearMap.id - A : End K E) ⊔ C
  have hC : C ≤ O := generator_le_observable A C
  have hinv := observable_invariant A C
  apply le_antisymm
  · apply sup_le _ hC
    rintro y ⟨x, hx, rfl⟩
    exact O.sub_mem (O.smul_mem lam hx) (hinv ⟨x, hx, rfl⟩)
  · change (⨆ i : ℕ, C.map (A ^ i : End K E)) ≤ S
    apply iSup_le
    intro i
    induction i with
    | zero =>
      rw [pow_zero, show (1 : End K E) = LinearMap.id from rfl, Submodule.map_id]
      exact le_sup_right
    | succ i ih =>
      rw [pow_succ']
      change C.map (A.comp (A ^ i : End K E)) ≤ S
      rw [Submodule.map_comp]
      rintro y ⟨x, hx, rfl⟩
      have hxO : x ∈ O :=
        (le_iSup (fun j : ℕ => C.map (A ^ j : End K E)) i) hx
      have hshift : (lam • LinearMap.id - A : End K E) x ∈ S :=
        Submodule.mem_sup_left (Submodule.mem_map.mpr ⟨x, hxO, rfl⟩)
      have h := S.sub_mem (S.smul_mem lam (ih hx)) hshift
      change lam • x - (lam • x - A x) ∈ S at h
      rw [sub_sub_cancel] at h
      exact h

theorem pi1_observablePair (A : End K E) (f : E →ₗ[K] F) (X : Submodule K E) :
    pi1 (X.map (observablePair A f)) = X.map f := by
  rw [pi1, ← Submodule.map_comp]
  rfl

theorem pi2_observablePair (A : End K E) (f : E →ₗ[K] F) (X : Submodule K E) :
    pi2 (X.map (observablePair A f)) = X.map (f.comp A) := by
  rw [pi2, ← Submodule.map_comp]
  rfl

theorem piLam_observablePair (A : End K E) (f : E →ₗ[K] F) (X : Submodule K E) (lam : K) :
    piLam lam (X.map (observablePair A f)) = X.map (f.comp (lam • LinearMap.id - A : End K E)) := by
  rw [piLam, ← Submodule.map_comp]
  congr 1
  apply LinearMap.ext
  intro x
  change lam • f x - f (A x) = f (lam • x - A x)
  rw [map_sub, map_smul]

/-- Paper lemma B. The compressed observable space satisfies the algebraic
inclusion and has the same projection for all frequencies. -/
theorem observablePair_feasible (A : End K E) (f : E →ₗ[K] F) (C : Submodule K E)
    (hC : C ≤ f.ker) :
    let W := (observableSpace A C).map (observablePair A f)
    pi2 W ≤ pi1 W ∧ ∀ lam : K, piLam lam W = pi1 W := by
  change pi2 _ ≤ pi1 _ ∧ ∀ lam : K, piLam lam _ = pi1 _
  rw [pi2_observablePair, pi1_observablePair, Submodule.map_comp]
  refine ⟨Submodule.map_mono (observable_invariant A C), ?_⟩
  intro lam
  rw [piLam_observablePair, Submodule.map_comp]
  have hzero : C.map f = ⊥ := by
    apply le_antisymm _ bot_le
    rintro _ ⟨x, hx, rfl⟩
    have h := LinearMap.mem_ker.mp (hC hx)
    simpa [h]
  have h := congrArg (fun S : Submodule K E => S.map f) (observable_shift_sup A C lam)
  rwa [Submodule.map_sup, hzero, sup_bot_eq] at h

/-- A full basis of the common kernel turns its left annihilator into the
output row space. No independent-row assumption on the output matrix is needed. -/
theorem ker_rowCompression_eq_rowSpace {I : Type*} [Fintype I] {n k : ℕ}
    (T : Matrix I (Fin n) K) (N : Matrix (Fin n) (Fin k) K)
    (hN : N.mulVecLin.range = T.mulVecLin.ker) :
    (Matrix.vecMulLinear N).ker = rowSpace T := by
  classical
  have he : T * N = 0 := by
    ext i j
    have hj : N.col j ∈ N.mulVecLin.range := by
      rw [Matrix.range_mulVecLin]
      exact Submodule.subset_span ⟨j, rfl⟩
    rw [hN] at hj
    exact congrFun (LinearMap.mem_ker.mp hj) i
  have hle : rowSpace T ≤ (Matrix.vecMulLinear N).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact congrFun he i
  have hT := LinearMap.finrank_range_add_finrank_ker T.mulVecLin
  have hrow := LinearMap.finrank_range_add_finrank_ker (Matrix.vecMulLinear N)
  rw [Matrix.finrank_range_mulVecLin] at hT
  rw [range_eq_rowSpace, ← rank_eq_finrank_rowSpace] at hrow
  rw [← Matrix.finrank_range_mulVecLin N] at hrow
  rw [hN] at hrow
  exact (Submodule.eq_of_le_of_finrank_eq hle (by
    rw [← rank_eq_finrank_rowSpace]
    omega)).symm

/-- A nonzero finite-dimensional invariant space cannot have a surjective
shifted operator at every scalar over an algebraically closed field. -/
theorem eq_bot_of_all_shift_images [IsAlgClosed K] [FiniteDimensional K E]
    (A : End K E) (P : Submodule K E)
    (hshift : ∀ lam : K, P.map (lam • LinearMap.id - A : End K E) = P) : P = ⊥ := by
  by_contra hP
  have hd : finrank K ↥P ≠ 0 := fun h => hP (Submodule.finrank_eq_zero.mp h)
  haveI : Nontrivial ↥P := Module.finrank_pos_iff.mp (Nat.pos_of_ne_zero hd)
  have hstable (x : E) (hx : x ∈ P) : A x ∈ P := by
    have h : ((0 : K) • LinearMap.id - A : End K E) x ∈ P := by
      rw [← hshift (0 : K)]
      exact ⟨x, hx, rfl⟩
    have hz : - A x ∈ P := by simpa using h
    simpa using P.neg_mem hz
  let g : End K ↥P :=
    { toFun := fun x => ⟨A x, hstable x x.2⟩
      map_add' := fun x y => Subtype.ext (A.map_add x y)
      map_smul' := fun c x => Subtype.ext (A.map_smul c x) }
  obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue g
  obtain ⟨v, hv⟩ := hlam.exists_hasEigenvector
  have hvne := (Module.End.hasEigenvector_iff.mp hv).2
  let T : End K ↥P := lam • LinearMap.id - g
  have hsurj : Function.Surjective T := by
    intro y
    have hy : y.1 ∈ P.map (lam • LinearMap.id - A : End K E) := (hshift lam).symm ▸ y.2
    obtain ⟨x, hx, hxy⟩ := Submodule.mem_map.mp hy
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  have hinj : Function.Injective T := LinearMap.injective_iff_surjective.mpr hsurj
  apply hvne
  apply hinj
  change lam • v - g v = T 0
  rw [hv.apply_eq_smul, sub_self, map_zero]

/-- Localization lemma: if compressed shifted images agree with the first
compression at every frequency, the realizing rows lie in the invariant
space containing the compression kernel. -/
theorem le_of_all_compressed_shift_images [IsAlgClosed K] [FiniteDimensional K E]
    (A : End K E) (f : E →ₗ[K] F) (O X : Submodule K E)
    (hker : f.ker ≤ O) (hinv : O.map A ≤ O)
    (hfreq : ∀ lam : K, X.map (f.comp (lam • LinearMap.id - A : End K E)) = X.map f) :
    X ≤ O := by
  let q := O.mkQ
  have hzero : O ≤ (q.comp A).ker := by
    intro x hx
    have ha : A x ∈ O := hinv (Submodule.mem_map.mpr ⟨x, hx, rfl⟩)
    change O.mkQ (A x) = 0
    exact (Submodule.Quotient.mk_eq_zero O).mpr ha
  let Aq : End K (E ⧸ O) := O.liftQ (q.comp A) hzero
  have hAq (x : E) : Aq (q x) = q (A x) :=
    LinearMap.congr_fun (Submodule.liftQ_mkQ O (q.comp A) hzero) x
  have hq_eq {x y : E} (h : f x = f y) : q x = q y := by
    have hz : x - y ∈ f.ker := by rw [LinearMap.mem_ker, map_sub, h, sub_self]
    have hs : q (x - y) = 0 := (Submodule.Quotient.mk_eq_zero O).mpr (hker hz)
    exact sub_eq_zero.mp (by simpa only [map_sub] using hs)
  let P := X.map q
  have hqfreq (lam : K) : X.map (q.comp (lam • LinearMap.id - A : End K E)) = P := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hm : f ((lam • LinearMap.id - A : End K E) x) ∈ X.map f := by
        rw [← hfreq lam]
        exact ⟨x, hx, rfl⟩
      obtain ⟨w, hw, hw'⟩ := Submodule.mem_map.mp hm
      exact ⟨w, hw, hq_eq hw'⟩
    · rintro ⟨w, hw, rfl⟩
      have hm : f w ∈ X.map (f.comp (lam • LinearMap.id - A : End K E)) := by
        rw [hfreq lam]
        exact ⟨w, hw, rfl⟩
      obtain ⟨x, hx, he⟩ := Submodule.mem_map.mp hm
      exact ⟨x, hx, hq_eq he⟩
  have hPshift (lam : K) : P.map (lam • LinearMap.id - Aq) = P := by
    change (X.map q).map (lam • LinearMap.id - Aq) = P
    rw [← Submodule.map_comp]
    have hcomp : (lam • LinearMap.id - Aq).comp q = q.comp (lam • LinearMap.id - A : End K E) := by
      ext x
      change lam • q x - Aq (q x) = q (lam • x - A x)
      rw [hAq, map_sub, map_smul]
    rw [hcomp, hqfreq]
  have hP := eq_bot_of_all_shift_images Aq P hPshift
  intro x hx
  have hqx : q x ∈ P := ⟨x, hx, rfl⟩
  rw [hP] at hqx
  have hqx0 : q x = 0 := by simpa using hqx
  exact (Submodule.Quotient.mk_eq_zero O).mp hqx0

/-- Paper lemma C at the linear-map interface. All attainable feasible row
pairs lie in the image of the observable subspace. -/
theorem observablePair_maximal [IsAlgClosed K] [FiniteDimensional K E] [FiniteDimensional K F]
    (A : End K E) (f : E →ₗ[K] F) (C X : Submodule K E)
    (hker : f.ker ≤ observableSpace A C)
    (hle : pi2 (X.map (observablePair A f)) ≤ pi1 (X.map (observablePair A f)))
    (hspec : ∀ lam : K, finrank K ↥(piLam lam (X.map (observablePair A f))) =
      finrank K ↥(pi1 (X.map (observablePair A f)))) :
    X.map (observablePair A f) ≤ (observableSpace A C).map (observablePair A f) := by
  apply Submodule.map_mono
  apply le_of_all_compressed_shift_images A f _ _ hker (observable_invariant A C)
  intro lam
  rw [← piLam_observablePair A f X lam, ← pi1_observablePair A f X]
  apply Submodule.eq_of_le_of_finrank_eq _ (hspec lam)
  rintro _ ⟨v, hv, rfl⟩
  have hfst : v.1 ∈ pi1 (X.map (observablePair A f)) := ⟨v, hv, rfl⟩
  have hsnd : v.2 ∈ pi2 (X.map (observablePair A f)) := ⟨v, hv, rfl⟩
  exact Submodule.sub_mem _ (Submodule.smul_mem _ lam hfst) (hle hsnd)

theorem matrixObservable_contains_compression_kernel {p n k : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (Cy : Matrix (Fin p) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K)
    (hN : N.mulVecLin.range = (Matrix.fromRows (Cy * A) Cy).mulVecLin.ker) :
    (Matrix.vecMulLinear N).ker ≤ matrixObservable A Cy := by
  rw [ker_rowCompression_eq_rowSpace _ N hN, rowSpace_fromRows, rowSpace_mul_eq_map]
  let a := Matrix.vecMulLinear A
  have hc := generator_le_observable a (rowSpace Cy)
  have ha := observable_invariant a (rowSpace Cy)
  exact sup_le ((Submodule.map_mono hc).trans ha) hc

theorem matrixObservablePairs_feasible {p n k : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (Cy : Matrix (Fin p) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K)
    (hN : N.mulVecLin.range = (Matrix.fromRows (Cy * A) Cy).mulVecLin.ker) :
    let W := matrixObservablePairs A Cy N
    pi2 W ≤ pi1 W ∧ ∀ lam : K, piLam lam W = pi1 W := by
  apply observablePair_feasible
  rw [ker_rowCompression_eq_rowSpace _ N hN, rowSpace_fromRows]
  exact le_sup_right

/-- Matrix-generated row pairs agree with the image of the actual matrix row
space under the common linear map. -/
theorem pairRowSpace_eq_observablePair_map {I : Type*} [Fintype I] {n k : ℕ}
    (L : Matrix I (Fin n) K) (A : Matrix (Fin n) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K) :
    pairRowSpace (L * N) (L * (A * N)) =
      (rowSpace L).map (observablePair (Matrix.vecMulLinear A) (Matrix.vecMulLinear N)) := by
  rw [pairRowSpace, rowSpace, Submodule.map_span]
  congr 1
  ext v
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨L i, ⟨i, rfl⟩, ?_⟩
    apply Prod.ext
    · rfl
    · change ((L i ᵥ* A) ᵥ* N) = (L * (A * N)) i
      rw [Matrix.vecMul_vecMul]
      rfl
  · rintro ⟨w, ⟨i, rfl⟩, rfl⟩
    refine ⟨i, ?_⟩
    apply Prod.ext
    · rfl
    · change (L * (A * N)) i = ((L i ᵥ* A) ᵥ* N)
      rw [Matrix.vecMul_vecMul]
      rfl

/-- Maximality for the compressed pair of any actual row matrix over an
algebraically closed field. -/
theorem le_matrixObservablePairs_of_spectral [IsAlgClosed K] {I : Type*} [Fintype I] {p n k : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (Cy : Matrix (Fin p) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K)
    (hN : N.mulVecLin.range = (Matrix.fromRows (Cy * A) Cy).mulVecLin.ker)
    (L : Matrix I (Fin n) K)
    (hle : rowSpace (L * (A * N)) ≤ rowSpace (L * N))
    (hspec : ∀ lam : K, (lam • (L * N) - L * (A * N)).rank = (L * N).rank) :
    pairRowSpace (L * N) (L * (A * N)) ≤ matrixObservablePairs A Cy N := by
  have ha : pi2 (pairRowSpace (L * N) (L * (A * N))) ≤
      pi1 (pairRowSpace (L * N) (L * (A * N))) := by
    rw [pi2_pairRowSpace, pi1_pairRowSpace]
    exact hle
  have hs (lam : K) : finrank K ↥(piLam lam (pairRowSpace (L * N) (L * (A * N)))) =
      finrank K ↥(pi1 (pairRowSpace (L * N) (L * (A * N)))) := by
    rw [piLam_pairRowSpace, pi1_pairRowSpace, ← rank_eq_finrank_rowSpace, ← rank_eq_finrank_rowSpace]
    exact hspec lam
  rw [pairRowSpace_eq_observablePair_map L A N] at ha hs ⊢
  exact observablePair_maximal _ _ _ _ (matrixObservable_contains_compression_kernel A Cy N hN) ha hs

theorem observableStage_mono (A : End K E) (C : Submodule K E) :
    Monotone (observableStage A C) := by
  apply monotone_nat_of_le_succ
  intro i
  induction i with
  | zero => exact bot_le
  | succ i ih => exact sup_le_sup_left (Submodule.map_mono ih) _

theorem observableStage_le (A : End K E) (C : Submodule K E) (i : ℕ) :
    observableStage A C i ≤ observableSpace A C := by
  induction i with
  | zero => exact bot_le
  | succ i ih =>
    exact sup_le (generator_le_observable A C)
      ((Submodule.map_mono ih).trans (observable_invariant A C))

theorem observableSpace_le_of_invariant (A : End K E) {C O : Submodule K E}
    (hC : C ≤ O) (hO : O.map A ≤ O) : observableSpace A C ≤ O := by
  apply iSup_le
  intro j
  induction j with
  | zero =>
    rw [pow_zero, show (1 : End K E) = LinearMap.id from rfl, Submodule.map_id]
    exact hC
  | succ j ih =>
    rw [pow_succ']
    change C.map (A.comp (A ^ j : End K E)) ≤ O
    rw [Submodule.map_comp]
    exact (Submodule.map_mono ih).trans hO

theorem observableStage_eq_of_stable (A : End K E) (C : Submodule K E) {i : ℕ}
    (hi : observableStage A C i = observableStage A C (i + 1)) :
    observableStage A C i = observableSpace A C := by
  have hC : C ≤ observableStage A C (i + 1) := le_sup_left
  have hA : (observableStage A C i).map A ≤ observableStage A C (i + 1) := le_sup_right
  rw [← hi] at hC
  have hA' : (observableStage A C i).map A ≤ observableStage A C i := hA.trans hi.ge
  exact le_antisymm (observableStage_le A C i) (observableSpace_le_of_invariant A hC hA')

/-- At most the ambient dimension many filtration steps suffice, including
the case of an empty ambient space. -/
theorem observableStage_finrank_eq [FiniteDimensional K E] (A : End K E) (C : Submodule K E) :
    observableStage A C (finrank K E) = observableSpace A C := by
  let d := finrank K E
  let S := observableStage A C
  let O := observableSpace A C
  change S d = O
  by_contra hn
  have hg (i : ℕ) (hi : i < d) : S i < S (i + 1) := by
    apply lt_of_le_of_ne (observableStage_mono A C (Nat.le_succ i))
    intro h
    have hO : S i = O := observableStage_eq_of_stable A C h
    exact hn (le_antisymm (observableStage_le A C d)
      (hO ▸ (observableStage_mono A C hi.le)))
  have hcount (i : ℕ) (hi : i ≤ d) : i ≤ finrank K ↥(S i) := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have ht := Submodule.finrank_lt_finrank_of_lt (hg i (by omega))
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) ht)
  have hproper : S d < O := lt_of_le_of_ne (observableStage_le A C d) hn
  have hstrict := Submodule.finrank_lt_finrank_of_lt hproper
  have hO := Submodule.finrank_le O
  exact (not_lt_of_ge ((hO.trans (hcount d le_rfl)))) hstrict

/-- The common row-pair kernel is contained in the observable row space. -/
theorem observablePair_ker_le {A : End K E} {f : E →ₗ[K] F} {C : Submodule K E}
    (h : f.ker ≤ observableSpace A C) :
    (observablePair A f).ker ≤ observableSpace A C := by
  intro x hx
  apply h
  exact congrArg Prod.fst (LinearMap.mem_ker.mp hx)

theorem matrixObservablePairs_preimage {p n k : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (Cy : Matrix (Fin p) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K)
    (hN : N.mulVecLin.range = (Matrix.fromRows (Cy * A) Cy).mulVecLin.ker) :
    (matrixObservablePairs A Cy N).comap
      (observablePair (Matrix.vecMulLinear A) (Matrix.vecMulLinear N)) = matrixObservable A Cy := by
  exact comap_map_observable _ _ (observablePair_ker_le
    (matrixObservable_contains_compression_kernel A Cy N hN))

/-- The recursive finite filtration is exactly the span of the first
iterates, with an empty span at stage zero. -/
theorem observableStage_eq_iSup (A : End K E) (C : Submodule K E) (j : ℕ) :
    observableStage A C j = ⨆ i : Fin j, C.map (A ^ (i : ℕ) : End K E) := by
  induction j with
  | zero => simp [observableStage]
  | succ j ih =>
    rw [observableStage, ih, Submodule.map_iSup]
    apply le_antisymm
    · apply sup_le
      · have h := le_iSup (fun i : Fin (j + 1) => C.map (A ^ (i : ℕ) : End K E)) 0
        change C.map (A ^ 0 : End K E) ≤ _ at h
        rw [pow_zero, show (1 : End K E) = LinearMap.id from rfl, Submodule.map_id] at h
        exact h
      · apply iSup_le
        intro i
        rw [← Submodule.map_comp]
        change C.map (A * A ^ (i : ℕ) : End K E) ≤ _
        rw [← pow_succ']
        exact le_iSup (fun l : Fin (j + 1) => C.map (A ^ (l : ℕ) : End K E)) i.succ
    · apply iSup_le
      intro i
      refine Fin.cases ?_ (fun l => ?_) i
      · change C.map (A ^ 0 : End K E) ≤ _
        rw [pow_zero, show (1 : End K E) = LinearMap.id from rfl, Submodule.map_id]
        exact le_sup_left
      · change C.map (A ^ ((l : ℕ) + 1) : End K E) ≤ _
        rw [pow_succ']
        change C.map (A.comp (A ^ (l : ℕ))) ≤ _
        rw [Submodule.map_comp]
        exact (le_iSup (fun l : Fin j => (C.map (A ^ (l : ℕ) : End K E)).map A) l).trans le_sup_right

theorem vecMulLinear_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (i : ℕ) :
    Matrix.vecMulLinear (A ^ i) = (Matrix.vecMulLinear A : End K (Fin n → K)) ^ i := by
  classical
  induction i with
  | zero =>
    apply LinearMap.ext
    intro x
    simpa only [pow_zero, Matrix.vecMulLinear_apply, Matrix.vecMul_one] using
      (show x = (1 : End K (Fin n → K)) x from rfl)
  | succ i ih =>
    rw [pow_succ A, pow_succ' (Matrix.vecMulLinear A)]
    apply LinearMap.ext
    intro x
    change x ᵥ* (A ^ i * A) = (Matrix.vecMulLinear A) (((Matrix.vecMulLinear A) ^ i) x)
    rw [← ih]
    simp only [Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul]

/-- For matrix input the observable subspace is the row span of the first
`n` blocks `Cy * A^i`. -/
theorem matrixObservable_eq_finite_rowSpan {p n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (Cy : Matrix (Fin p) (Fin n) K) :
    matrixObservable A Cy = ⨆ i : Fin n, rowSpace (Cy * A ^ (i : ℕ)) := by
  unfold matrixObservable
  have h := observableStage_finrank_eq (Matrix.vecMulLinear A) (rowSpace Cy)
  have hd : finrank K (Fin n → K) = n := by simp [Module.finrank_pi_fintype]
  rw [hd, observableStage_eq_iSup] at h
  rw [← h]
  apply congrArg iSup
  funext i
  rw [rowSpace_mul_eq_map, vecMulLinear_pow]

/-- The image dimension is the observable dimension minus the common
row-pair kernel dimension (written without truncated subtraction). -/
theorem matrixObservablePairs_finrank_add_ker {p n k : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (Cy : Matrix (Fin p) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K)
    (hN : N.mulVecLin.range = (Matrix.fromRows (Cy * A) Cy).mulVecLin.ker) :
    finrank K ↥(matrixObservablePairs A Cy N) +
        finrank K ↥(observablePair (Matrix.vecMulLinear A) (Matrix.vecMulLinear N)).ker =
      finrank K ↥(matrixObservable A Cy) :=
  finrank_map_observable _ _ (observablePair_ker_le
    (matrixObservable_contains_compression_kernel A Cy N hN))

/-- The fixed rows give a necessary subspace test before any degree search. -/
theorem prescribedPair_le_matrixObservablePairs [IsAlgClosed K] {p r₀ r n k : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (Cy : Matrix (Fin p) (Fin n) K)
    (N : Matrix (Fin n) (Fin k) K)
    (hN : N.mulVecLin.range = (Matrix.fromRows (Cy * A) Cy).mulVecLin.ker)
    (L₀ : Matrix (Fin r₀) (Fin n) K) (R : Matrix (Fin r) (Fin n) K)
    (hle : let L := Matrix.fromRows L₀ R
      rowSpace (L * (A * N)) ≤ rowSpace (L * N))
    (hspec : let L := Matrix.fromRows L₀ R
      ∀ lam : K, (lam • (L * N) - L * (A * N)).rank = (L * N).rank) :
    pairRowSpace (L₀ * N) (L₀ * (A * N)) ≤ matrixObservablePairs A Cy N := by
  let L := Matrix.fromRows L₀ R
  have hsub : rowSpace L₀ ≤ rowSpace L := by
    change rowSpace L₀ ≤ rowSpace (Matrix.fromRows L₀ R)
    rw [rowSpace_fromRows]
    exact le_sup_left
  have hpair : pairRowSpace (L₀ * N) (L₀ * (A * N)) ≤ pairRowSpace (L * N) (L * (A * N)) := by
    rw [pairRowSpace_eq_observablePair_map L₀ A N, pairRowSpace_eq_observablePair_map L A N]
    exact Submodule.map_mono hsub
  exact hpair.trans (le_matrixObservablePairs_of_spectral A Cy N hN L hle hspec)
