import Q1.LinearAlgebra.Compression.Internal.RankIdentity
import Q1.LinearAlgebra.RowCore.Basic

/-! 压缩判据的辅助层：行堆叠形式的秩恒等式、`ker [L; P] = N (ker (L N))` 与映射复合。 -/

namespace Q1.LinearAlgebra.Compression

open Matrix

variable {K : Type*} [Field K]

/-- `rank [X; P] = rank P + rank (X N)`，`N` 的列张成 `ker P`。 -/
theorem rank_fromRows_eq_rank_add_mul {m n p k : Type*}
    [Fintype m] [Fintype n] [Fintype p] [Fintype k]
    (P : Matrix p n K) (X : Matrix m n K) (N : Matrix n k K)
    (hN : N.mulVecLin.range = P.mulVecLin.ker) :
    (Matrix.fromRows X P).rank = P.rank + (X * N).rank := by
  rw [Q1.LinearAlgebra.RowCore.rank_fromRows_comm (A := X) (B := P)]
  rw [rank_fromRows_add_map]
  congr 1
  have hrange : (X * N).mulVecLin.range =
      Submodule.map X.mulVecLin P.mulVecLin.ker := by
    rw [Matrix.mulVecLin_mul, LinearMap.range_comp, hN]
  have hrank : (X * N).rank = Module.finrank K ↥((X * N).mulVecLin.range) :=
    (Matrix.finrank_range_mulVecLin _).symm
  rw [hrank, hrange]

/-- `ker [L; P] = N (ker (L N))`。 -/
theorem ker_fromRows_eq_map {m p n k : Type*}
    [Fintype m] [Fintype p] [Fintype n] [Fintype k]
    (L : Matrix m n K) (P : Matrix p n K) (N : Matrix n k K)
    (hN : N.mulVecLin.range = P.mulVecLin.ker) :
    (Matrix.fromRows L P).mulVecLin.ker =
      Submodule.map N.mulVecLin ((L * N).mulVecLin.ker) := by
  ext v
  constructor
  · intro hv
    have hv' : (Matrix.fromRows L P).mulVec v = 0 := hv
    have hL : L.mulVec v = 0 := by
      funext i
      have := congrFun hv' (Sum.inl i)
      simpa [Matrix.fromRows_mulVec] using this
    have hP : P.mulVec v = 0 := by
      funext i
      have := congrFun hv' (Sum.inr i)
      simpa [Matrix.fromRows_mulVec] using this
    have hPker : v ∈ P.mulVecLin.ker := hP
    have hrange : v ∈ N.mulVecLin.range := by
      rw [hN]
      exact hPker
    obtain ⟨w, hw⟩ := hrange
    have hw' : N.mulVec w = v := hw
    refine Submodule.mem_map.mpr ⟨w, ?_, ?_⟩
    · show (L * N).mulVec w = 0
      have hmul : (L * N).mulVec w = L.mulVec (N.mulVec w) := by
        have h := congrArg (fun g : (k → K) →ₗ[K] (m → K) => g w)
          (Matrix.mulVecLin_mul (M := L) (N := N))
        simpa only [LinearMap.comp_apply, Matrix.mulVecLin_apply] using h
      rw [hmul, hw', hL]
    · show N.mulVecLin w = v
      exact hw'
  · intro hv
    obtain ⟨w, hwker, hwv⟩ := Submodule.mem_map.mp hv
    have hwv' : N.mulVec w = v := by
      exact hwv
    have hLN : (L * N).mulVec w = 0 := hwker
    have hmul : (L * N).mulVec w = L.mulVec (N.mulVec w) := by
      have h := congrArg (fun g : (k → K) →ₗ[K] (m → K) => g w)
        (Matrix.mulVecLin_mul (M := L) (N := N))
      simpa only [LinearMap.comp_apply, Matrix.mulVecLin_apply] using h
    have hL : L.mulVec v = 0 := by
      rw [← hwv', ← hmul]
      exact hLN
    have hP : P.mulVec v = 0 := by
      have hmem : N.mulVec w ∈ P.mulVecLin.ker := by
        rw [← hN]
        exact ⟨w, rfl⟩
      rw [← hwv']
      exact hmem
    show (Matrix.fromRows L P).mulVec v = 0
    rw [Matrix.fromRows_mulVec]
    funext i
    cases i with
    | inl i => simpa using congrFun hL i
    | inr i => simpa using congrFun hP i

/-- 两个 `Submodule.map` 的复合。 -/
theorem map_ker_eq {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    (LA : Matrix m n K) (N : Matrix n k K) (S : Submodule K (k → K)) :
    Submodule.map LA.mulVecLin (Submodule.map N.mulVecLin S) =
      Submodule.map (LA * N).mulVecLin S := by
  rw [← Submodule.map_comp (f := N.mulVecLin) (g := LA.mulVecLin)]
  rw [Matrix.mulVecLin_mul]

end Q1.LinearAlgebra.Compression
