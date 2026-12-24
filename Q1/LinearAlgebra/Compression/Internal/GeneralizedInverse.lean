import Mathlib

/-!
# 内逆的存在性

任意有限矩阵 `B` 都有内逆 `G`，满足 `B G B = B`。这是 §3.9 中“取任一内逆”
所依据的存在性事实。
-/

namespace Q1.LinearAlgebra.Compression

open Matrix

/-- 任意矩阵都有一个内逆。 -/
theorem exists_generalizedInverse {K : Type*} [Field K] {n m : Type*}
    [Fintype n] [Fintype m] (B : Matrix n m K) :
    ∃ G : Matrix m n K, B * G * B = B := by
  classical
  let F := Matrix.toLin' B
  let P := F.rangeRestrict
  let J := F.range.subtype
  obtain ⟨T, hT⟩ := LinearMap.exists_leftInverse_of_injective J
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hP : Function.Surjective P := by
    rintro ⟨y, x, hx⟩
    exact ⟨x, Subtype.ext hx⟩
  obtain ⟨S, hS⟩ := LinearMap.exists_rightInverse_of_surjective P
    (LinearMap.range_eq_top.mpr hP)
  refine ⟨LinearMap.toMatrix' (S.comp T), Matrix.toLin'.injective ?_⟩
  simp only [Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
  apply LinearMap.ext
  intro x
  change F (S (T (F x))) = F x
  have ht : T (F x) = P x := LinearMap.congr_fun hT (P x)
  rw [ht]
  exact congrArg Subtype.val (LinearMap.congr_fun hS (P x))

end Q1.LinearAlgebra.Compression
