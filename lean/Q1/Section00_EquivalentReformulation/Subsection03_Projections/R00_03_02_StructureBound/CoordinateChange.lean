import Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.R00_02_01_AttainablePairs.BasisChange

/-!
00.03.02 附注（坐标变换到 `S`）的代数核心：
右乘可逆矩阵 `Y_S` 保持行空间的秩，并把行空间协变地搬到新坐标。
`Y_S` 的具体构造与位长估计仍属算法层。
-/

namespace Q1.Section00_EquivalentReformulation.Subsection03_Projections.StructureBound

open Module LinearMap Matrix
open Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.AttainablePairs
open Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion

variable {K : Type*} [Field K] {n k l : Type*}
  [Fintype n] [Fintype k] [Fintype l] [DecidableEq k]

/-- 右乘 `Y` 把行空间协变地搬到新坐标：`row(XY) = row(X)·Y`。 -/
theorem rowSpace_mul_eq_map (X : Matrix n k K) (Y : Matrix k l K) :
    rowSpace (X * Y) = (rowSpace X).map (rowMul Y) := by
  rw [rowSpace, rowSpace, Submodule.map_span]
  congr 1
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨X i, ⟨i, rfl⟩, ?_⟩
    show rowMul Y (X i) = (X * Y) i
    funext j
    simp [rowMul, Matrix.mulVecLin, Matrix.vecMul, dotProduct, Matrix.mul_apply]
  · rintro ⟨x, ⟨i, rfl⟩, hx⟩
    refine ⟨i, ?_⟩
    rw [← hx]
    show (X * Y) i = rowMul Y (X i)
    funext j
    simp [rowMul, Matrix.mulVecLin, Matrix.vecMul, dotProduct, Matrix.mul_apply]

/-- 可逆换基保持行空间维数（坐标变换不改变秩）。 -/
theorem finrank_rowSpace_mul_isUnit (X : Matrix n k K) (Q : Matrix k k K)
    (hQ : IsUnit Q.det) :
    finrank K (rowSpace (X * Q)) = finrank K (rowSpace X) := by
  rw [rowSpace_mul_eq_map]
  exact LinearEquiv.finrank_map_eq (rowMulEquiv Q hQ) (rowSpace X)


/-- 由行向量空间的线性等价 `e` 得到的换基矩阵 `Y`（满足 `rowMul Y = e`）。 -/
noncomputable def matrixOfLinearEquiv (e : (k → K) ≃ₗ[K] (k → K)) :
    Matrix k k K :=
  (LinearMap.toMatrix' e.toLinearMap)ᵀ

/-- `matrixOfLinearEquiv e` 通过 `rowMul` 实现的正是 `e`。 -/
@[simp] theorem rowMul_matrixOfLinearEquiv (e : (k → K) ≃ₗ[K] (k → K)) :
    rowMul (matrixOfLinearEquiv e) = e.toLinearMap := by
  ext x
  simp [matrixOfLinearEquiv, rowMul]

/-- 用 `e` 的矩阵作 `Y_S` 时，行空间按 `e` 协变。 -/
theorem rowSpace_mul_matrixOfLinearEquiv (X : Matrix n k K)
    (e : (k → K) ≃ₗ[K] (k → K)) :
    rowSpace (X * matrixOfLinearEquiv e) = (rowSpace X).map e.toLinearMap := by
  rw [rowSpace_mul_eq_map, rowMul_matrixOfLinearEquiv]


/-- `matrixOfLinearEquiv e` 的行列式是可逆元。 -/
theorem isUnit_det_matrixOfLinearEquiv (e : (k → K) ≃ₗ[K] (k → K)) :
    IsUnit (matrixOfLinearEquiv e).det := by
  rw [matrixOfLinearEquiv, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
  rw [isUnit_iff_exists_inv]
  refine ⟨LinearMap.toMatrix' e.symm.toLinearMap, ?_⟩
  rw [← LinearMap.toMatrix'_comp]
  simp


/-- `matrixOfLinearEquiv e` 作为矩阵是单位。 -/
theorem isUnit_matrixOfLinearEquiv (e : (k → K) ≃ₗ[K] (k → K)) :
    IsUnit (matrixOfLinearEquiv e) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  exact isUnit_det_matrixOfLinearEquiv e

/-- `matrixOfLinearEquiv e` 给出的 `rowMulEquiv` 正是 `e`。 -/
theorem rowMulEquiv_matrixOfLinearEquiv (e : (k → K) ≃ₗ[K] (k → K)) :
    rowMulEquiv (matrixOfLinearEquiv e) (isUnit_det_matrixOfLinearEquiv e) = e := by
  ext x
  simp [rowMulEquiv, rowMul_matrixOfLinearEquiv]


section ExistsEquiv

variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- 两个等维子空间之间存在环境空间的线性等价，把一个送到另一个。 -/
theorem exists_linearEquiv_map_le_of_finrank_eq (S T : Submodule K V)
    (h : finrank K S = finrank K T) :
    ∃ e : V ≃ₗ[K] V, S.map e.toLinearMap ≤ T := by
  classical
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl S
  obtain ⟨R, hR⟩ := Submodule.exists_isCompl T
  have hQdim : finrank K Q = finrank K R := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hQ
    have h2 := Submodule.finrank_add_eq_of_isCompl hR
    omega
  let eS : S ≃ₗ[K] T := LinearEquiv.ofFinrankEq S T h
  let eQ : Q ≃ₗ[K] R := LinearEquiv.ofFinrankEq Q R hQdim
  let eProd := eS.prodCongr eQ
  let e : V ≃ₗ[K] V :=
    (Submodule.prodEquivOfIsCompl S Q hQ).symm.trans
      (eProd.trans (Submodule.prodEquivOfIsCompl T R hR))
  refine ⟨e, ?_⟩
  rintro v ⟨s, hs, rfl⟩
  have hsymm : (Submodule.prodEquivOfIsCompl S Q hQ).symm (⟨s, hs⟩ : S) =
      ((⟨s, hs⟩ : S), (0 : Q)) := by
    apply (Submodule.prodEquivOfIsCompl S Q hQ).injective
    rw [LinearEquiv.apply_symm_apply]
    simp
  change e (s : V) ∈ T
  simp only [e, LinearEquiv.trans_apply, hsymm, map_zero]
  simp only [eProd, LinearEquiv.prodCongr_apply, map_zero]
  change ((T.subtype.coprod R.subtype) (eS ⟨s, hs⟩, (0 : R))) ∈ T
  simp only [LinearMap.coprod_apply]
  simpa using Submodule.add_mem T (eS ⟨s, hs⟩).2 (Submodule.zero_mem R)

/-- 两个等维子空间之间存在环境空间的线性等价，把一个**精确**送到另一个。 -/
theorem exists_linearEquiv_map_eq_of_finrank_eq (S T : Submodule K V)
    (h : finrank K S = finrank K T) :
    ∃ e : V ≃ₗ[K] V, S.map e.toLinearMap = T := by
  obtain ⟨e, he⟩ := exists_linearEquiv_map_le_of_finrank_eq S T h
  refine ⟨e, ?_⟩
  have hdim : finrank K ↥(S.map e.toLinearMap) = finrank K ↥T := by
    rw [LinearEquiv.finrank_map_eq e S, h]
  exact Submodule.eq_of_le_of_finrank_eq he hdim

end ExistsEquiv


section FirstCoord

variable {m : ℕ}

/-- 把 `Fin ℓ → K` 放进 `Fin m → K` 的前 `ℓ` 个坐标。 -/
noncomputable def firstCoordMap (ℓ : ℕ) (h : ℓ ≤ m) :
    (Fin ℓ → K) →ₗ[K] (Fin m → K) where
  toFun y i := if hi : i.val < ℓ then y ⟨i.val, hi⟩ else 0
  map_add' x y := by
    ext i
    by_cases hi : i.val < ℓ <;> simp [hi]
  map_smul' c x := by
    ext i
    by_cases hi : i.val < ℓ <;> simp [hi]

/-- 前 `ℓ` 个坐标构成的子空间。 -/
noncomputable def firstCoordSubmodule (ℓ : ℕ) (h : ℓ ≤ m) :
    Submodule K (Fin m → K) :=
  LinearMap.range (firstCoordMap (K := K) (m := m) ℓ h)

/-- 前 `ℓ` 个坐标子空间的维数是 `ℓ`。 -/
theorem finrank_firstCoordSubmodule (ℓ : ℕ) (h : ℓ ≤ m) :
    finrank K (firstCoordSubmodule (K := K) (m := m) ℓ h) = ℓ := by
  rw [firstCoordSubmodule, LinearMap.finrank_range_of_inj]
  · simp
  · intro x y hxy
    ext i
    have hcongr := congrFun hxy ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩
    simpa [firstCoordMap] using hcongr

/-- 任意 `ℓ` 维子空间都可被某个环境等价精确送到前 `ℓ` 个坐标。 -/
theorem exists_linearEquiv_map_eq_firstCoord (S : Submodule K (Fin m → K))
    (ℓ : ℕ) (hℓ : ℓ ≤ m) (hS : finrank K S = ℓ) :
    ∃ e : (Fin m → K) ≃ₗ[K] (Fin m → K),
      S.map e.toLinearMap = firstCoordSubmodule (K := K) (m := m) ℓ hℓ := by
  refine exists_linearEquiv_map_eq_of_finrank_eq S
    (firstCoordSubmodule (K := K) (m := m) ℓ hℓ) ?_
  rw [finrank_firstCoordSubmodule, hS]

/-- 行空间版本的 `Y_S` 存在性：右乘可逆矩阵可把行空间放到前 `ℓ` 个坐标。 -/
theorem exists_matrix_rowSpace_eq_firstCoord (X : Matrix n (Fin m) K)
    (ℓ : ℕ) (hℓ : ℓ ≤ m) (hX : finrank K (rowSpace X) = ℓ) :
    ∃ Y : Matrix (Fin m) (Fin m) K, IsUnit Y.det ∧
      rowSpace (X * Y) = firstCoordSubmodule (K := K) (m := m) ℓ hℓ := by
  obtain ⟨e, he⟩ := exists_linearEquiv_map_eq_firstCoord (rowSpace X) ℓ hℓ hX
  refine ⟨matrixOfLinearEquiv e, isUnit_det_matrixOfLinearEquiv e, ?_⟩
  rw [rowSpace_mul_matrixOfLinearEquiv, he]


/-- 前 `ℓ` 个坐标子空间的成员刻画：尾坐标全为零。 -/
theorem mem_firstCoordSubmodule_iff (ℓ : ℕ) (h : ℓ ≤ m) (x : Fin m → K) :
    x ∈ firstCoordSubmodule (K := K) (m := m) ℓ h ↔
      ∀ i : Fin m, ℓ ≤ i.val → x i = 0 := by
  constructor
  · rintro ⟨y, rfl⟩ i hi
    have hlt : ¬ i.val < ℓ := by omega
    simp [firstCoordMap, hlt]
  · intro hx
    refine ⟨fun j => x ⟨j.val, Nat.lt_of_lt_of_le j.isLt h⟩, ?_⟩
    ext i
    by_cases hi : i.val < ℓ
    · simp [firstCoordMap, hi]
    · have htail : ℓ ≤ i.val := by omega
      simp [firstCoordMap, hi, hx i htail]


/-- `Y_S` 的显式效果：右乘后可逆矩阵使所有行的尾坐标为零。 -/
theorem exists_matrix_rows_tail_zero (X : Matrix n (Fin m) K)
    (ℓ : ℕ) (hℓ : ℓ ≤ m) (hX : finrank K (rowSpace X) = ℓ) :
    ∃ Y : Matrix (Fin m) (Fin m) K, IsUnit Y.det ∧
      ∀ i : n, ∀ j : Fin m, ℓ ≤ j.val → (X * Y) i j = 0 := by
  obtain ⟨Y, hY, hspace⟩ := exists_matrix_rowSpace_eq_firstCoord X ℓ hℓ hX
  refine ⟨Y, hY, ?_⟩
  intro i j hj
  have hrow : (X * Y) i ∈ rowSpace (X * Y) :=
    Submodule.subset_span ⟨i, rfl⟩
  rw [hspace] at hrow
  exact (mem_firstCoordSubmodule_iff ℓ hℓ ((X * Y) i)).mp hrow j hj

end FirstCoord


/-- 右乘 `Y_S = matrixOfLinearEquiv e` 保持行空间维数。 -/
theorem finrank_rowSpace_mul_matrixOfLinearEquiv (X : Matrix n k K)
    (e : (k → K) ≃ₗ[K] (k → K)) :
    finrank K (rowSpace (X * matrixOfLinearEquiv e)) = finrank K (rowSpace X) := by
  rw [rowSpace_mul_matrixOfLinearEquiv]
  exact LinearEquiv.finrank_map_eq e (rowSpace X)

end Q1.Section00_EquivalentReformulation.Subsection03_Projections.StructureBound
