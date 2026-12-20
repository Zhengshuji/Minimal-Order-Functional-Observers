import Mathlib
import Q1.Section00_EquivalentReformulation.Subsection03_Projections.R00_03_02_StructureBound.CoordinateChange

/-!
`Q1/Section02_FeasibilityCertificates/Subsection04_RationalData/R02_04_01_IntegerCompletion/BitLength.lean`

02.04.01 整数补基与位长：Cramer 界与有序补基：**Cramer 法则的分子/分母界**。

数学内容：对整数方阵 `B`，其伴随矩阵元素是 `(k-1)×(k-1)` 子式，故 `|adj B i j| ≤ k! M^k`；
`B⁻¹`（作为有理矩阵）的元素分子分母分别整除 `adj B i j` 与 `det B`，从而都受 `k! M^k` 控制。
这是把 `Y_S` 的元素写成子式之比、进而给出 `Y_S` 元素位长的关键一步。

文件末尾把逆矩阵的高度界接到给定整数补基的坐标变换。
-/

namespace Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.IntegerCompletion

open Matrix Finset
open Q1.Section00_EquivalentReformulation.Subsection03_Projections.StructureBound

/-- **行列式的置换展开界**：若整数方阵 `A` 的元素绝对值不超过 `M`，则 `|det A| ≤ k! · M^k`。
证明用 `det = ∑ σ, sign σ · ∏ i, A (σ i) i`、`|sign σ| = 1` 与逐项 `∏ ≤ M^k`。 -/
theorem natAbs_det_le {k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ) (M : ℕ)
    (h : ∀ i j, (A i j).natAbs ≤ M) :
    A.det.natAbs ≤ k.factorial * M ^ k := by
  rw [Matrix.det_apply']
  have hterm : ∀ σ : Equiv.Perm (Fin k),
      (((↑↑(Equiv.Perm.sign σ) : ℤ) * ∏ i, A (σ i) i).natAbs) ≤ M ^ k := by
    intro σ
    rw [Int.natAbs_mul]
    have hsign : (↑↑(Equiv.Perm.sign σ) : ℤ).natAbs = 1 := by
      rw [← Int.isUnit_iff_natAbs_eq]
      exact Units.isUnit (Equiv.Perm.sign σ)
    rw [hsign, one_mul]
    have hprod : (∏ i, A (σ i) i).natAbs = ∏ i, (A (σ i) i).natAbs :=
      map_prod Int.natAbsHom (fun i => A (σ i) i) Finset.univ
    rw [hprod]
    calc (∏ i, (A (σ i) i).natAbs)
        ≤ M ^ (Finset.univ : Finset (Fin k)).card :=
          Finset.prod_le_pow_card _ _ _ (fun i _ => h (σ i) i)
      _ = M ^ k := by simp
  calc (∑ σ : Equiv.Perm (Fin k), (↑↑(Equiv.Perm.sign σ) : ℤ) * ∏ i, A (σ i) i).natAbs
      ≤ ∑ σ : Equiv.Perm (Fin k),
          (((↑↑(Equiv.Perm.sign σ) : ℤ) * ∏ i, A (σ i) i).natAbs) :=
        Int.natAbs_sum_le _ _
    _ ≤ ∑ σ : Equiv.Perm (Fin k), M ^ k := Finset.sum_le_sum (fun σ _ => hterm σ)
    _ = k.factorial * M ^ k := by
        simp [Finset.sum_const, Fintype.card_perm, Fintype.card_fin]

/-- **伴随矩阵元素的界**：整数方阵 `B` 的元素绝对值不超过 `M ≥ 1` 时，
`|adj B i j| ≤ k! · M^k`（`adjugate_apply` 把元素写成一次行替换后的行列式）。 -/
theorem adjugate_entry_natAbs_le {k : ℕ} (B : Matrix (Fin k) (Fin k) ℤ) (M : ℕ) (hM : 1 ≤ M)
    (hB : ∀ i j, (B i j).natAbs ≤ M) (i j : Fin k) :
    (B.adjugate i j).natAbs ≤ k.factorial * M ^ k := by
  rw [Matrix.adjugate_apply]
  apply natAbs_det_le _ M
  intro i' j'
  rw [Matrix.updateRow_apply]
  by_cases h : i' = j
  · simp only [h, ite_true]
    by_cases h2 : j' = i
    · simp [Pi.single_eq_same, h2, hM]
    · have h3 : j' ≠ i := h2
      simp [Pi.single_eq_of_ne h3]
  · simp only [h, ite_false]
    exact hB i' j'

/-- **逆矩阵元素的有理表达式**：`B.det ≠ 0` 时，`B⁻¹` 在 `(i,j)` 处的元素等于
`Rat.divInt (adj B i j) B.det`（即 `adj/det` 的有理数）。 -/
theorem inv_entry_eq_divInt {k : ℕ} (B : Matrix (Fin k) (Fin k) ℤ) (hd : B.det ≠ 0)
    (i j : Fin k) :
    (((B.map (Int.castRingHom ℚ))⁻¹) i j) = Rat.divInt (B.adjugate i j) B.det := by
  have hdet : (B.map (Int.castRingHom ℚ)).det = (B.det : ℚ) := by
    have h := RingHom.map_det (Int.castRingHom ℚ) B
    rw [RingHom.mapMatrix_apply] at h
    exact h.symm
  have hadj : (B.map (Int.castRingHom ℚ)).adjugate = B.adjugate.map (Int.castRingHom ℚ) := by
    have h := RingHom.map_adjugate (Int.castRingHom ℚ) B
    simp only [RingHom.mapMatrix_apply] at h
    exact h.symm
  rw [Matrix.inv_def, Ring.inverse_eq_inv, hdet, Matrix.smul_apply, smul_eq_mul]
  rw [hadj, Matrix.map_apply, Rat.divInt_eq_div, div_eq_inv_mul]
  simp

/-- **逆矩阵元素的分子/分母界**：整数方阵 `B`（元素绝对值 ≤ `M`，`M ≥ 1`，`det B ≠ 0`）的
有理逆矩阵元素，其既约分子绝对值与分母都不超过 `k! · M^k`。 -/
theorem inv_entry_num_den_le {k : ℕ} (B : Matrix (Fin k) (Fin k) ℤ) (M : ℕ) (hM : 1 ≤ M)
    (hB : ∀ i j, (B i j).natAbs ≤ M) (hd : B.det ≠ 0) (i j : Fin k) :
    (((B.map (Int.castRingHom ℚ))⁻¹) i j).num.natAbs ≤ k.factorial * M ^ k ∧
      (((B.map (Int.castRingHom ℚ))⁻¹) i j).den ≤ k.factorial * M ^ k := by
  rw [inv_entry_eq_divInt B hd]
  constructor
  · have hdvd : (Rat.divInt (B.adjugate i j) B.det).num ∣ B.adjugate i j :=
      Rat.num_dvd _ hd
    have hdvd' : (Rat.divInt (B.adjugate i j) B.det).num.natAbs ∣
        (B.adjugate i j).natAbs := (Int.natAbs_dvd_natAbs).mpr hdvd
    by_cases hadj0 : B.adjugate i j = 0
    · have hq0 : Rat.divInt (B.adjugate i j) B.det = 0 := by
        rw [hadj0, Rat.divInt_eq_div]
        simp
      rw [hq0]
      simp only [Rat.zero_num, Int.natAbs_zero]
      exact Nat.zero_le _
    · exact le_trans (Nat.le_of_dvd (Int.natAbs_pos.mpr hadj0) hdvd')
        (adjugate_entry_natAbs_le B M hM hB i j)
  · have hdvd : (↑(Rat.divInt (B.adjugate i j) B.det).den : ℤ) ∣ B.det :=
      Rat.den_dvd _ _
    have hdvd' : (Rat.divInt (B.adjugate i j) B.det).den ∣ B.det.natAbs := by
      have := (Int.natAbs_dvd_natAbs).mpr hdvd
      simpa using this
    exact le_trans (Nat.le_of_dvd (Int.natAbs_pos.mpr hd) hdvd')
      (natAbs_det_le B M hB)

open Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.AttainablePairs
open Q1.Section00_EquivalentReformulation.Subsection01_Compression.CompressionCriterion

/-- Given an integer completion of a basis of the row space, its rational inverse
simultaneously normalizes the row space and satisfies the Cramer height bound. -/
theorem integer_completion_coordinate_change {m : ℕ} {ι : Type*} [Fintype ι]
    (X : Matrix ι (Fin m) ℚ) (ℓ : ℕ) (hℓ : ℓ ≤ m)
    (T : Matrix (Fin m) (Fin m) ℤ) (M : ℕ) (hM : 1 ≤ M)
    (hT : ∀ i j, (T i j).natAbs ≤ M) (hd : T.det ≠ 0)
    (hS : rowSpace X =
      (firstCoordSubmodule (K := ℚ) (m := m) ℓ hℓ).map
        (rowMul (T.map (Int.castRingHom ℚ)))) :
    let Y := (T.map (Int.castRingHom ℚ))⁻¹
    IsUnit Y.det ∧
      rowSpace (X * Y) = firstCoordSubmodule (K := ℚ) (m := m) ℓ hℓ ∧
      ∀ i j, (Y i j).num.natAbs ≤ m.factorial * M ^ m ∧
        (Y i j).den ≤ m.factorial * M ^ m := by
  dsimp only
  let B := T.map (Int.castRingHom ℚ)
  have hdet : B.det = (T.det : ℚ) := by
    have h := RingHom.map_det (Int.castRingHom ℚ) T
    rw [RingHom.mapMatrix_apply] at h
    exact h.symm
  have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr (by
    rw [hdet]
    exact_mod_cast hd)
  refine ⟨B.isUnit_nonsing_inv_det hu, ?_, inv_entry_num_den_le T M hM hT hd⟩
  have hone : rowMul (1 : Matrix (Fin m) (Fin m) ℚ) = LinearMap.id := by
    ext x i
    simp [rowMul]
  have hcancel (x : Fin m → ℚ) : rowMul B⁻¹ (rowMul B x) = x := by
    rw [← LinearMap.comp_apply, ← rowMul_mul, B.mul_nonsing_inv hu, hone]
    rfl
  rw [rowSpace_mul_eq_map, hS]
  ext x
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact (hcancel v).symm ▸ hv
  · intro hx
    exact ⟨rowMul B x, ⟨x, hx, rfl⟩, hcancel x⟩

/-- The product of the rational completion's denominators clears every entry. -/
theorem clear_completion_denominators {m : ℕ} (B : Matrix (Fin m) (Fin m) ℚ)
    (M : ℕ) (hnum : ∀ i j, (B i j).num.natAbs ≤ M)
    (hden : ∀ i j, (B i j).den ≤ M) :
    ∃ D : ℕ, D ≠ 0 ∧ D ≤ M ^ (m*m) ∧
      ∃ T : Matrix (Fin m) (Fin m) ℤ,
        T.map (Int.castRingHom ℚ) = (D : ℚ) • B ∧
        ∀ i j, (T i j).natAbs ≤ M * M ^ (m*m-1) := by
  let den (v : Fin m × Fin m) := (B v.1 v.2).den
  let D : ℕ := ∏ v, den v
  let rest (v : Fin m × Fin m) : ℕ := ∏ u ∈ univ.erase v, den u
  have hD (v : Fin m × Fin m) : rest v * den v = D :=
    Finset.prod_erase_mul univ den (mem_univ v)
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun v _ => (B v.1 v.2).den_nz)
  have hDb : D ≤ M ^ (m*m) := by
    simpa using Finset.prod_le_pow_card univ den M (fun v _ => hden v.1 v.2)
  let T : Matrix (Fin m) (Fin m) ℤ := fun i j => (B i j).num * (rest (i,j) : ℤ)
  refine ⟨D, hD0, hDb, T, ?_, ?_⟩
  · ext i j
    change ((T i j : ℤ) : ℚ) = (D : ℚ) * B i j
    simp only [T, Int.cast_mul, Int.cast_natCast]
    rw [← hD (i,j), Nat.cast_mul]
    change (↑(B i j).num : ℚ) * ↑(rest (i,j)) =
      ↑(rest (i,j)) * ↑(B i j).den * B i j
    have hden0 : (↑(B i j).den : ℚ) ≠ 0 := by exact_mod_cast (B i j).den_nz
    have hrat := Rat.num_div_den (B i j)
    rw [div_eq_iff hden0] at hrat
    rw [hrat]
    ring
  · intro i j
    have hrest : rest (i,j) ≤ M ^ (m*m-1) := by
      have h := Finset.prod_le_pow_card (univ.erase (i,j)) den M
        (fun v _ => hden v.1 v.2)
      simpa [rest, Finset.card_erase_of_mem (mem_univ (i,j))] using h
    simpa [T, Int.natAbs_mul] using Nat.mul_le_mul (hnum i j) hrest

/-- A bounded rational row-basis completion suffices for a bounded rational
coordinate change, with no separate integral-completion hypothesis. -/
theorem rational_completion_coordinate_change {m : ℕ} {ι : Type*} [Fintype ι]
    (X : Matrix ι (Fin m) ℚ) (ℓ : ℕ) (hℓ : ℓ ≤ m)
    (B : Matrix (Fin m) (Fin m) ℚ) (M : ℕ) (hM : 1 ≤ M)
    (hnum : ∀ i j, (B i j).num.natAbs ≤ M)
    (hden : ∀ i j, (B i j).den ≤ M) (hd : B.det ≠ 0)
    (hS : rowSpace X =
      (firstCoordSubmodule (K := ℚ) (m := m) ℓ hℓ).map (rowMul B)) :
    ∃ Y : Matrix (Fin m) (Fin m) ℚ, IsUnit Y.det ∧
      rowSpace (X * Y) = firstCoordSubmodule (K := ℚ) (m := m) ℓ hℓ ∧
      ∀ i j, (Y i j).num.natAbs ≤ m.factorial * (M * M ^ (m*m-1)) ^ m ∧
        (Y i j).den ≤ m.factorial * (M * M ^ (m*m-1)) ^ m := by
  obtain ⟨D, hD, _, T, hT, hb⟩ := clear_completion_denominators B M hnum hden
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  have hdet : T.det ≠ 0 := by
    have hm := RingHom.map_det (Int.castRingHom ℚ) T
    rw [RingHom.mapMatrix_apply, hT, Matrix.det_smul] at hm
    intro hz
    rw [hz, map_zero] at hm
    exact (mul_ne_zero (pow_ne_zero _ hDq) hd) hm.symm
  have hscale (x : Fin m → ℚ) : rowMul ((D : ℚ) • B) x = rowMul B ((D : ℚ) • x) := by
    ext j
    simp [rowMul, Matrix.mulVecLin, Matrix.vecMul, dotProduct, Finset.mul_sum,
      mul_left_comm]
  have hs' : rowSpace X =
      (firstCoordSubmodule (K := ℚ) (m := m) ℓ hℓ).map
        (rowMul (T.map (Int.castRingHom ℚ))) := by
    rw [hT, hS]
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨(D : ℚ)⁻¹ • v, Submodule.smul_mem _ _ hv, ?_⟩
      rw [hscale, smul_smul, mul_inv_cancel₀ hDq, one_smul]
    · rintro ⟨v, hv, rfl⟩
      exact ⟨(D : ℚ) • v, Submodule.smul_mem _ _ hv, (hscale v).symm⟩
  have hpos : 1 ≤ M * M ^ (m*m-1) := by
    exact Nat.one_le_iff_ne_zero.mpr
      (mul_ne_zero (by omega) (pow_ne_zero _ (by omega)))
  exact ⟨(T.map (Int.castRingHom ℚ))⁻¹,
    integer_completion_coordinate_change X ℓ hℓ T _ hpos hb hdet hs'⟩

/-- An independent set of bounded rows can be completed using only coordinate
unit vectors, so extending a selected row basis needs no additional height. -/
theorem extend_rows_with_coordinate_vectors {m : ℕ} {s : Set (Fin m → ℚ)}
    (hs : LinearIndepOn ℚ id s) (M : ℕ) (hM : 1 ≤ M)
    (hb : ∀ v ∈ s, ∀ i, (v i).num.natAbs ≤ M ∧ (v i).den ≤ M) :
    ∃ t : Set (Fin m → ℚ), s ⊆ t ∧
      t ⊆ s ∪ Set.range (Pi.basisFun ℚ (Fin m)) ∧
      LinearIndepOn ℚ id t ∧ Submodule.span ℚ t = ⊤ ∧
      ∀ v ∈ t, ∀ i, (v i).num.natAbs ≤ M ∧ (v i).den ≤ M := by
  let b := Pi.basisFun ℚ (Fin m)
  let u := s ∪ Set.range b
  have hsu : s ⊆ u := Set.subset_union_left
  have hspan : Submodule.span ℚ u = ⊤ := by
    apply top_unique
    calc ⊤ = Submodule.span ℚ (Set.range b) := b.span_eq.symm
      _ ≤ Submodule.span ℚ u := Submodule.span_mono Set.subset_union_right
  refine ⟨hs.extend hsu, hs.subset_extend hsu, hs.extend_subset hsu,
    hs.linearIndepOn_extend hsu, (hs.span_extend_eq_span hsu).trans hspan, ?_⟩
  intro v hv i
  rcases hs.extend_subset hsu hv with hv | ⟨j, rfl⟩
  · exact hb v hv i
  · change ((Pi.basisFun ℚ (Fin m) j) i).num.natAbs ≤ M ∧ _
    rw [Pi.basisFun_apply]
    by_cases h : i = j
    · subst i
      simpa using hM
    · have h' : j ≠ i := Ne.symm h
      simp [Pi.single_apply, h, h', hM]

/-- The first rows of an ordered completion represent exactly the image
of the first coordinate subspace under right multiplication. -/
theorem rowSpace_prefix_eq_map_firstCoord {m ℓ : ℕ} (hℓ : ℓ ≤ m)
    (B : Matrix (Fin m) (Fin m) ℚ) :
    rowSpace (B.submatrix (Fin.castLE hℓ) id) =
      (firstCoordSubmodule (K := ℚ) (m := m) ℓ hℓ).map (rowMul B) := by
  rw [rowSpace_eq_range_transpose_mulVecLin, firstCoordSubmodule,
    ← LinearMap.range_comp]
  congr 1
  apply (Pi.basisFun ℚ (Fin ℓ)).ext
  intro j
  rw [Pi.basisFun_apply]
  have hv : firstCoordMap (K := ℚ) (m := m) ℓ hℓ (Pi.single j 1) =
      Pi.single (Fin.castLE hℓ j) 1 := by
    ext k
    by_cases hk : k.val < ℓ
    · have hEq : (⟨k.val, hk⟩ : Fin ℓ) = j ↔ k = Fin.castLE hℓ j := by
        constructor
        · intro h
          exact Fin.ext (congrArg (fun x : Fin ℓ => x.val) h)
        · intro h
          exact Fin.ext (congrArg (fun x : Fin m => x.val) h)
      simp [firstCoordMap, Pi.single_apply, hEq, hk]
    · have hne : k ≠ Fin.castLE hℓ j := by
        intro h
        exact hk (h.symm ▸ j.isLt)
      simp [firstCoordMap, hk, Pi.single_apply, hne]
  rw [LinearMap.comp_apply, hv]
  ext k
  simp [rowMul, Matrix.mulVec_single_one]

/-- A row basis provided as the prefix of a bounded invertible rational
completion gives one normalized coordinate map with a Cramer height bound. -/
theorem bounded_change_from_ordered_completion {m ℓ : ℕ} {ι : Type*} [Fintype ι]
    (X : Matrix ι (Fin m) ℚ) (hℓ : ℓ ≤ m)
    (B : Matrix (Fin m) (Fin m) ℚ) (M : ℕ) (hM : 1 ≤ M)
    (hnum : ∀ i j, (B i j).num.natAbs ≤ M)
    (hden : ∀ i j, (B i j).den ≤ M) (hd : B.det ≠ 0)
    (hS : rowSpace X = rowSpace (B.submatrix (Fin.castLE hℓ) id)) :
    ∃ Y : Matrix (Fin m) (Fin m) ℚ, IsUnit Y.det ∧
      rowSpace (X * Y) = firstCoordSubmodule (K := ℚ) (m := m) ℓ hℓ ∧
      ∀ i j, (Y i j).num.natAbs ≤ m.factorial * (M * M ^ (m*m-1)) ^ m ∧
        (Y i j).den ≤ m.factorial * (M * M ^ (m*m-1)) ^ m := by
  exact rational_completion_coordinate_change X ℓ hℓ B M hM hnum hden hd
    (hS.trans (rowSpace_prefix_eq_map_firstCoord hℓ B))

/-- Assemble a square rational row-basis completion without changing the
order or height of the given independent rows. -/
theorem exists_ordered_completion {m ℓ : ℕ} (hℓ : ℓ ≤ m)
    (R : Matrix (Fin ℓ) (Fin m) ℚ) (hR : LinearIndependent ℚ R.row)
    (M : ℕ) (hM : 1 ≤ M)
    (hbound : ∀ i j, (R i j).num.natAbs ≤ M ∧ (R i j).den ≤ M) :
    ∃ B : Matrix (Fin m) (Fin m) ℚ, B.det ≠ 0 ∧
      B.submatrix (Fin.castLE hℓ) id = R ∧
      ∀ i j, (B i j).num.natAbs ≤ M ∧ (B i j).den ≤ M := by
  classical
  let s := Set.range R.row
  obtain ⟨t, hst, hsub, hti, htspan, htbound⟩ :=
    extend_rows_with_coordinate_vectors hR.linearIndepOn_id M hM (by
      rintro _ ⟨i, rfl⟩ j
      exact hbound i j)
  letI : Fintype ↑t := ((Set.finite_range R.row).union
    (Set.finite_range (Pi.basisFun ℚ (Fin m)))).subset hsub |>.fintype
  have hrange : Set.range (fun v : ↑t => (v : Fin m → ℚ)) = t := by
    ext v
    simp
  let bt := Module.Basis.mk hti (by
    change ⊤ ≤ Submodule.span ℚ (Set.range (fun v : ↑t => (v : Fin m → ℚ)))
    rw [hrange, htspan])
  have hcard : Fintype.card ↑t = m := by
    rw [← Module.finrank_eq_card_basis bt]
    simp
  let P (v : ↑t) : Prop := v.val ∈ s
  let left : Fin ℓ ≃ {v : ↑t // P v} := Equiv.ofBijective
    (fun i => ⟨⟨R.row i, hst ⟨i, rfl⟩⟩, ⟨i, rfl⟩⟩) (by
      constructor
      · intro i j h
        apply hR.injective
        exact congrArg (fun v : {v : ↑t // P v} => v.val.val) h
      · rintro ⟨⟨v, hv⟩, hv'⟩
        change v ∈ Set.range R.row at hv'
        obtain ⟨i, hi⟩ := hv'
        exact ⟨i, Subtype.ext (Subtype.ext hi)⟩)
  let right := Fintype.equivFin {v : ↑t // ¬ P v}
  let e := (Equiv.sumCongr left right.symm).trans (Equiv.sumCompl P)
  have he : ℓ + Fintype.card {v : ↑t // ¬ P v} = m := by
    simpa [hcard] using Fintype.card_congr e
  let f := (finSumFinEquiv.trans (finCongr he)).symm.trans e
  let B : Matrix (Fin m) (Fin m) ℚ := fun i => (f i).val
  have hli : LinearIndependent ℚ B.row := hti.comp f f.injective
  have hd : B.det ≠ 0 := by
    have hu : IsUnit B := Matrix.linearIndependent_row_iff_isUnit.mp hli
    rw [Matrix.isUnit_iff_isUnit_det] at hu
    exact isUnit_iff_ne_zero.mp hu
  refine ⟨B, hd, ?_, fun i j => htbound (f i).val (f i).property j⟩
  ext i j
  have hidx : (finSumFinEquiv.trans (finCongr he)) (Sum.inl i) = Fin.castLE hℓ i := by
    apply Fin.ext
    simp [finSumFinEquiv_apply_left]
  change (f (Fin.castLE hℓ i)).val j = R i j
  rw [← hidx]
  simp [f, e, left, Equiv.sumCompl] <;> rfl

/-- Existence of a height-bounded coordinate change directly from the
entries of a rational row-generating matrix. -/
theorem exists_bounded_coordinate_change {r m : ℕ} (X : Matrix (Fin r) (Fin m) ℚ)
    (M : ℕ) (hM : 1 ≤ M)
    (hX : ∀ i j, (X i j).num.natAbs ≤ M ∧ (X i j).den ≤ M) :
    ∃ Y : Matrix (Fin m) (Fin m) ℚ, IsUnit Y.det ∧
      rowSpace (X * Y) = firstCoordSubmodule (K := ℚ) (m := m) X.rank X.rank_le_width ∧
      ∀ i j, (Y i j).num.natAbs ≤ m.factorial * (M * M ^ (m*m-1)) ^ m ∧
        (Y i j).den ≤ m.factorial * (M * M ^ (m*m-1)) ^ m := by
  classical
  have hempty : LinearIndepOn ℚ (id : (Fin m → ℚ) → _) (∅ : Set (Fin m → ℚ)) :=
    linearIndepOn_empty _ _
  let hsub : (∅ : Set (Fin m → ℚ)) ⊆ Set.range X.row := Set.empty_subset _
  let t := hempty.extend hsub
  have ht : t ⊆ Set.range X.row := hempty.extend_subset hsub
  have hti : LinearIndepOn ℚ id t := hempty.linearIndepOn_extend hsub
  have hts : Submodule.span ℚ t = rowSpace X :=
    hempty.span_extend_eq_span hsub
  letI : Fintype ↑t := ((Set.finite_range X.row).subset ht).fintype
  have htr : Set.range (fun v : ↑t => (v : Fin m → ℚ)) = t := by
    ext v
    simp
  have hc : Fintype.card ↑t = X.rank := by
    have hc := linearIndependent_iff_card_eq_finrank_span.mp hti
    change Fintype.card ↑t = Module.finrank ℚ
      (Submodule.span ℚ (Set.range (fun v : ↑t => (v : Fin m → ℚ)))) at hc
    rw [htr, hts, ← rank_eq_finrank_rowSpace] at hc
    exact hc
  let e : Fin X.rank ≃ ↑t := (finCongr hc.symm).trans (Fintype.equivFin ↑t).symm
  let R : Matrix (Fin X.rank) (Fin m) ℚ := fun j => (e j).val
  have hli : LinearIndependent ℚ R.row := hti.comp e e.injective
  have hrows : Set.range R.row = t := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact (e i).property
    · intro hx
      exact ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩
  have heq : rowSpace R = rowSpace X := by
    change Submodule.span ℚ (Set.range R.row) = rowSpace X
    rw [hrows, hts]
  have hR : ∀ i j, (R i j).num.natAbs ≤ M ∧ (R i j).den ≤ M := by
    intro i j
    obtain ⟨k, hk⟩ := ht (e i).property
    have hentry : X k j = R i j := congrFun hk j
    rw [← hentry]
    exact hX k j
  obtain ⟨B, hd, hprefix, hb⟩ :=
    exists_ordered_completion X.rank_le_width R hli M hM hR
  exact bounded_change_from_ordered_completion X X.rank_le_width B M hM
    (fun i j => (hb i j).1) (fun i j => (hb i j).2) hd
    (by rw [hprefix, heq])

/-- Scan candidate rows in order, retaining a row exactly when the supplied
rank-increase test accepts it. The second result counts rank queries. -/
def scanCoordinateRows {V : Type*} (increases : List V → V → Bool)
    (kept : List V) : List V → List V × ℕ
  | [] => (kept, 0)
  | v :: vs =>
    let next := if increases kept v then kept ++ [v] else kept
    let result := scanCoordinateRows increases next vs
    (result.1, result.2 + 1)

/-- The row scan calls its test once per candidate, including rejected rows. -/
theorem scanCoordinateRows_queries {V : Type*} (increases : List V → V → Bool)
    (kept candidates : List V) :
    (scanCoordinateRows increases kept candidates).2 = candidates.length := by
  induction candidates generalizing kept with
  | nil => rfl
  | cons v vs ih =>
    rw [scanCoordinateRows, ih, List.length_cons]

/-- Scanning input rows followed by the standard coordinate rows needs
exactly one rank query per input or coordinate row. -/
theorem scanCoordinateRows_two_batches_queries {V : Type*}
    (increases : List V → V → Bool) (input coordinate : List V) :
    (scanCoordinateRows increases [] (input ++ coordinate)).2 =
      input.length + coordinate.length := by
  rw [scanCoordinateRows_queries, List.length_append]

/-- A scan that rejects only rows already in the span preserves the span of
all original and candidate rows. -/
theorem scanCoordinateRows_span {V : Type*} [AddCommGroup V] [Module ℚ V]
    (increases : List V → V → Bool)
    (hskip : ∀ kept v, increases kept v = false →
      v ∈ Submodule.span ℚ {x | x ∈ kept})
    (kept candidates : List V) :
    Submodule.span ℚ {x | x ∈ (scanCoordinateRows increases kept candidates).1} =
      Submodule.span ℚ {x | x ∈ kept ++ candidates} := by
  induction candidates generalizing kept with
  | nil => simp [scanCoordinateRows]
  | cons v vs ih =>
    cases h : increases kept v with
    | true =>
      simpa [scanCoordinateRows, h, List.append_assoc] using ih (kept ++ [v])
    | false =>
      simp only [scanCoordinateRows, h, Bool.false_eq_true, if_false]
      rw [ih]
      apply le_antisymm
      · apply Submodule.span_mono
        intro x hx
        simp only [Set.mem_setOf_eq, List.mem_append, List.mem_cons] at hx ⊢
        tauto
      · apply Submodule.span_le.mpr
        intro x hx
        simp only [Set.mem_setOf_eq, List.mem_append, List.mem_cons] at hx
        rcases hx with hk | rfl | hv
        · exact Submodule.subset_span (List.mem_append_left _ hk)
        · exact Submodule.span_mono
            (fun _ hy => List.mem_append_left vs hy) (hskip kept x h)
        · exact Submodule.subset_span (List.mem_append_right _ hv)

/-- A rational Gram determinant tests independence of the rows of a finite list. -/
def coordinateRowsIndependent {m : ℕ} (rows : List (Fin m → ℚ)) : Bool :=
  let A : Matrix (Fin rows.length) (Fin m) ℚ := fun i => rows.get i
  decide ((A * A.transpose).det ≠ 0)

theorem coordinateRowsIndependent_spec {m : ℕ} (rows : List (Fin m → ℚ)) :
    coordinateRowsIndependent rows = true ↔ LinearIndependent ℚ rows.get := by
  let A : Matrix (Fin rows.length) (Fin m) ℚ := fun i => rows.get i
  let G := A * A.transpose
  have hrow (Z : Matrix (Fin rows.length) (Fin m) ℚ) :
      LinearIndependent ℚ Z.row ↔ Z.rank = rows.length := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank,
      ← Matrix.rank_eq_finrank_span_row, Fintype.card_fin, eq_comm]
  have hgram : LinearIndependent ℚ G.row ↔ G.rank = rows.length := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank,
      ← Matrix.rank_eq_finrank_span_row, Fintype.card_fin, eq_comm]
  change decide (G.det ≠ 0) = true ↔ LinearIndependent ℚ A.row
  rw [decide_eq_true_eq, hrow, ← Matrix.rank_self_mul_transpose A]
  change G.det ≠ 0 ↔ G.rank = rows.length
  rw [← hgram, Matrix.linearIndependent_row_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero]

private theorem range_get_eq_members {V : Type*} (rows : List V) :
    Set.range rows.get = {x | x ∈ rows} := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact List.get_mem _ _
  · intro hx
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hx
    exact ⟨i, hi⟩

/-- On an independent prefix, the Gram test accepts an appended row exactly
when it belongs to a new direction. -/
theorem coordinateRowsIndependent_append_spec {m : ℕ}
    (rows : List (Fin m → ℚ)) (v : Fin m → ℚ)
    (hr : LinearIndependent ℚ rows.get) :
    coordinateRowsIndependent (rows ++ [v]) = true ↔
      v ∉ Submodule.span ℚ {x | x ∈ rows} := by
  rw [coordinateRowsIndependent_spec]
  have hcons : LinearIndependent ℚ (v :: rows).get ↔
      v ∉ Submodule.span ℚ {x | x ∈ rows} := by
    rw [← range_get_eq_members]
    have htail : Fin.tail (v :: rows).get = rows.get := by
      funext j
      rfl
    rw [linearIndependent_fin_succ, htail]
    exact and_iff_right hr
  rw [← hcons]
  rw [linearIndependent_iff_card_eq_finrank_span, linearIndependent_iff_card_eq_finrank_span,
    range_get_eq_members, range_get_eq_members]
  have hset : {x | x ∈ rows ++ [v]} = {x | x ∈ v :: rows} := by
    ext x
    simp [or_comm]
  rw [hset]
  simp

/-- The executable exact rational scan, with an independent initial prefix. -/
def scanRationalCoordinateRows {m : ℕ} (kept candidates : List (Fin m → ℚ)) :
    List (Fin m → ℚ) × ℕ :=
  scanCoordinateRows (fun selected v => coordinateRowsIndependent (selected ++ [v]))
    kept candidates

/-- The concrete Gram oracle preserves independence and the span of all rows. -/
theorem scanRationalCoordinateRows_spec {m : ℕ} (kept candidates : List (Fin m → ℚ))
    (hr : LinearIndependent ℚ kept.get) :
    LinearIndependent ℚ (scanRationalCoordinateRows kept candidates).1.get ∧
      Submodule.span ℚ {x | x ∈ (scanRationalCoordinateRows kept candidates).1} =
        Submodule.span ℚ {x | x ∈ kept ++ candidates} := by
  induction candidates generalizing kept with
  | nil => simpa [scanRationalCoordinateRows, scanCoordinateRows] using hr
  | cons v vs ih =>
    cases h : coordinateRowsIndependent (kept ++ [v]) with
    | true =>
      have hnext := (coordinateRowsIndependent_spec _).mp h
      have step : (scanRationalCoordinateRows kept (v :: vs)).1 =
          (scanRationalCoordinateRows (kept ++ [v]) vs).1 := by
        unfold scanRationalCoordinateRows
        rw [scanCoordinateRows]
        dsimp only
        rw [if_pos h]
      rw [step]
      simpa only [List.append_assoc, List.singleton_append] using ih (kept ++ [v]) hnext
    | false =>
      have hv : v ∈ Submodule.span ℚ {x | x ∈ kept} := by
        by_contra hn
        have := (coordinateRowsIndependent_append_spec kept v hr).mpr hn
        simp [h] at this
      have hspan : Submodule.span ℚ {x | x ∈ kept ++ vs} =
          Submodule.span ℚ {x | x ∈ kept ++ v :: vs} := by
        apply le_antisymm
        · apply Submodule.span_mono
          intro x hx
          simp only [Set.mem_ofPred_eq, List.mem_append, List.mem_cons] at hx ⊢
          tauto
        · apply Submodule.span_le.mpr
          intro x hx
          simp only [Set.mem_ofPred_eq, List.mem_append, List.mem_cons] at hx
          rcases hx with hk | rfl | ht
          · exact Submodule.subset_span (List.mem_append_left _ hk)
          · exact Submodule.span_mono
              (fun _ hy => List.mem_append_left vs hy) hv
          · exact Submodule.subset_span (List.mem_append_right _ ht)
      have step : (scanRationalCoordinateRows kept (v :: vs)).1 =
          (scanRationalCoordinateRows kept vs).1 := by
        unfold scanRationalCoordinateRows
        rw [scanCoordinateRows]
        dsimp only
        rw [if_neg (by simp [h])]
      rw [step]
      exact ⟨(ih kept hr).1, (ih kept hr).2.trans hspan⟩

/-- A scan may append accepted rows but preserves the entire initial prefix. -/
theorem scanCoordinateRows_extends {V : Type*} (increases : List V → V → Bool)
    (kept candidates : List V) :
    ∃ added, (scanCoordinateRows increases kept candidates).1 = kept ++ added := by
  induction candidates generalizing kept with
  | nil => exact ⟨[], by simp [scanCoordinateRows]⟩
  | cons v vs ih =>
    rw [scanCoordinateRows]
    cases h : increases kept v with
    | false => simpa only [h, Bool.false_eq_true, ite_false] using ih kept
    | true =>
      obtain ⟨added, hadded⟩ := ih (kept ++ [v])
      exact ⟨[v] ++ added, by simpa only [h, Bool.true_eq, ite_true, List.append_assoc] using hadded⟩

/-- The first batch chooses an independent basis of the input span. A second
batch extends that basis in the same row order and queries each candidate once. -/
theorem scanRationalCoordinateRows_two_batches {m : ℕ}
    (input extra : List (Fin m → ℚ)) :
    let first := scanRationalCoordinateRows [] input
    let second := scanRationalCoordinateRows first.1 extra
    LinearIndependent ℚ first.1.get ∧
      Submodule.span ℚ {x | x ∈ first.1} = Submodule.span ℚ {x | x ∈ input} ∧
      LinearIndependent ℚ second.1.get ∧
      Submodule.span ℚ {x | x ∈ second.1} = Submodule.span ℚ {x | x ∈ input ++ extra} ∧
      (∃ added, second.1 = first.1 ++ added) ∧
      first.2 + second.2 = input.length + extra.length := by
  dsimp only
  have hnil : LinearIndependent ℚ (List.get ([] : List (Fin m → ℚ))) := by
    change LinearIndependent ℚ (fun i : Fin 0 => ([] : List (Fin m → ℚ)).get i)
    exact linearIndependent_empty_type
  have hfirst := scanRationalCoordinateRows_spec [] input hnil
  have hsecond := scanRationalCoordinateRows_spec
    (scanRationalCoordinateRows [] input).1 extra hfirst.1
  have hspan (a b c : List (Fin m → ℚ))
      (h : Submodule.span ℚ {x | x ∈ a} = Submodule.span ℚ {x | x ∈ b}) :
      Submodule.span ℚ {x | x ∈ a ++ c} = Submodule.span ℚ {x | x ∈ b ++ c} := by
    have hunion (l : List (Fin m → ℚ)) :
        {x | x ∈ l ++ c} = {x | x ∈ l} ∪ {x | x ∈ c} := by
      ext x
      simp
    rw [hunion a, hunion b, Submodule.span_union, Submodule.span_union, h]
  have hf := hfirst.2
  rw [List.nil_append] at hf
  refine ⟨hfirst.1, hf, hsecond.1, hsecond.2.trans (hspan _ _ _ hf), ?_, ?_⟩
  · exact scanCoordinateRows_extends _ _ _
  · unfold scanRationalCoordinateRows
    rw [scanCoordinateRows_queries, scanCoordinateRows_queries]

end Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.IntegerCompletion
