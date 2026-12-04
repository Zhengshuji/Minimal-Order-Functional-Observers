import Q1.Section05_FibreGeometry.Subsection03_FixedRows.R05_03_01_FixedRowFibre.FixedRowFibre

/-!
05.03.01 固定行模型：把 `H₀ = L₀N`、`H_{A,0} = L₀AN` 组装成
`W₀ = row [H₀  H_{A,0}]` 的矩阵形式。
-/

namespace Q1.Section05_FibreGeometry.Subsection03_FixedRows.FixedRowFibre

open Matrix

variable {K : Type*} [Field K]

/-- 把两个同型矩阵按列并排成 `k ⊕ k` 列的矩阵。 -/
def pairColumns {m k : Type*} (U V : Matrix m k K) : Matrix m (k ⊕ k) K :=
  fun i => Sum.elim (U i) (V i)

/-- **固定行模型**：`L₀ * [N  AN] = [L₀N  L₀AN]`，即 `W₀ = row [H₀ H_{A,0}]`。 -/
theorem pairColumns_mul {r0 n k : Type*} [Fintype r0] [Fintype n] [Fintype k]
    (L0 : Matrix r0 n K) (N : Matrix n k K) (A : Matrix n n K) :
    L0 * pairColumns N (A * N) = pairColumns (L0 * N) (L0 * (A * N)) := by
  ext i j
  rcases j with j | j <;>
    simp [pairColumns, Matrix.mul_apply]

open Q1.Section05_FibreGeometry.Subsection01_FibreStructure.FreeRowFibre

/-- Realizable second-coordinate rows with the prescribed prefix held fixed.
The offsets can differ from the images of the chosen preimages by any element
of the direction space. -/
theorem fixedRowFibre_iff_realizable {E F : Type*} [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] {r₀ r : ℕ}
    (f g : E →ₗ[K] F) (L₀ : Fin r₀ → E) (Lbase : Fin r → E)
    (U : Submodule K F) (b₀ : Fin r₀ → F) (b : Fin r → F)
    (G : (Fin r₀ → F) × (Fin r → F))
    (hfixed : ∀ i, g (L₀ i) - b₀ i ∈ (LinearMap.ker f).map g)
    (hbase : ∀ i, g (Lbase i) - b i ∈ (LinearMap.ker f).map g) :
    G ∈ fixedRowFibre ((LinearMap.ker f).map g) U b₀ b (fun i => g (L₀ i) - b₀ i) ↔
      (∀ i, b₀ i + G.1 i = g (L₀ i) ∧ g (L₀ i) ∈ U) ∧
      (∀ i, b i + G.2 i ∈ U) ∧
      ∃ R : Fin r → E,
        (∀ i, f (R i) = f (Lbase i)) ∧ (∀ i, g (R i) = b i + G.2 i) := by
  let T := (LinearMap.ker f).map g
  constructor
  · rintro ⟨h₁, h₀, hfree⟩
    have heen (i : Fin r₀) : b₀ i + G.1 i = g (L₀ i) := by
      rw [congrFun h₁ i]
      abel
    have hdir (i : Fin r) : G.2 i - (g (Lbase i) - b i) ∈ T :=
      T.sub_mem (hfree i).1 (hbase i)
    choose Z hZ hg using fun i => Submodule.mem_map.mp (hdir i)
    refine ⟨fun i => ⟨heen i, heen i ▸ (h₀ i).2⟩,
      fun i => by simpa only [add_comm] using (hfree i).2,
      fun i => Lbase i + Z i, ?_, ?_⟩
    · intro i
      rw [map_add, LinearMap.mem_ker.mp (hZ i), add_zero]
    · intro i
      rw [map_add, hg i]
      abel
  · rintro ⟨h₀, hfree, R, hf, hg⟩
    have h₁ : G.1 = fun i => g (L₀ i) - b₀ i := by
      funext i
      rw [← (h₀ i).1]
      abel
    refine ⟨h₁, ?_, ?_⟩
    · intro i
      exact ⟨h₁.symm ▸ hfixed i, (h₀ i).1.symm ▸ (h₀ i).2⟩
    · intro i
      have hz : g (R i - Lbase i) ∈ T :=
        Submodule.mem_map.mpr ⟨R i - Lbase i, by rw [LinearMap.mem_ker, map_sub, hf i, sub_self], rfl⟩
      have hsum := T.add_mem hz (hbase i)
      rw [map_sub, hg i] at hsum
      have he : b i + G.2 i - g (Lbase i) + (g (Lbase i) - b i) = G.2 i := by abel
      rw [he] at hsum
      exact ⟨hsum, by simpa only [add_comm] using hfree i⟩

/-- With the fixed rows already admissible, the span of all compressed rows
satisfies the compatibility condition exactly when the fibre is nonempty. -/
theorem fixedRowFibre_nonempty_iff_compatible {F : Type*} [AddCommGroup F] [Module K F]
    {r₀ r : ℕ} (T : Submodule K F) (Z : F →ₗ[K] F)
    (H₀ : Fin r₀ → F) (H : Fin r → F) (G₀ : Fin r₀ → F)
    (U : Submodule K F) (hU : U = Submodule.span K (Set.range (Sum.elim H₀ H)))
    (hT₀ : ∀ i, G₀ i ∈ T) (hU₀ : ∀ i, Z (H₀ i) + G₀ i ∈ U) :
    (fixedRowFibre T U (fun i => Z (H₀ i)) (fun i => Z (H i)) G₀).Nonempty ↔
      U.map Z ≤ U ⊔ T := by
  rw [fixedRowFibre_nonempty_iff_sup _ _ _ _ _ hT₀ hU₀]
  constructor
  · intro h
    apply Submodule.map_le_iff_le_comap.mpr
    conv_lhs => rw [hU]
    rw [Submodule.span_le]
    rintro x ⟨i, rfl⟩
    rcases i with i | i
    · change Z (H₀ i) ∈ U ⊔ T
      have hcancel : Z (H₀ i) + G₀ i - G₀ i = Z (H₀ i) := by abel
      rw [← hcancel]
      exact (U ⊔ T).sub_mem (Submodule.mem_sup_left (hU₀ i)) (Submodule.mem_sup_right (hT₀ i))
    · exact h i
  · intro h i
    apply h
    apply Submodule.mem_map_of_mem
    rw [hU]
    exact Submodule.subset_span ⟨Sum.inr i, rfl⟩

/-- The fixed-row fibre for the two compressed matrix blocks. The free
first-coordinate rows are specified by the chosen preimage `Lbase`. -/
theorem matrix_fixedRowFibre_iff_realizable {r₀ r n k : ℕ}
    (N : Matrix (Fin n) (Fin k) K) (A : Matrix (Fin n) (Fin n) K)
    (L₀ : Matrix (Fin r₀) (Fin n) K) (Lbase : Matrix (Fin r) (Fin n) K)
    (U : Submodule K (Fin k → K)) (b₀ : Matrix (Fin r₀) (Fin k) K)
    (b : Matrix (Fin r) (Fin k) K)
    (G : Matrix (Fin r₀) (Fin k) K × Matrix (Fin r) (Fin k) K)
    (hfixed : ∀ i, vecMul (L₀ i) (A * N) - b₀ i ∈
      (LinearMap.ker (Matrix.vecMulLinear N)).map (Matrix.vecMulLinear (A * N)))
    (hbase : ∀ i, vecMul (Lbase i) (A * N) - b i ∈
      (LinearMap.ker (Matrix.vecMulLinear N)).map (Matrix.vecMulLinear (A * N))) :
    G ∈ fixedRowFibre
        ((LinearMap.ker (Matrix.vecMulLinear N)).map (Matrix.vecMulLinear (A * N)))
        U b₀ b (fun i => vecMul (L₀ i) (A * N) - b₀ i) ↔
      (∀ i, b₀ i + G.1 i = vecMul (L₀ i) (A * N) ∧ vecMul (L₀ i) (A * N) ∈ U) ∧
      (∀ i, b i + G.2 i ∈ U) ∧
      ∃ R : Matrix (Fin r) (Fin n) K, R * N = Lbase * N ∧ R * (A * N) = b + G.2 := by
  rw [show (∃ R : Matrix (Fin r) (Fin n) K,
      R * N = Lbase * N ∧ R * (A * N) = b + G.2) ↔
      (∃ R : Fin r → Fin n → K, (∀ i, vecMul (R i) N = vecMul (Lbase i) N) ∧
        ∀ i, vecMul (R i) (A * N) = b i + G.2 i) from by
    constructor
    · rintro ⟨R, hN, hA⟩
      exact ⟨R, fun i => congrFun hN i, fun i => congrFun hA i⟩
    · rintro ⟨R, hN, hA⟩
      exact ⟨R, funext hN, funext hA⟩]
  exact fixedRowFibre_iff_realizable (Matrix.vecMulLinear N) (Matrix.vecMulLinear (A * N))
    L₀ Lbase U b₀ b G hfixed hbase

/-- An offset obtained from a section of the first coordinate differs from
each actual second-coordinate row by an element of the fibre direction. -/
theorem sectionOffset_mem_direction {E F : Type*} [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] (f g : E →ₗ[K] F) (σ : F →ₗ[K] E)
    (hσ : ∀ x, f (σ (f x)) = f x) (x : E) :
    g x - (g.comp σ) (f x) ∈ (LinearMap.ker f).map g := by
  refine Submodule.mem_map.mpr ⟨x - σ (f x), ?_, ?_⟩
  · rw [LinearMap.mem_ker, map_sub, hσ, sub_self]
  · rw [map_sub]
    rfl

/-- Complete nonemptiness criterion with offsets selected by a section.
The compatibility test on the span includes both fixed and free rows. -/
theorem fixedRowFibre_section_nonempty_iff {E F : Type*} [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] {r₀ r : ℕ} (f g : E →ₗ[K] F) (σ : F →ₗ[K] E)
    (hσ : ∀ x, f (σ (f x)) = f x) (L₀ : Fin r₀ → E) (Lbase : Fin r → E)
    (U : Submodule K F)
    (hU : U = Submodule.span K (Set.range (Sum.elim (f ∘ L₀) (f ∘ Lbase)))) :
    let T := (LinearMap.ker f).map g
    let Z := g.comp σ
    (fixedRowFibre T U (Z ∘ f ∘ L₀) (Z ∘ f ∘ Lbase)
      (fun i => g (L₀ i) - Z (f (L₀ i)))).Nonempty ↔
      (∀ i, g (L₀ i) ∈ U) ∧ U.map Z ≤ U ⊔ T := by
  let T := (LinearMap.ker f).map g
  let Z := g.comp σ
  let G₀ := fun i => g (L₀ i) - Z (f (L₀ i))
  let fibre₀ := fixedRowFibre T U (Z ∘ f ∘ L₀) (Z ∘ f ∘ Lbase) G₀
  change fibre₀.Nonempty ↔ (∀ i, g (L₀ i) ∈ U) ∧ U.map Z ≤ U ⊔ T
  have hT : ∀ i, G₀ i ∈ T := fun i => sectionOffset_mem_direction f g σ hσ (L₀ i)
  have he (i : Fin r₀) : Z (f (L₀ i)) + G₀ i = g (L₀ i) := by dsimp [G₀]; abel
  have hcompat (h : ∀ i, g (L₀ i) ∈ U) : fibre₀.Nonempty ↔ U.map Z ≤ U ⊔ T :=
    fixedRowFibre_nonempty_iff_compatible T Z (f ∘ L₀) (f ∘ Lbase) G₀ U hU hT
      (fun i => (he i).symm ▸ h i)
  constructor
  · intro hn
    have hfixed : ∀ i, g (L₀ i) ∈ U := by
      have hh := (fixedRowFibre_nonempty_iff T U (Z ∘ f ∘ L₀) (Z ∘ f ∘ Lbase) G₀).mp hn
      intro i
      exact he i ▸ hh.1.2 i
    exact ⟨hfixed, (hcompat hfixed).mp hn⟩
  · rintro ⟨hfixed, h⟩
    exact (hcompat hfixed).mpr h

end Q1.Section05_FibreGeometry.Subsection03_FixedRows.FixedRowFibre
