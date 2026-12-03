import Q1.Tools.Complexification
import Q1.Section00_EquivalentReformulation.Subsection03_Projections.R00_03_01_RowSpaceForm.Auxiliary

/-!
00.03.01 的复化桥接（映射层）：实线性映射 `f` 的复化与子空间复化相容：
`(W.map f)ℂ = (Wℂ).map fℂ`。这是把实投影 `π₁,π₂,π_λ` 搬到复空间的第一步。
-/

namespace Q1.Section00_EquivalentReformulation.Subsection03_Projections.RowSpaceForm

open Module LinearMap
open Q1.Tools

variable {E F : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F]

/-- 实线性映射的复化：`(x + iy) ↦ f x + i f y`。 -/
def complexifyLinear (f : E →ₗ[ℝ] F) : Complexification E →ₗ[ℂ] Complexification F where
  toFun p := (f p.1, f p.2)
  map_add' p q := by ext <;> simp
  map_smul' c p := by
    ext <;> simp [Complexification.smul_fst, Complexification.smul_snd,
      map_sub, map_add, map_smul]

/-- **复化与像交换**：`(W.map f)ℂ = (Wℂ).map fℂ`。 -/
theorem complexifySubmodule_map (W : Submodule ℝ E) (f : E →ₗ[ℝ] F) :
    Complexification.complexifySubmodule (W.map f)
      = (Complexification.complexifySubmodule W).map (complexifyLinear f) := by
  ext p
  constructor
  · rintro ⟨hp1, hp2⟩
    obtain ⟨x, hxW, hx⟩ := Submodule.mem_map.mp hp1
    obtain ⟨y, hyW, hy⟩ := Submodule.mem_map.mp hp2
    refine ⟨(x, y), ⟨hxW, hyW⟩, ?_⟩
    ext <;> simp [complexifyLinear, hx, hy]
  · rintro ⟨q, hq, rfl⟩
    exact ⟨Submodule.mem_map.mpr ⟨q.1, hq.1, rfl⟩,
      Submodule.mem_map.mpr ⟨q.2, hq.2, rfl⟩⟩


/-- 复化保持子空间包含关系。 -/
theorem complexifySubmodule_mono {W V : Submodule ℝ E} (h : W ≤ V) :
    Complexification.complexifySubmodule W ≤ Complexification.complexifySubmodule V := by
  rintro ⟨p1, p2⟩ ⟨hp1, hp2⟩
  exact ⟨h hp1, h hp2⟩


/-- 复化保持 `⊥`。 -/
@[simp] theorem complexifySubmodule_bot :
    Complexification.complexifySubmodule (⊥ : Submodule ℝ E) = ⊥ := by
  ext p
  simp [Complexification.complexifySubmodule, Prod.ext_iff]

/-- 复化保持 `⊤`。 -/
@[simp] theorem complexifySubmodule_top :
    Complexification.complexifySubmodule (⊤ : Submodule ℝ E) = ⊤ := by
  ext p
  simp [Complexification.complexifySubmodule, Prod.ext_iff]


/-- 复化保持交。 -/
theorem complexifySubmodule_inf (W V : Submodule ℝ E) :
    Complexification.complexifySubmodule (W ⊓ V)
      = Complexification.complexifySubmodule W ⊓ Complexification.complexifySubmodule V := by
  ext p
  constructor
  · rintro ⟨hp1, hp2⟩
    exact ⟨⟨hp1.1, hp2.1⟩, ⟨hp1.2, hp2.2⟩⟩
  · rintro ⟨⟨hp1, hp2⟩, ⟨hq1, hq2⟩⟩
    exact ⟨⟨hp1, hq1⟩, ⟨hp2, hq2⟩⟩


/-- 复化子空间为零当且仅当原实子空间为零。 -/
theorem complexifySubmodule_eq_bot_iff {W : Submodule ℝ E} :
    Complexification.complexifySubmodule W = ⊥ ↔ W = ⊥ := by
  constructor
  · intro hbot
    ext x
    constructor
    · intro hx
      have hmem : (x, 0) ∈ Complexification.complexifySubmodule W := ⟨hx, W.zero_mem⟩
      rw [hbot] at hmem
      have hx0 : x = 0 := by
        simpa using congrArg Prod.fst hmem
      simpa [hx0]
    · intro hx
      rw [Submodule.mem_bot] at hx
      simpa [hx]
  · intro hW
    rw [hW]
    exact complexifySubmodule_bot


section ComplexPair

/-- 局部固定外层直积的标准 `Module ℂ` 实例，避免与 `Complexification` 的实例冲突。 -/
local instance complexPairModule :
    Module ℂ (Complexification E × Complexification F) := Prod.instModule

/-- 复化与直积相容：`(E × F)ℂ ≃ Eℂ × Fℂ`，只重排四个实坐标。 -/
def complexifyProdEquiv :
    Complexification (E × F) ≃ₗ[ℂ] (Complexification E × Complexification F) where
  toFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  invFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  left_inv p := rfl
  right_inv p := rfl
  map_add' p q := rfl
  map_smul' c p := by
    ext <;> simp [Complexification.smul_fst, Complexification.smul_snd]


@[simp] theorem complexifyProdEquiv_apply (p : Complexification (E × F)) :
    complexifyProdEquiv (E := E) (F := F) p
      = ((p.1.1, p.2.1), (p.1.2, p.2.2)) := rfl

@[simp] theorem complexifyProdEquiv_symm_apply
    (p : Complexification E × Complexification F) :
    (complexifyProdEquiv (E := E) (F := F)).symm p
      = ((p.1.1, p.2.1), (p.1.2, p.2.2)) := rfl



/-- 显式使用标准直积模结构的重排线性映射。 -/
def complexifyProdLinear : @LinearMap ℂ ℂ _ _ (RingHom.id ℂ)
    (Complexification (E × F)) (Complexification E × Complexification F)
    _ _ (Complexification.instModuleComplexProd) (Prod.instModule) where
  toFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  map_add' p q := rfl
  map_smul' c p := by
    ext <;> simp [Complexification.smul_fst, Complexification.smul_snd]

/-- 实子空间 `W ≤ E×F` 的复化，重排到标准直积模结构 `Eℂ × Fℂ`。 -/
def complexifyPairSubmodule (W : Submodule ℝ (E × F)) :
    @Submodule ℂ (Complexification E × Complexification F) _ _
      Prod.instModule :=
  (Complexification.complexifySubmodule W).map
    (complexifyProdLinear (E := E) (F := F))


@[simp] theorem complexifyProdLinear_apply (p : Complexification (E × F)) :
    complexifyProdLinear (E := E) (F := F) p
      = ((p.1.1, p.2.1), (p.1.2, p.2.2)) := rfl


/-- 复化 `E × E` 到标准复向量空间 `ι → ℂ` 的线性等价：
`(x, y) ↦ x + i y`。这是把实行对搬到复谱投影的坐标桥。 -/
noncomputable def complexifyPi {ι : Type*} :
    Complexification (ι → ℝ) ≃ₗ[ℂ] (ι → ℂ) where
  toFun p i := (p.1 i : ℂ) + Complex.I * (p.2 i : ℂ)
  invFun z := (fun i => (z i).re, fun i => (z i).im)
  left_inv p := by
    ext i <;> simp
  right_inv z := by
    ext i
    apply Complex.ext <;> simp
  map_add' p q := by
    ext i
    simp
    ring
  map_smul' c p := by
    ext i
    apply Complex.ext <;>
      simp [Complexification.smul_fst, Complexification.smul_snd,
        Complex.mul_re, Complex.mul_im] <;> ring

@[simp] theorem complexifyPi_apply {ι : Type*} (p : Complexification (ι → ℝ)) (i : ι) :
    complexifyPi p i = (p.1 i : ℂ) + Complex.I * (p.2 i : ℂ) := rfl

@[simp] theorem complexifyPi_symm_apply {ι : Type*} (z : ι → ℂ) :
    (complexifyPi (ι := ι)).symm z = (fun i => (z i).re, fun i => (z i).im) := rfl

end ComplexPair


/-- 复化子空间是 `(x, 0)`（`x ∈ W`）在 `ℂ` 上的张成。 -/
theorem complexifySubmodule_eq_span {E : Type*} [AddCommGroup E] [Module ℝ E]
    (W : Submodule ℝ E) :
    Complexification.complexifySubmodule W =
      Submodule.span ℂ (Set.range (fun x : W => ((x : E), (0 : E)))) := by
  apply le_antisymm
  · intro p hp
    have h1 : ((p.1, 0) : E × E) ∈
        Submodule.span ℂ (Set.range (fun x : W => ((x : E), (0 : E)))) :=
      Submodule.subset_span ⟨⟨p.1, hp.1⟩, rfl⟩
    have h2 : ((p.2, 0) : E × E) ∈
        Submodule.span ℂ (Set.range (fun x : W => ((x : E), (0 : E)))) :=
      Submodule.subset_span ⟨⟨p.2, hp.2⟩, rfl⟩
    have hi : (Complex.I • ((p.2, 0) : E × E)) ∈
        Submodule.span ℂ (Set.range (fun x : W => ((x : E), (0 : E)))) :=
      Submodule.smul_mem _ _ h2
    have hsum := Submodule.add_mem _ h1 hi
    convert hsum using 1
    ext <;> simp [Complexification.smul_fst, Complexification.smul_snd]
  · rw [Submodule.span_le]
    rintro q ⟨⟨x, hx⟩, rfl⟩
    exact ⟨hx, W.zero_mem⟩


@[simp] theorem complexifyPi_apply_re {ι : Type*} (p : Complexification (ι → ℝ)) (i : ι) :
    (complexifyPi p i).re = p.1 i := by simp

@[simp] theorem complexifyPi_apply_im {ι : Type*} (p : Complexification (ι → ℝ)) (i : ι) :
    (complexifyPi p i).im = p.2 i := by simp


@[simp] theorem complexifyPi_fst {ι : Type*} (x : ι → ℝ) :
    complexifyPi (x, 0) = fun i => (x i : ℂ) := by
  ext i <;> simp

@[simp] theorem complexifyPi_snd {ι : Type*} (y : ι → ℝ) :
    complexifyPi (0, y) = fun i => Complex.I * (y i : ℂ) := by
  ext i <;> simp



/-- 复行对空间的类型别名；用高优先级 `Prod.instModule` 固定直积模结构。 -/
abbrev ComplexRowPair (ι : Type*) := (ι → ℂ) × (ι → ℂ)

instance (priority := 10000) {ι : Type*} : Module ℂ (ComplexRowPair ι) :=
  Prod.instModule

/-- 复化行对到复行对的显式线性映射。 -/
noncomputable def rowPairLinear {ι : Type*} :
    Complexification ((ι → ℝ) × (ι → ℝ)) →ₗ[ℂ] ComplexRowPair ι where
  toFun p := (complexifyPi (p.1.1, p.2.1), complexifyPi (p.1.2, p.2.2))
  map_add' p q := by
    apply Prod.ext <;> ext i <;> simp <;> ring
  map_smul' c p := by
    apply Prod.ext <;> ext i <;> apply Complex.ext <;>
      simp [Complexification.smul_fst, Complexification.smul_snd,
        Complex.mul_re, Complex.mul_im] <;> ring

@[simp] theorem rowPairLinear_apply {ι : Type*}
    (p : Complexification ((ι → ℝ) × (ι → ℝ))) :
    rowPairLinear p
      = (complexifyPi (p.1.1, p.2.1), complexifyPi (p.1.2, p.2.2)) := rfl


/-- 复化行对子空间在 `rowPairLinear` 下的像，恰是复矩阵的行对子空间。 -/
theorem map_complexifySubmodule_pairRowSpace' {q k : Type*} [Fintype q] [Fintype k]
    (H HA : Matrix q k ℝ) :
    (Complexification.complexifySubmodule (pairRowSpace H HA)).map
        (rowPairLinear (ι := k))
      = pairRowSpace (H.map (algebraMap ℝ ℂ)) (HA.map (algebraMap ℝ ℂ)) := by
  rw [complexifySubmodule_eq_span, Submodule.map_span]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro z ⟨x, hx, rfl⟩
    obtain ⟨w, rfl⟩ := hx
    exact Submodule.span_induction
      (s := Set.range (fun i : q => (H i, HA i)))
      (p := fun y _ => rowPairLinear (ι := k) ((y, 0)) ∈
        pairRowSpace (H.map (algebraMap ℝ ℂ)) (HA.map (algebraMap ℝ ℂ)))
      (fun y hy => by
        obtain ⟨i, rfl⟩ := hy
        exact Submodule.subset_span ⟨i, by
          apply Prod.ext <;> ext j <;> simp [rowPairLinear, complexifyPi]⟩)
      (by
        convert Submodule.zero_mem
          (pairRowSpace (H.map (algebraMap ℝ ℂ)) (HA.map (algebraMap ℝ ℂ))) using 1 <;>
          ext i <;> simp [rowPairLinear])
      (by
        intro y z hy hz ihy ihz
        convert Submodule.add_mem _ ihy ihz using 1 <;>
          ext i <;> simp [rowPairLinear])
      (by
        intro a y hy ihy
        convert Submodule.smul_mem _ (a : ℂ) ihy using 1 <;>
          ext i <;> simp [rowPairLinear, complexifyPi, Pi.smul_apply, smul_eq_mul])
      w.property
  · rw [pairRowSpace, Submodule.span_le]
    rintro z ⟨i, rfl⟩
    exact Submodule.subset_span ⟨((H i, HA i), 0),
      ⟨⟨(H i, HA i), Submodule.subset_span ⟨i, rfl⟩⟩, rfl⟩, by
        apply Prod.ext <;> ext j <;> simp [rowPairLinear, complexifyPi]⟩

section ComplexRowPair

/-- 行对空间的标准复直积结构（避免与 `Complexification` 的外层实例冲突）。 -/
local instance complexRowPairModule {ι : Type*} : Module ℂ ((ι → ℂ) × (ι → ℂ)) :=
  Prod.instModule

/-- 复化行对空间到复行对空间的线性等价：
`((h₁,h₂),(g₁,g₂)) ↦ (h₁ + i g₁, h₂ + i g₂)`。 -/
noncomputable def rowPairComplexEquiv {ι : Type*} :
    Complexification ((ι → ℝ) × (ι → ℝ)) ≃ₗ[ℂ] ((ι → ℂ) × (ι → ℂ)) where
  toFun p := (complexifyPi (p.1.1, p.2.1), complexifyPi (p.1.2, p.2.2))
  invFun z :=
    ((fun i => (z.1 i).re, fun i => (z.2 i).re),
     (fun i => (z.1 i).im, fun i => (z.2 i).im))
  left_inv p := by
    apply Prod.ext <;> ext i <;> simp
  right_inv z := by
    apply Prod.ext <;> ext i <;> apply Complex.ext <;> simp
  map_add' p q := by
    apply Prod.ext <;> ext i <;> simp <;> ring
  map_smul' c p := by
    apply Prod.ext <;> ext i <;> apply Complex.ext <;>
      simp [Complexification.smul_fst, Complexification.smul_snd,
        Complex.mul_re, Complex.mul_im] <;> ring

@[simp] theorem rowPairComplexEquiv_apply {ι : Type*}
    (p : Complexification ((ι → ℝ) × (ι → ℝ))) :
    rowPairComplexEquiv p
      = (complexifyPi (p.1.1, p.2.1), complexifyPi (p.1.2, p.2.2)) := rfl


/-- 复化行对子空间在 `rowPairComplexEquiv` 下的像，恰是复矩阵的行对子空间。 -/
theorem map_complexifySubmodule_pairRowSpace {q k : Type*} [Fintype q] [Fintype k]
    (H HA : Matrix q k ℝ) :
    (Complexification.complexifySubmodule (pairRowSpace H HA)).map
        (rowPairComplexEquiv (ι := k)).toLinearMap
      = pairRowSpace (H.map (algebraMap ℝ ℂ)) (HA.map (algebraMap ℝ ℂ)) := by
  rw [complexifySubmodule_eq_span, Submodule.map_span]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro z ⟨x, hx, rfl⟩
    obtain ⟨w, rfl⟩ := hx
    exact Submodule.span_induction
      (s := Set.range (fun i : q => (H i, HA i)))
      (p := fun y _ => rowPairComplexEquiv (ι := k) ((y, 0)) ∈
        pairRowSpace (H.map (algebraMap ℝ ℂ)) (HA.map (algebraMap ℝ ℂ)))
      (fun y hy => by
        obtain ⟨i, rfl⟩ := hy
        exact Submodule.subset_span ⟨i, by
          apply Prod.ext <;> ext j <;> simp [rowPairComplexEquiv, complexifyPi]⟩)
      (by
        convert Submodule.zero_mem
          (pairRowSpace (H.map (algebraMap ℝ ℂ)) (HA.map (algebraMap ℝ ℂ))) using 1 <;>
          ext i <;> simp [rowPairComplexEquiv])
      (by
        intro y z hy hz ihy ihz
        convert Submodule.add_mem _ ihy ihz using 1 <;>
          ext i <;> simp [rowPairComplexEquiv])
      (by
        intro a y hy ihy
        convert Submodule.smul_mem _ (a : ℂ) ihy using 1 <;>
          ext i <;> simp [rowPairComplexEquiv, complexifyPi, Pi.smul_apply, smul_eq_mul])
      w.property
  · rw [pairRowSpace, Submodule.span_le]
    rintro z ⟨i, rfl⟩
    exact Submodule.subset_span ⟨((H i, HA i), 0),
      ⟨⟨(H i, HA i), Submodule.subset_span ⟨i, rfl⟩⟩, rfl⟩, by
        apply Prod.ext <;> ext j <;> simp [rowPairComplexEquiv, complexifyPi]⟩

end ComplexRowPair

end Q1.Section00_EquivalentReformulation.Subsection03_Projections.RowSpaceForm
