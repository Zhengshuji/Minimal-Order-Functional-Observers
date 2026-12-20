import Mathlib
import Q1.Section04_KroneckerDynamicProgramming.Subsection01_KroneckerDecomposition.R04_01_01_KroneckerDecomposition.Reachable
import Q1.Section04_KroneckerDynamicProgramming.Subsection01_KroneckerDecomposition.R04_01_01_KroneckerDecomposition.RightBlockChain

namespace Q1.Section04_KroneckerDynamicProgramming.Subsection01_KroneckerDecomposition.KroneckerDecomposition.SectionBridge

open Q1.Section04_KroneckerDynamicProgramming.Subsection01_KroneckerDecomposition.KroneckerDecomposition.RightBlockChain

variable {K : Type*} [Field K]
variable {W U : Type*} [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U]

/-- `A` 看作到其值域的满射。 -/
def codA (A : W →ₗ[K] U) : W →ₗ[K] (LinearMap.range A) :=
  A.codRestrict (LinearMap.range A) (fun x => ⟨x, rfl⟩)

lemma codA_surjective (A : W →ₗ[K] U) : Function.Surjective (codA A) := by
  intro y
  obtain ⟨x, hx⟩ := y.2
  refine ⟨x, ?_⟩
  ext
  exact hx

/-- `A` 的线性截面 `S`：`A ∘ S = id`（在值域上）。 -/
noncomputable def secA (A : W →ₗ[K] U) : LinearMap.range A →ₗ[K] W :=
  Classical.choose (LinearMap.exists_rightInverse_of_surjective (codA A)
    (LinearMap.range_eq_top.mpr (codA_surjective A)))

lemma secA_spec (A : W →ₗ[K] U) : (codA A).comp (secA A) = LinearMap.id :=
  Classical.choose_spec (LinearMap.exists_rightInverse_of_surjective (codA A)
    (LinearMap.range_eq_top.mpr (codA_surjective A)))

lemma A_secA (A : W →ₗ[K] U) (v : LinearMap.range A) : A (secA A v) = v.val := by
  have h := LinearMap.congr_fun (secA_spec A) v
  exact congrArg Subtype.val h

/-- 分解用的核分量 `w - S(A w)`。 -/
noncomputable def kernelPart (A : W →ₗ[K] U) (w : W) : W := w - secA A (codA A w)

lemma kernelPart_mem (A : W →ₗ[K] U) (w : W) : kernelPart A w ∈ LinearMap.ker A := by
  rw [LinearMap.mem_ker]
  have h : A (secA A (codA A w)) = (codA A w).val := A_secA A (codA A w)
  have hw : (codA A w).val = A w := rfl
  show A (w - secA A (codA A w)) = 0
  rw [map_sub, h, hw, sub_self]

noncomputable def C (A B : W →ₗ[K] U) (hB : LinearMap.range B ≤ LinearMap.range A) :
    LinearMap.range A →ₗ[K] LinearMap.range A :=
  (B.comp (secA A)).codRestrict (LinearMap.range A) (fun v => hB ⟨secA A v, rfl⟩)

/-- `D = B|_ker A : ker A → range A`。 -/
noncomputable def D (A B : W →ₗ[K] U) (hB : LinearMap.range B ≤ LinearMap.range A) :
    LinearMap.ker A →ₗ[K] LinearMap.range A :=
  (B.comp (LinearMap.ker A).subtype).codRestrict (LinearMap.range A)
    (fun k => hB ⟨k.val, rfl⟩)

/-- 分解恒等式：`B w = D(w − S(A w)) + C(A w)`。 -/
theorem B_eq_D_add_C (A B : W →ₗ[K] U) (hB : LinearMap.range B ≤ LinearMap.range A) (w : W) :
    B w = (D A B hB ⟨kernelPart A w, kernelPart_mem A w⟩).val
      + (C A B hB (codA A w)).val := by
  have hw : w = kernelPart A w + secA A (codA A w) := by
    simp [kernelPart]
  conv_lhs => rw [hw]
  rw [map_add]
  simp [D, C]

/-- `A K_{n+1} = B K_n`（作为 `U` 的子空间）。 -/
theorem map_A_chain_succ (A B : W →ₗ[K] U) (hB : LinearMap.range B ≤ LinearMap.range A) (n : ℕ) :
    Submodule.map A (rightKernelChain A B (n + 1))
      = Submodule.map B (rightKernelChain A B n) := by
  rw [rightKernelChain, Submodule.map_comap_eq]
  exact inf_eq_right.mpr (le_trans (LinearMap.map_le_range) hB)

lemma rightKernelChain_one (A B : W →ₗ[K] U) :
    rightKernelChain A B 1 = LinearMap.ker A := by
  change Submodule.comap A (Submodule.map B (⊥ : Submodule K W)) = LinearMap.ker A
  rw [Submodule.map_bot, Submodule.comap_bot]

lemma ker_le_rightKernelChain (A B : W →ₗ[K] U) {n : ℕ} (hn : 1 ≤ n) :
    LinearMap.ker A ≤ rightKernelChain A B n := by
  rw [← rightKernelChain_one A B]
  exact rightKernelChain_mono A B hn

noncomputable def imD (A B : W →ₗ[K] U) (hB : LinearMap.range B ≤ LinearMap.range A) :
    Submodule K U :=
  (LinearMap.range (D A B hB)).map (LinearMap.range A).subtype

noncomputable def CU (A B : W →ₗ[K] U) (hB : LinearMap.range B ≤ LinearMap.range A)
    (R : Submodule K (LinearMap.range A)) : Submodule K U :=
  (Submodule.map (C A B hB) R).map (LinearMap.range A).subtype

theorem map_B_chain_eq (A B : W →ₗ[K] U) (hB : LinearMap.range B ≤ LinearMap.range A)
    {n : ℕ} (hn : 1 ≤ n) :
    Submodule.map B (rightKernelChain A B n)
      = imD A B hB ⊔ CU A B hB (Submodule.map (codA A) (rightKernelChain A B n)) := by
  ext y
  constructor
  · intro hy
    rw [Submodule.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [Submodule.mem_sup]
    refine ⟨(D A B hB ⟨kernelPart A x, kernelPart_mem A x⟩).val, ?_,
      (C A B hB (codA A x)).val, ?_, ?_⟩
    · exact Submodule.mem_map.mpr ⟨D A B hB ⟨kernelPart A x, kernelPart_mem A x⟩,
        LinearMap.mem_range.mpr ⟨⟨kernelPart A x, kernelPart_mem A x⟩, rfl⟩, rfl⟩
    · exact Submodule.mem_map.mpr ⟨C A B hB (codA A x),
        Submodule.mem_map.mpr ⟨codA A x, Submodule.mem_map.mpr ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    · exact (B_eq_D_add_C A B hB x).symm
  · intro hy
    rw [Submodule.mem_sup] at hy
    obtain ⟨y1, hy1, y2, hy2, hyz⟩ := hy
    rw [imD, Submodule.mem_map] at hy1
    obtain ⟨u, hu, rfl⟩ := hy1
    rw [LinearMap.mem_range] at hu
    obtain ⟨k, rfl⟩ := hu
    rw [CU, Submodule.mem_map] at hy2
    obtain ⟨v, hv, rfl⟩ := hy2
    rw [Submodule.mem_map] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    rw [Submodule.mem_map] at hw
    obtain ⟨x, hx, rfl⟩ := hw
    have hker : LinearMap.ker A ≤ rightKernelChain A B n := ker_le_rightKernelChain A B hn
    have hk : k.val ∈ rightKernelChain A B n := hker k.2
    have hS : secA A (codA A x) ∈ rightKernelChain A B n := by
      have hkp : kernelPart A x ∈ rightKernelChain A B n := hker (kernelPart_mem A x)
      have hseq : secA A (codA A x) = x - kernelPart A x := by
        simp [kernelPart]
      rw [hseq]
      exact Submodule.sub_mem _ hx hkp
    rw [← hyz]
    refine Submodule.mem_map.mpr ⟨k.val + secA A (codA A x), Submodule.add_mem _ hk hS, ?_⟩
    rw [map_add]
    rfl

/-- `range(μA−B)` 落在 `range(μI−C) ⊔ range D` 的提升中。 -/
theorem range_smul_sub_le (A B : W →ₗ[K] U) (hB : LinearMap.range B ≤ LinearMap.range A)
    (μ : K) :
    LinearMap.range (μ • A - B)
      ≤ (LinearMap.range (μ • (1 : LinearMap.range A →ₗ[K] LinearMap.range A) - C A B hB)
          ⊔ LinearMap.range (D A B hB)).map (LinearMap.range A).subtype := by
  rintro y ⟨w, rfl⟩
  set k : LinearMap.ker A := ⟨kernelPart A w, kernelPart_mem A w⟩ with hk
  set x : LinearMap.range A :=
    (μ • (1 : LinearMap.range A →ₗ[K] LinearMap.range A) - C A B hB) (codA A w) - D A B hB k
  have h1 : (μ • (1 : LinearMap.range A →ₗ[K] LinearMap.range A) - C A B hB) (codA A w)
      ∈ LinearMap.range (μ • (1 : LinearMap.range A →ₗ[K] LinearMap.range A) - C A B hB) :=
    LinearMap.mem_range.mpr ⟨codA A w, rfl⟩
  have h2 : D A B hB k ∈ LinearMap.range (D A B hB) :=
    LinearMap.mem_range.mpr ⟨k, rfl⟩
  have hxmem : x ∈ LinearMap.range (μ • (1 : LinearMap.range A →ₗ[K] LinearMap.range A) - C A B hB)
      ⊔ LinearMap.range (D A B hB) := by
    have h := Submodule.add_mem_sup h1 (Submodule.neg_mem _ h2)
    have hxeq : x = (μ • (1 : LinearMap.range A →ₗ[K] LinearMap.range A) - C A B hB) (codA A w)
        + (-(D A B hB k)) := by
      simp [x, sub_eq_add_neg]
    rw [hxeq]
    simpa using h
  have hxval : ((LinearMap.range A).subtype) x = (μ • A - B) w := by
    have hdec := B_eq_D_add_C A B hB w
    simp only [x, k, LinearMap.sub_apply, LinearMap.smul_apply, map_sub]
    rw [hdec]
    simp [C, D, map_add]
    rw [show ((codA A w : LinearMap.range A) : U) = A w from rfl]
    abel
  rw [← hxval]
  exact Submodule.mem_map_of_mem hxmem

open Q1.Section04_KroneckerDynamicProgramming.Subsection01_KroneckerDecomposition.KroneckerDecomposition.Reachable

variable [IsAlgClosed K] [FiniteDimensional K W]

lemma map_subtype_injective {A : W →ₗ[K] U} {S T : Submodule K (LinearMap.range A)}
    (hST : S.map (LinearMap.range A).subtype = T.map (LinearMap.range A).subtype) : S = T := by
  apply le_antisymm
  · intro x hx
    have hmem : (LinearMap.range A).subtype x ∈ T.map (LinearMap.range A).subtype := by
      rw [← hST]
      exact Submodule.mem_map_of_mem hx
    obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hmem
    have hyx' : y = x := Subtype.ext hyx
    rwa [hyx'] at hy
  · intro x hx
    have hmem : (LinearMap.range A).subtype x ∈ S.map (LinearMap.range A).subtype := by
      rw [hST]
      exact Submodule.mem_map_of_mem hx
    obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hmem
    have hyx' : y = x := Subtype.ext hyx
    rwa [hyx'] at hy

/-- 常秩条件 ⇒ 可达子空间为全空间。 -/
theorem reachable_eq_top_of_forall_range (A B : W →ₗ[K] U)
    (hB : LinearMap.range B ≤ LinearMap.range A)
    (h : ∀ μ : K, LinearMap.range (μ • A - B) = LinearMap.range A) :
    reachable (C A B hB) (D A B hB) = ⊤ := by
  by_contra hR
  obtain ⟨μ, hμ⟩ := exists_range_ne_top_of_reachable_ne_top (C A B hB) (D A B hB) hR
  set S : Submodule K (LinearMap.range A) :=
    LinearMap.range (μ • (1 : LinearMap.range A →ₗ[K] LinearMap.range A) - C A B hB)
      ⊔ LinearMap.range (D A B hB) with hS
  have htop : (⊤ : Submodule K (LinearMap.range A)).map (LinearMap.range A).subtype
      = LinearMap.range A := by
    rw [Submodule.map_top]
    exact Submodule.range_subtype _
  have hmapne : S.map (LinearMap.range A).subtype ≠ LinearMap.range A := by
    intro heq
    apply hμ
    apply map_subtype_injective
    rw [heq, htop]
  have hle : LinearMap.range (μ • A - B) ≤ S.map (LinearMap.range A).subtype :=
    range_smul_sub_le A B hB μ
  have hEq : LinearMap.range (μ • A - B) = LinearMap.range A := h μ
  have hle' : LinearMap.range A ≤ S.map (LinearMap.range A).subtype := by
    calc LinearMap.range A = LinearMap.range (μ • A - B) := hEq.symm
      _ ≤ S.map (LinearMap.range A).subtype := hle
  have hmaple : S.map (LinearMap.range A).subtype ≤ LinearMap.range A := by
    simpa [Submodule.range_subtype] using LinearMap.map_le_range (f := (LinearMap.range A).subtype) (p := S)
  exact hmapne (le_antisymm hmaple hle')

lemma map_ker_eq_bot (A : W →ₗ[K] U) : Submodule.map A (LinearMap.ker A) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro y ⟨x, hx, rfl⟩
  exact LinearMap.mem_ker.mp hx

lemma map_subtype_map_codA (A : W →ₗ[K] U) (K : Submodule K W) :
    (Submodule.map (codA A) K).map (LinearMap.range A).subtype = Submodule.map A K := by
  rw [← Submodule.map_comp]
  rfl

/-- **桥接归纳**：`A K_{n+1} = R_n` 的提升。 -/
theorem map_A_chain_eq_iter (A B : W →ₗ[K] U) (hB : LinearMap.range B ≤ LinearMap.range A) (n : ℕ) :
    Submodule.map A (rightKernelChain A B (n + 1))
      = (reachableIter (C A B hB) (D A B hB) n).map (LinearMap.range A).subtype := by
  induction n with
  | zero =>
      rw [rightKernelChain_one, map_ker_eq_bot]
      rw [reachableIter]
      rw [Submodule.map_bot]
  | succ n ih =>
      rw [map_A_chain_succ A B hB (n + 1)]
      rw [map_B_chain_eq A B hB (Nat.succ_le_succ (Nat.zero_le n))]
      have h1 : (Submodule.map (codA A) (rightKernelChain A B (n + 1))).map
            (LinearMap.range A).subtype
          = (reachableIter (C A B hB) (D A B hB) n).map (LinearMap.range A).subtype := by
        rw [map_subtype_map_codA]
        exact ih
      have hcod : Submodule.map (codA A) (rightKernelChain A B (n + 1))
          = reachableIter (C A B hB) (D A B hB) n :=
        map_subtype_injective h1
      rw [hcod]
      rw [reachableIter_succ, Submodule.map_sup, imD, CU]

/-- `A K_R` 等于 `reachable` 的提升。 -/
theorem map_A_rightKernelLimit (A B : W →ₗ[K] U) (hB : LinearMap.range B ≤ LinearMap.range A) :
    Submodule.map A (rightKernelLimit A B)
      = (reachable (C A B hB) (D A B hB)).map (LinearMap.range A).subtype := by
  rw [rightKernelLimit, Submodule.map_iSup, reachable_eq_iSup_iter, Submodule.map_iSup]
  apply le_antisymm
  · refine iSup_le ?_
    intro n
    cases n with
    | zero =>
        rw [rightKernelChain, Submodule.map_bot]
        exact bot_le
    | succ n =>
        rw [map_A_chain_eq_iter A B hB n]
        exact le_iSup (fun n => (reachableIter (C A B hB) (D A B hB) n).map
          (LinearMap.range A).subtype) n
  · refine iSup_le ?_
    intro n
    rw [← map_A_chain_eq_iter A B hB n]
    exact le_iSup (fun n => Submodule.map A (rightKernelChain A B n)) (n + 1)

/-- **主定理**：常秩条件 ⇒ `rightKernelLimit = ⊤`。 -/
theorem rightKernelLimit_eq_top_of_forall_range (A B : W →ₗ[K] U)
    (hB : LinearMap.range B ≤ LinearMap.range A)
    (h : ∀ μ : K, LinearMap.range (μ • A - B) = LinearMap.range A) :
    rightKernelLimit A B = ⊤ := by
  have hR : reachable (C A B hB) (D A B hB) = ⊤ :=
    reachable_eq_top_of_forall_range A B hB h
  have hmap : Submodule.map A (rightKernelLimit A B) = LinearMap.range A := by
    rw [map_A_rightKernelLimit A B hB, hR, Submodule.map_top]
    exact Submodule.range_subtype _
  have hker : LinearMap.ker A ≤ rightKernelLimit A B := by
    rw [← rightKernelChain_one A B]
    exact rightKernelChain_le_limit A B 1
  rw [Submodule.eq_top_iff']
  intro w
  have haw : A w ∈ Submodule.map A (rightKernelLimit A B) := by
    rw [hmap]
    exact ⟨w, rfl⟩
  rw [Submodule.mem_map] at haw
  obtain ⟨x, hx, hxw⟩ := haw
  have hwx : w - x ∈ rightKernelLimit A B := by
    apply hker
    rw [LinearMap.mem_ker, map_sub, hxw, sub_self]
  have hw : w = x + (w - x) := by abel
  rw [hw]
  exact Submodule.add_mem _ hx hwx

end Q1.Section04_KroneckerDynamicProgramming.Subsection01_KroneckerDecomposition.KroneckerDecomposition.SectionBridge
