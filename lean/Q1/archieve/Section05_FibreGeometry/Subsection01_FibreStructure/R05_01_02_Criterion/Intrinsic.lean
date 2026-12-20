import Mathlib
import Q1.Section05_FibreGeometry.Subsection01_FibreStructure.R05_01_02_Criterion.FibreInstance

/-!
05.01.02 结论 47（内蕴形式）。

`FibreInstance.matrix_rowFibre_eq_fibre_prod` 把满足 (5a) 的可行纤维
`K(H) ∩ U^q` 写成 `H_A^0 + F_U`，但右端依赖选定的预像 `L₀`（通过基点
`H_A^0 = L₀ (A N)` 与 `F_U` 的基点进入）。本文件证明这一参数化其实是
内蕴的，即判据只依赖 `H` 与可达集 `K(H)`（05.01.01 结论 43）：

* `reachableFibre`：可达集 `K(H) = {H_A | ∃ L, L N = H ∧ L (A N) = H_A}`，
  定义中不出现任何选定的预像；
* `admissibleFibre`：可行纤维 `K(H) ∩ U^q`，`U = span (range H)`；
* `fibreParam`：以 `L₀` 为基点的纤维参数集 `F_U = ∏ᵢ (T ∩ (U - (H_A^0)ᵢ))`，
  其中 `T = rowFibreDirection N A`；
* `mem_admissibleFibre_iff` / `admissibleFibre_eq_image_param`：对任意预像
  `L₀`（`L₀ N = H`），`admissibleFibre = H_A^0 + F_U`；
* `admissibleFibre_eq_image_of_mem`：基点可以取 `K(H)` 中任意一点，
  不必是某个预像 `L₀` 的整行组；
* `fibreParam_translate`：换预像 `L₀ ↦ L₀'` 时参数集只差一个 `T`-平移
  （平移向量就是两个基点之差，而基点之差属于纤维方向 `T`）；
* `admissibleFibre_independent_of_preimage`：可行纤维本身与预像的选取无关；
* `intrinsic_criterion`：结论 45 的谱判据（存在可行纤维中的点使
  `rank (λH - H_A) = d` 对每个 `λ`）等价于参数空间 `F_U` 上的判据；
* `fibre_criterion_independent_of_preimage`：该判据的成立与否不依赖预像的选取，
  这正是结论 47 的 Lean 形式——判据内蕴地只依赖 `H` 与 `K(H)`。

No `sorry`, no axioms beyond Lean's three standard ones.
-/

set_option maxHeartbeats 800000

namespace Q1.Section05_FibreGeometry.Subsection01_FibreStructure.Criterion

open Q1.Section05_FibreGeometry.Subsection01_FibreStructure.FreeRowFibre

variable {K : Type*} [Field K]

/-- 可达集 `K(H)`：固定 `H` 后所有可达的第二坐标 `H_A = L (A N)`（`L N = H`）。
定义中不出现选定的预像 `L₀`；这正是 05.01.01 结论 43 的 `K(H)`。 -/
def reachableFibre {n k q : ℕ} (N : Matrix (Fin n) (Fin k) K)
    (A : Matrix (Fin n) (Fin n) K) (H : Fin q → Fin k → K) :
    Set (Fin q → Fin k → K) :=
  {HA | ∃ L : Fin q → Fin n → K,
    (∀ i, Matrix.vecMul (L i) N = H i) ∧
      ∀ i, Matrix.vecMul (L i) (A * N) = HA i}

/-- 可行纤维 `K(H) ∩ U^q`，其中 `U = span (range H)`（即 `U = row H`）。
这是 (5a) 的全部可行点，定义只依赖 `N`、`A`、`H`。 -/
def admissibleFibre {n k q : ℕ} (N : Matrix (Fin n) (Fin k) K)
    (A : Matrix (Fin n) (Fin n) K) (H : Fin q → Fin k → K) :
    Set (Fin q → Fin k → K) :=
  {HA | HA ∈ reachableFibre N A H ∧
    ∀ i, HA i ∈ Submodule.span K (Set.range H)}

/-- 纤维参数集 `F_U = ∏ᵢ (T ∩ (U - (H_A^0)ᵢ))`，其中 `T = rowFibreDirection N A`、
`U = span (range H)`、`H_A^0 = L₀ (A N)`：
`G ∈ fibreParam L₀` 当且仅当每行 `Gᵢ ∈ T` 且 `Gᵢ + (H_A^0)ᵢ ∈ U`。 -/
def fibreParam {n k q : ℕ} (N : Matrix (Fin n) (Fin k) K)
    (A : Matrix (Fin n) (Fin n) K) (H : Fin q → Fin k → K)
    (L0 : Fin q → Fin n → K) : Set (Fin q → Fin k → K) :=
  {G | ∀ i, G i ∈ fibre (rowFibreDirection N A)
    (Submodule.span K (Set.range H)) (Matrix.vecMul (L0 i) (A * N))}

/-- 基点 `H_A^0 = L₀ (A N)`。 -/
def fibreBase {n k q : ℕ} (N : Matrix (Fin n) (Fin k) K)
    (A : Matrix (Fin n) (Fin n) K) (L0 : Fin q → Fin n → K) :
    Fin q → Fin k → K :=
  fun i => Matrix.vecMul (L0 i) (A * N)

/-- 基点属于可达集：`fibreBase L₀ ∈ K(H)`（当 `L₀ N = H`）。 -/
theorem fibreBase_mem_reachable {n k q : ℕ} (N : Matrix (Fin n) (Fin k) K)
    (A : Matrix (Fin n) (Fin n) K) (H : Fin q → Fin k → K)
    (L0 : Fin q → Fin n → K) (hL0 : ∀ i, Matrix.vecMul (L0 i) N = H i) :
    fibreBase N A L0 ∈ reachableFibre N A H :=
  ⟨L0, hL0, fun _ => rfl⟩

/-- 可行纤维的成员判定：`H_A ∈ K(H) ∩ U^q` 当且仅当它能写成
`H_A = H_A^0 + G`，其中 `G` 属于纤维参数集 `F_U`（05.01.01 结论 44）。 -/
theorem mem_admissibleFibre_iff {n k q : ℕ} (N : Matrix (Fin n) (Fin k) K)
    (A : Matrix (Fin n) (Fin n) K) (H : Fin q → Fin k → K)
    (L0 : Fin q → Fin n → K) (hL0 : ∀ i, Matrix.vecMul (L0 i) N = H i)
    (HA : Fin q → Fin k → K) :
    HA ∈ admissibleFibre N A H ↔
      ∃ G : Fin q → Fin k → K,
        G ∈ fibreParam N A H L0 ∧
          ∀ i, HA i = Matrix.vecMul (L0 i) (A * N) + G i := by
  have h := matrix_rowFibre_eq_fibre_prod N A H L0 hL0
  have hmem : HA ∈ ({HA : Fin q → Fin k → K |
      (∃ L : Fin q → Fin n → K,
        (∀ i, Matrix.vecMul (L i) N = H i) ∧
          ∀ i, Matrix.vecMul (L i) (A * N) = HA i) ∧
      ∀ i, HA i ∈ Submodule.span K (Set.range H)} : Set (Fin q → Fin k → K)) ↔
      HA ∈ {HA : Fin q → Fin k → K |
        ∃ G : Fin q → Fin k → K,
          (∀ i, G i ∈ fibre (rowFibreDirection N A)
            (Submodule.span K (Set.range H)) (Matrix.vecMul (L0 i) (A * N))) ∧
          ∀ i, HA i = Matrix.vecMul (L0 i) (A * N) + G i} := by
    rw [h]
  simpa [admissibleFibre, reachableFibre, fibreParam] using hmem

/-- **结论 45 的图像形式**：可行纤维就是参数集 `F_U` 在平移
`G ↦ H_A^0 + G` 下的像。右端只通过 `T`、`U = span (range H)` 与基点
`H_A^0` 出现，不出现 `L₀` 的各行本身。 -/
theorem admissibleFibre_eq_image_param {n k q : ℕ}
    (N : Matrix (Fin n) (Fin k) K) (A : Matrix (Fin n) (Fin n) K)
    (H : Fin q → Fin k → K) (L0 : Fin q → Fin n → K)
    (hL0 : ∀ i, Matrix.vecMul (L0 i) N = H i) :
    admissibleFibre N A H
      = (fun G : Fin q → Fin k → K =>
          fun i => Matrix.vecMul (L0 i) (A * N) + G i) '' fibreParam N A H L0 := by
  ext HA
  rw [mem_admissibleFibre_iff N A H L0 hL0 HA]
  constructor
  · rintro ⟨G, hG, hHA⟩
    exact ⟨G, hG, (funext hHA).symm⟩
  · rintro ⟨G, hG, hGHA⟩
    exact ⟨G, hG, fun i => (congrFun hGHA i).symm⟩

/-- 基点平移引理：若 `y' - y ∈ T`，则 `x` 属于以 `y'` 为基点的纤维当且仅当
`x + (y' - y)` 属于以 `y` 为基点的纤维。 -/
theorem fibre_translate_mem {E : Type*} [AddCommGroup E] [Module K E]
    (T U : Submodule K E) {y y' : E} (ht : y' - y ∈ T) (x : E) :
    x ∈ fibre T U y' ↔ x + (y' - y) ∈ fibre T U y := by
  constructor
  · rintro ⟨hxT, hxU⟩
    exact ⟨T.add_mem hxT ht, by
      have h : x + (y' - y) + y = x + y' := by abel
      rw [h]
      exact hxU⟩
  · rintro ⟨hxT, hxU⟩
    refine ⟨?_, ?_⟩
    · have hx : x = x + (y' - y) - (y' - y) := by abel
      rw [hx]
      exact T.sub_mem hxT ht
    · have h : x + y' = x + (y' - y) + y := by abel
      rw [h]
      exact hxU

/-- 换预像时两个基点之差落在纤维方向 `T` 中。 -/
theorem fibreBase_sub_mem_direction {n k q : ℕ}
    (N : Matrix (Fin n) (Fin k) K) (A : Matrix (Fin n) (Fin n) K)
    (H : Fin q → Fin k → K) (L0 L0' : Fin q → Fin n → K)
    (hL0 : ∀ i, Matrix.vecMul (L0 i) N = H i)
    (hL0' : ∀ i, Matrix.vecMul (L0' i) N = H i) (i : Fin q) :
    Matrix.vecMul (L0' i) (A * N) - Matrix.vecMul (L0 i) (A * N)
      ∈ rowFibreDirection N A := by
  rw [mem_rowFibreDirection]
  refine ⟨L0' i - L0 i, ?_, ?_⟩
  · have h : Matrix.vecMulLinear N (L0' i - L0 i)
        = Matrix.vecMulLinear N (L0' i) - Matrix.vecMulLinear N (L0 i) :=
      LinearMap.map_sub (Matrix.vecMulLinear N) (L0' i) (L0 i)
    rw [Matrix.vecMulLinear_apply, Matrix.vecMulLinear_apply,
      Matrix.vecMulLinear_apply] at h
    rw [h, hL0 i, hL0' i, sub_self]
  · have h : Matrix.vecMulLinear (A * N) (L0' i - L0 i)
        = Matrix.vecMulLinear (A * N) (L0' i) - Matrix.vecMulLinear (A * N) (L0 i) :=
      LinearMap.map_sub (Matrix.vecMulLinear (A * N)) (L0' i) (L0 i)
    rw [Matrix.vecMulLinear_apply, Matrix.vecMulLinear_apply,
      Matrix.vecMulLinear_apply] at h
    exact h

/-- **换预像下参数集的平移律**：对任意两个预像 `L₀, L₀'`（`L₀ N = L₀' N = H`），
参数集 `F_U(L₀')` 是 `F_U(L₀)` 沿 `T` 平移 `H_A^0(L₀) - H_A^0(L₀')` 的像。 -/
theorem fibreParam_translate {n k q : ℕ} (N : Matrix (Fin n) (Fin k) K)
    (A : Matrix (Fin n) (Fin n) K) (H : Fin q → Fin k → K)
    (L0 L0' : Fin q → Fin n → K)
    (hL0 : ∀ i, Matrix.vecMul (L0 i) N = H i)
    (hL0' : ∀ i, Matrix.vecMul (L0' i) N = H i) :
    fibreParam N A H L0'
      = (fun G : Fin q → Fin k → K =>
          fun i => G i + (Matrix.vecMul (L0 i) (A * N)
            - Matrix.vecMul (L0' i) (A * N))) '' fibreParam N A H L0 := by
  ext G
  simp only [fibreParam, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · intro hG
    refine ⟨fun i => G i + (Matrix.vecMul (L0' i) (A * N)
        - Matrix.vecMul (L0 i) (A * N)), ?_, ?_⟩
    · intro i
      exact (fibre_translate_mem (rowFibreDirection N A)
        (Submodule.span K (Set.range H))
        (fibreBase_sub_mem_direction N A H L0 L0' hL0 hL0' i) (G i)).mp (hG i)
    · funext i
      funext j
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
  · rintro ⟨G0, hG0, rfl⟩
    intro i
    have h : (G0 i + (Matrix.vecMul (L0 i) (A * N)
        - Matrix.vecMul (L0' i) (A * N)))
        + (Matrix.vecMul (L0' i) (A * N) - Matrix.vecMul (L0 i) (A * N)) = G0 i := by
      funext j
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    exact (fibre_translate_mem (rowFibreDirection N A)
      (Submodule.span K (Set.range H))
      (fibreBase_sub_mem_direction N A H L0 L0' hL0 hL0' i)
      (G0 i + (Matrix.vecMul (L0 i) (A * N)
        - Matrix.vecMul (L0' i) (A * N)))).mpr (by
        rw [h]
        exact hG0 i)

/-- **可行纤维与预像无关**：两个不同预像给出的 `H_A^0 + F_U` 是同一个集合。 -/
theorem admissibleFibre_independent_of_preimage {n k q : ℕ}
    (N : Matrix (Fin n) (Fin k) K) (A : Matrix (Fin n) (Fin n) K)
    (H : Fin q → Fin k → K) (L0 L0' : Fin q → Fin n → K)
    (hL0 : ∀ i, Matrix.vecMul (L0 i) N = H i)
    (hL0' : ∀ i, Matrix.vecMul (L0' i) N = H i) :
    (fun G : Fin q → Fin k → K =>
        fun i => Matrix.vecMul (L0 i) (A * N) + G i) '' fibreParam N A H L0
      = (fun G : Fin q → Fin k → K =>
          fun i => Matrix.vecMul (L0' i) (A * N) + G i) '' fibreParam N A H L0' := by
  rw [← admissibleFibre_eq_image_param N A H L0 hL0,
    ← admissibleFibre_eq_image_param N A H L0' hL0']

/-- **基点无关性**：基点不必来自某个预像的整行组，`K(H)` 中任意一点
`y` 都能给出同一个可行纤维：`K(H) ∩ U^q = y + ∏ᵢ (T ∩ (U - yᵢ))`。 -/
theorem admissibleFibre_eq_image_of_mem {n k q : ℕ}
    (N : Matrix (Fin n) (Fin k) K) (A : Matrix (Fin n) (Fin n) K)
    (H : Fin q → Fin k → K) {y : Fin q → Fin k → K}
    (hy : y ∈ reachableFibre N A H) :
    admissibleFibre N A H
      = (fun G : Fin q → Fin k → K => fun i => y i + G i) ''
        {G | ∀ i, G i ∈ fibre (rowFibreDirection N A)
          (Submodule.span K (Set.range H)) (y i)} := by
  rw [reachableFibre, Set.mem_ofPred_eq] at hy
  obtain ⟨L0, hLN, hLA⟩ := hy
  have hy' : y = fun i => Matrix.vecMul (L0 i) (A * N) := funext fun i => (hLA i).symm
  rw [hy']
  exact admissibleFibre_eq_image_param N A H L0 hLN

/-- **结论 47 的判据形式（内蕴陈述）**：存在可行纤维中的点 `H_A ∈ K(H) ∩ U^q`
使 `rank (λH - H_A) = d` 对每个 `λ` 成立，当且仅当存在参数
`G ∈ F_U`，使 `rank (λH - H_A^0 - G) = d` 对每个 `λ` 成立。
左端只提到 `K(H)` 与 `U = span (range H)`，不含任何预像；右端对任意选定的
预像 `L₀` 等价地成立。 -/
theorem intrinsic_criterion {n k q d : ℕ} (N : Matrix (Fin n) (Fin k) K)
    (A : Matrix (Fin n) (Fin n) K) (H : Fin q → Fin k → K)
    (L0 : Fin q → Fin n → K) (hL0 : ∀ i, Matrix.vecMul (L0 i) N = H i) :
    (∃ HA : Fin q → Fin k → K,
        HA ∈ admissibleFibre N A H ∧
          ∀ lam : K, (pencil H HA lam).rank = d)
      ↔ (∃ G : Fin q → Fin k → K,
          G ∈ fibreParam N A H L0 ∧
            ∀ lam : K,
              Matrix.rank (fun i j =>
                pencil H (fun i => Matrix.vecMul (L0 i) (A * N)) lam i j
                  - G i j) = d) := by
  constructor
  · rintro ⟨HA, hHA, hrank⟩
    obtain ⟨G, hG, hHA⟩ := (mem_admissibleFibre_iff N A H L0 hL0 HA).mp hHA
    refine ⟨G, hG, fun lam => ?_⟩
    have hHA' : HA = fun i => Matrix.vecMul (L0 i) (A * N) + G i := funext hHA
    rw [← pencil_add_param, ← hHA']
    exact hrank lam
  · rintro ⟨G, hG, hrank⟩
    refine ⟨fun i => Matrix.vecMul (L0 i) (A * N) + G i, ?_, fun lam => ?_⟩
    · exact (mem_admissibleFibre_iff N A H L0 hL0 _).mpr ⟨G, hG, fun i => rfl⟩
    · rw [pencil_add_param]
      exact hrank lam

/-- **结论 47（内蕴形式）**：结论 45 判据的成立与否与预像 `L₀` 的选取无关。
两个不同预像给出的参数判据等价，因此判据只依赖 `H` 与可达集 `K(H)`。 -/
theorem fibre_criterion_independent_of_preimage {n k q d : ℕ}
    (N : Matrix (Fin n) (Fin k) K) (A : Matrix (Fin n) (Fin n) K)
    (H : Fin q → Fin k → K) (L0 L0' : Fin q → Fin n → K)
    (hL0 : ∀ i, Matrix.vecMul (L0 i) N = H i)
    (hL0' : ∀ i, Matrix.vecMul (L0' i) N = H i) :
    ((∃ G : Fin q → Fin k → K,
        G ∈ fibreParam N A H L0 ∧
          ∀ lam : K,
            Matrix.rank (fun i j =>
              pencil H (fun i => Matrix.vecMul (L0 i) (A * N)) lam i j
                - G i j) = d)
      ↔ (∃ G : Fin q → Fin k → K,
          G ∈ fibreParam N A H L0' ∧
            ∀ lam : K,
              Matrix.rank (fun i j =>
                pencil H (fun i => Matrix.vecMul (L0' i) (A * N)) lam i j
                  - G i j) = d)) := by
  rw [← intrinsic_criterion N A H L0 hL0,
    ← intrinsic_criterion N A H L0' hL0']

end Q1.Section05_FibreGeometry.Subsection01_FibreStructure.Criterion
