# TODO_LEAN 00.02.01 可达行对与坐标计数

## Lean 实施框架

现有入口为 `Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.R00_02_01_AttainablePairs.Main`。 可用声明包括 `freePairSpace`、`kappaObs`、`attainable_pairs`、`rowPairMatrix_basis_change`。 待证目标见[数学陈述与证明](<../../../../../docs/成果/00_原始问题的等价变形/00.02_子空间与可实现性/00.02.01_可达行对与坐标计数.md>)的 §2.4 和 §3.1。

### 接口与表示

在 `Main.lean` 暴露 `pairCoordinates : freePairSpace f g ≃ₗ[K] (Fin d₀ → K)` 和唯一坐标引理。矩阵版本使用 `rowPairMatrix N A`，列满秩假设可先写成 `Function.Surjective (rowMul N)`。

### 声明草图

下列是目标类型的草图。大写辅助谓词、数据类型和未绑定记号按上面的表示补齐，已有声明沿用现有签名。

```text
pairCoordinates (f g : E →ₗ[K] F) :
  freePairSpace f g ≃ₗ[K] (Fin (Module.finrank K (freePairSpace f g)) → K)
unique_pair_coordinates (z : freePairSpace f g) :
  ∃! c, (pairCoordinates f g).symm c = z
```

### 证明顺序

用 `Module.finBasis` 的 `equivFun`，从线性等价的逆映射得到存在唯一。通过 `freePairSpace_eq_map_rowPairSpace` 和 `LinearEquiv.finrank_map_eq` 转移维数，再将 `mem_freePairSpace_iff` 转译为实际矩阵行对。换基复用 `rowPairMatrix_basis_change`。已有声明时复用并核对所需量词。

### 验收

最终接口覆盖坐标唯一性、每行可达性的双向陈述和维数范围。在 `r=0` 检查坐标总数为零。

## 分步实现与验证

1. **先拆出可独立验证的引理**

   在 `Main.lean` 的原 namespace 写坐标定义。先 `#check Module.finBasis` 和 `#check Module.Basis.equivFun`，取 `let b := Module.finBasis K (freePairSpace f g)`，返回 `b.equivFun`。唯一性以 `refine ⟨e z, e.symm_apply_apply z, ?_⟩` 开始，面对 `hc : e.symm c = z` 用 `congrArg e hc`、`simpa` 得 `c = e z`。

2. **衔接到本成果的核心证明**

   矩阵桥先写 `have h := freePairSpace_eq_map_rowPairSpace N A`。若 `rw [h]` 找不到 `rowMul`，用 `change` 暴露 `N.transpose.mulVecLin` 和 `(A*N).transpose.mulVecLin`。维数直接用 `LinearEquiv.finrank_map_eq`，成员关系则用 `Submodule.mem_map` 两向拆存在量词。

3. **收束到可验收的声明**

   矩阵版若只有维数结论，另导出逐行等价：给 `z : (k⊕k) → K`，右端写 `∃ l, Matrix.vecMul l (rowPairMatrix N A) = z`。用 `rowSpace_eq_range_transpose_mulVecLin` 把行空间成员变成 `LinearMap.mem_range`，逐坐标展开 `Matrix.mulVecLin`。最后才合并接口。

4. **逐层检查**

   在 `lean/` 下先运行 `lake env lean <新增证明文件的相对路径>`，确认当前子引理单独通过；把新增模块导入成果入口后运行 `lake build Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.R00_02_01_AttainablePairs.Main`。 对最终声明用 `#check @声明名` 检查所有假设和量词，用 `#print axioms 声明名` 检查证明依赖。

### 可运行的子引理

在导入 `Mathlib` 的文件中可单独验证以下步骤，然后替换成上文的成果专用参数。

```lean
example {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (z : V) :
    ∃! c, (Module.finBasis K V).equivFun.symm c = z := by
  let e := (Module.finBasis K V).equivFun
  refine ⟨e z, e.symm_apply_apply z, ?_⟩
  intro c hc
  change e.symm c = z at hc
  simpa using congrArg e hc
```
