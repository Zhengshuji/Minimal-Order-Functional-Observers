# TODO_LEAN 00.02.02 子空间夹逼与可实现性

## Lean 实施框架

现有入口为 `Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.R00_02_02_Sandwich.Main`。 可用声明包括 `sandwich_criterion`、`sandwich`、`sandwich_converse`。 待证目标见[数学陈述与证明](<../../../../../docs/成果/00_原始问题的等价变形/00.02_子空间与可实现性/00.02.02_子空间夹逼与可实现性.md>)的 §2.4 和 §3.1。

### 接口与表示

从 `sandwich_criterion` 提供的原像与维数界出发。若调用方需坐标化见证，从 00.02.01 的权威接口导入坐标等价。

### 声明草图

下列是目标类型的草图。大写辅助谓词、数据类型和未绑定记号按上面的表示补齐，已有声明沿用现有签名。

```text
realize_with_coordinates (h₀ : W₀ ≤ W) (hT : W ≤ T)
    (hd : Module.finrank K W ≤ Module.finrank K W₀ + r) :
  ∃ R : Matrix (Fin r) (Fin n) K, rowSpace (Matrix.fromRows L₀ R * M) = W
```

### 证明顺序

在 `W/W₀` 的补空间选基，借 `sandwich_converse` 得出逐行提升。对提升后的行对逐个应用坐标等价。反向从坐标用逆等价恢复行对，再用原像逻辑构造矩阵。

### 验收

唯一性针对行对的基坐标。除非另有核为零假设，不能宣称原始自由行唯一。用 `r=0` 检查只产生 `W₀`。

## 分步实现与验证

1. **先拆出可独立验证的引理**

   先实例化 `sandwich_converse` 得 `⟨R,hR⟩`。对 `R*M` 的第 i 行用 `Submodule.subset_span ⟨i,rfl⟩` 证明它在自己的行空间，再用 `rowSpace_mul_le` 推到 `rowSpace M`。这样可构造可达行对的子类型，避免另外证明行存在性。

2. **衔接到本成果的核心证明**

   坐标见证用 `fun i => pairCoordinates f g ⟨pair i, hPair i⟩`，用 `LinearEquiv.symm_apply_apply` 回读。若需显式 `W/W₀` 的基，复用 `sandwich_converse` 已用的补空间 `W ⊓ V`：先证明 `W₀ ⊔ (W ⊓ V) = W`，再由 `finrank_sup_add_finrank_inf_eq` 得到补空间维数。

3. **收束到可验收的声明**

   对空 `Fin 0` 用 `Fin.elim0` 处理逐行性质。证明末尾通过 `Matrix.fromRows_mul` 与行空间的 `sup` 等式，核验坐标见证产生的空间恰为 W。

4. **逐层检查**

   在 `lean/` 下先运行 `lake env lean <新增证明文件的相对路径>`，确认当前子引理单独通过；把新增模块导入成果入口后运行 `lake build Q1.Section00_EquivalentReformulation.Subsection02_Subspaces.R00_02_02_Sandwich.Main`。 对最终声明用 `#check @声明名` 检查所有假设和量词，用 `#print axioms 声明名` 检查证明依赖。
