# TODO_LEAN：06.03.02 三种阶数约定

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/06_Kronecker结构约化/06.03_行槽模型与复杂度/06.03.02_三种阶数约定.md`。

- 当前状态：**partial**
- 待补：矩阵实例化、输出独立及 DP 接合


## 已验证

`pinned_lift_iff` 给出抽象双边区间。`exists_independent_lift_iff` 接入压缩映射：固定子空间 $A$、给定可达像 $W$，以 $A\le X$、$\rho(X)=W$、$\dim X=q$ 表述独立提升。证明复用 `finrank_comap_eq` 和限制映射的秩零度公式。

## 待补

从固定独立行和 $A\le X$ 显式补成 $X$ 的有序基。输出独立时在模 $\operatorname{row} C$ 的商空间中处理，保持固定行与输出行的独立性。最后对 DP 的可达维数取存在量词并交上原始范围 $q\le n$。

## 验收标准

- `lake build Q1.Section06_Kronecker.Subsection03_RowSlotComplexity.R06_03_02_RowSlotComplexity.Main` 通过（或对应 Section 入口）；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`scripts/check_structure.py`、`scripts/lean/check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。

## 实施顺序

迁入旧 pinned_lift_iff，实例化 A=row L₀、B=ker ρ、C=comap ρ W。用和形式写上下界，避免 Nat 减法截断。把给定独立行扩为所得行空间的一组基。输出独立在输出行空间的商中重复，在 row C_y≤ker ρ 下转回 q+p≤w+κ。三种模型各自证明 acceptsDimension 与对应原始矩阵见证等价。

## 目标声明草图

下列签名用于确定接口。辅助谓词及实参按对应模块补齐。

```text
accepts_iff_has_matrix : acceptsDimension model fixedRowsOK fixedOutputsOK r0 s0 w κ p q ↔ ∃ R, RealizesPinnedSpace model L0 R W q
```

先在对应成果 Main 中验收中间声明的假设、量词和输出，再用 #print axioms 检查依赖。条件性声明保留实际未完成的几何或成本接口为显式假设，通过后同步登记正文覆盖表及 results.json。

矩阵桥的前提要包括 W₀≤W、W 位于实现映射的像内、w=finrank W，以及两个独立性守卫与矩阵秩条件的等价。
