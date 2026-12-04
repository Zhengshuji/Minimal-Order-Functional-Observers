# TODO_LEAN：06.03.04 主定理与复杂度状态

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/06_Kronecker结构约化/06.03_行槽模型与复杂度/06.03.04_主定理与复杂度状态.md`。

- 当前状态：**partial**
- 待补：1 行


## 待补的 Lean 内容

- 本条 ｜ — ｜ 未形式化（见审计记录）

## registry 登记的缺口

- registry 未单独登记可枚举缺口（或缺口已并入上节）。

## 已知困难与边界（摘自 §4.1/§4.2）

- 实施边界及验收见下节。

## 验收标准

- `lake build Q1.Section06_Kronecker.Subsection03_RowSlotComplexity.R06_03_04_RowSlotComplexity.Main` 通过（或对应 Section 入口）；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`scripts/check_structure.py`、`scripts/lean/check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。

## 实施顺序

分别定义 DEC 的双向矩阵规格、OPT 的最小性和 FIND 的有理输出规格，验证输出复化以后满足原始两条秩条件。truncate_minimum_spec 只用于有界行槽 OPT；行满秩与输出独立必须检查全部可达维数的双边区间。把 DP 回溯、一般固定型限缩和带固定行提升串联。先证明实际求解函数满足规格，再接 06.03.03 的执行成本。

## 目标声明草图

下列签名用于确定接口。辅助谓词及实参按对应模块补齐。

```text
dec_spec : dec model input q = true ↔ ∃ R, MatrixFeasible model input q R
find_spec : CorrectMinimumWitness model input (find model input)
```

先在对应成果 Main 中验收中间声明的假设、量词和输出，再用 #print axioms 检查依赖。条件性声明保留实际未完成的几何或成本接口为显式假设，通过后同步登记正文覆盖表及 results.json。
