# TODO_LEAN：06.03.03 位复杂度账本

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/06_Kronecker结构约化/06.03_行槽模型与复杂度/06.03.03_位复杂度账本.md`。

- 当前状态：**partial**
- 待补：1 行


## 待补的 Lean 内容

- 本条 ｜ — ｜ 未形式化（见审计记录）

## registry 登记的缺口

- registry 未单独登记可枚举缺口（或缺口已并入上节）。

## 已知困难与边界（摘自 §4.1/§4.2）

- 实施边界及验收见下节。

## 验收标准

- `lake build Q1.Section06_Kronecker.Subsection03_RowSlotComplexity.R06_03_03_RowSlotComplexity.Main` 通过（或对应 Section 入口）；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`scripts/check_structure.py`、`scripts/lean/check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。

## 实施顺序

先以显式编码长度定义定性成本规格 ∃ c d, cost≤c*(inputSize+1)^d。bitBudget 的固定指数暂作待核算式。持久基初始清分母后证明每次更新的绝对值界至多乘 1+B，按标签累计更新次数小于初始维数，取二进位长得到可加递推，失败候选恢复父状态。异常点用加边法从原查询矩阵重算，按因子整除、根数和主元升级分别证明高度与节点界，计入矩阵尺寸、插值、gcd、拟阵交重启与有理提升。

## 目标声明草图

下列签名用于确定接口。辅助谓词及实参按对应模块补齐。

```text
height_after_updates : coeffHeight state ≤ initHeight + labelUpdates * slopeGrowth
find_bit_polynomial : ∃ c d : ℕ, ∀ input, bitCost (find input) ≤ c * (inputSize input + 1)^d
```

先在对应成果 Main 中验收中间声明的假设、量词和输出，再用 #print axioms 检查依赖。条件性声明保留实际未完成的几何或成本接口为显式假设，通过后同步登记正文覆盖表及 results.json。
