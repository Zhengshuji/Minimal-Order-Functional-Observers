# TODO_LEAN：06.01.01 原始压缩与右块提取

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/06_Kronecker结构约化/06.01_几何约化/06.01.01_原始压缩与右块提取.md`。

- 当前状态：**partial**
- 待补：1 行


## 待补的 Lean 内容

- 本条 ｜ — ｜ 未形式化（见审计记录）

## registry 登记的缺口

- registry 未单独登记可枚举缺口（或缺口已并入上节）。

## 已知困难与边界（摘自 §4.1/§4.2）

- 实施边界及验收见下节。

## 验收标准

- `lake build Q1.Section06_Kronecker.Subsection01_GeometricReduction.R06_01_01_GeometricReduction.Main` 通过（或对应 Section 入口）；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`scripts/check_structure.py`、`scripts/lean/check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。

## 实施顺序

复用 Section 00 的行对映射。先用 Cayley–Hamilton 证明可观测行空间不变，在其商上用复特征值排除非零可行像。块计数走正文 G3，以共同预解式分母和 Lagrange 插值识别核和，再用 Vandermonde 计维差分。链用 Fin (d+1) → 源坐标，迁入旧 PinnedChains 的补零嵌入与最高系数商同构。验收同时给出源、目标可逆坐标及对两个箭头的交换式。Kronecker 标准形先作为有显式严格等价数据的参数。

## 目标声明草图

下列签名用于确定接口。辅助谓词及实参按对应模块补齐。

```text
observable_preimage : comap rho (map rho observableRows) = observableRows
extract_chains_correct : StrictEquivalenceOnRightPart (extractChains input)
```

先在对应成果 Main 中验收中间声明的假设、量词和输出，再用 #print axioms 检查依赖。条件性声明保留实际未完成的几何或成本接口为显式假设，通过后同步登记正文覆盖表及 results.json。
