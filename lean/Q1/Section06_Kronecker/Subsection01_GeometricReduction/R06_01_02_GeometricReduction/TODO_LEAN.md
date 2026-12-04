# TODO_LEAN：06.01.02 子丛表示与维数公式

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/06_Kronecker结构约化/06.01_几何约化/06.01.02_子丛表示与维数公式.md`。

- 当前状态：**partial**
- 待补：1 行


## 待补的 Lean 内容

- 本条 ｜ — ｜ 未形式化（见审计记录）

## registry 登记的缺口

- registry 未单独登记可枚举缺口（或缺口已并入上节）。

## 已知困难与边界（摘自 §4.1/§4.2）

- 实施边界及验收见下节。

## 验收标准

- `lake build Q1.Section06_Kronecker.Subsection01_GeometricReduction.R06_01_02_GeometricReduction.Main` 通过（或对应 Section 入口）；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`scripts/check_structure.py`、`scripts/lean/check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。

## 实施顺序

用 Fin (a+1) 表示定次齐次单项式。对每一对块，验证两个移位交换式，继而由 Ypᵢ=Xpᵢ₊₁ 及 X、Y 互素推出同一个乘子。若走求值正合列，先得 H⁰(φ)=q₀，再从乘 X 的交换式消去目标上的单射，得到 H⁰(φ(-1))=q₋₁。逆向在两个商截面空间构造一次式乘法并证明单射，取对偶恢复全部射影频率。将分裂与两次截面正合分别做成可实例化的接口，最后用 06.02.01 在同一整数次数列表中选有理列。

## 目标声明草图

下列签名用于确定接口。辅助谓词及实参按对应模块补齐。

```text
block_hom_is_multiplication : CommutesWithXY p q → ∃ f, ActsByMultiplication p q f
kernel_witness_iff : FeasibleSpace W ↔ Nonempty (KernelBundleWitness W)
```

先在对应成果 Main 中验收中间声明的假设、量词和输出，再用 #print axioms 检查依赖。条件性声明保留实际未完成的几何或成本接口为显式假设，通过后同步登记正文覆盖表及 results.json。
