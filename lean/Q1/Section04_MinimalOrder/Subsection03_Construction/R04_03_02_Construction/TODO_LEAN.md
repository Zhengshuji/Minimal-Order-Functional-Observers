# TODO_LEAN：04.03.02 最小阶观测器的构造

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/04_最小阶与构造/04.03_判定接口与构造/04.03.02_最小阶观测器的构造.md`。

- 当前状态：**partial**
- 已形式化：1 行；待补：1 行

## 已形式化

- 证明起点 ｜ `liftRows` ｜ 辅助声明已编译，主定理待证

## 待补的 Lean 内容

- 本条 ｜ — ｜ 未形式化（见审计记录）

## registry 登记的缺口

- registry 未单独登记可枚举缺口（或缺口已并入上节）。

## 已知困难与边界（摘自 §4.1/§4.2）

- **未形式化**：3.2 无 Lean 声明。
- **条件性**：结论 41 明确以 Basu–Pollack–Roy 型精确半代数采样接口为条件；本条不实现该接口。
- **输出表示不是数值近似**：$R$ 以实一元表示加 Thom 编码给出，长度界是位长界，不是浮点精度。
- **常数非最优**：$K=t(m'-t)+2\omega\le\ell^2+2\ell$、$s,d=O(\ell+1)$ 与 $\exp\bigl(O(\ell^2\log(\ell+2))\bigr)$ 只用于申报复杂度，未优化。
- **依赖 04.03.01**：阶搜索由 $\mathrm{OPT}$ 完成，故结论 42 继承其窗口条件（G5 只可能经该窗口进入）；本条不重证 $\mathrm{OPT}$。
- **不声称有理输出**：只给精确实代数形式；$R$ 的元素不保证在 $\mathbb Q$ 上。

## 验收标准

- `lake build Q1.Section04_MinimalOrder.Subsection03_Construction.R04_03_02_Construction.Main` 通过（或对应 Section 入口）；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`scripts/check_structure.py`、`scripts/lean/check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。

## 从已有声明接续

入口为 `Q1.Section04_MinimalOrder.Subsection03_Construction.R04_03_02_Construction.Main`。

`liftRows` 给出本条的起点。令 I=Fin t、ρ 为乘 [N AN] 的行映射，用图卡行属于行空间构造 hz。此处给出存在性提升；精确算法需选定有理枢轴并解 t 个系统，追踪共享实代数参数的分母、次数与输出位长。
