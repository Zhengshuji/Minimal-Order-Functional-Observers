# TODO_LEAN：00.03.01 条件的行空间形式

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/Section00_EquivalentReformulation/Subsection03_Projections/00.03.01_条件的行空间形式.md`。

- 当前状态：**partial**
- 已形式化：7 行；待补：0 行

## 已形式化

- 三个投影 $\pi_1,\pi_2,\pi_\lambda$ ｜ `Auxiliary.lean` / `pi1`、`pi2`、`piLam` ｜ 已形式化
- 行对子空间 $W=\operatorname{span}\{(H_i,(H_A)_i)\}$ ｜ `Auxiliary.lean` / `pairRowSpace` ｜ 已形式化
- 投影的像等于相应行空间 ｜ `Auxiliary.lean` / `pi1_pairRowSpace`、`pi2_pairRowSpace`、`piLam_pairRowSpace` ｜ 已形式化
- Claim 1（(5a) 的行空间形式） ｜ `Main.lean` / `conditions_via_W`（第一分量） ｜ 已形式化
- Claim 2（(5b) 的投影形式） ｜ `Main.lean` / `conditions_via_W`（第二分量） ｜ 已形式化
- Main Theorem（两部分合取） ｜ `Main.lean` / `conditions_via_W` ｜ 已形式化
- 原始 (5a)(5b) ↔ 投影条件 ｜ `Main.lean` / `raw_conditions_via_W` ｜ 已形式化

## 待补的 Lean 内容

- 3.2 表未列出逐条缺口；见 registry 的 missing 与 §4.2。

## registry 登记的缺口

- 实数据、复谱版本（λ∈ℂ 的投影条件）的复化桥接

## 已知困难与边界（摘自 §4.2）

- **$\omega=0$。** 两个等价式都不带 $\omega\ge1$ 的假设；此时 $H=0$，Claim 1 读作 $\operatorname{row}H_A\subseteq\operatorname{row}H=0$，Claim 2 的每点秩条件读作 $\operatorname{rank}(\lambda H-H_A)=0$ 对一切 $\lambda$。
- **$\lambda$ 的取值范围。** Claim 2 在 $\mathbb C$ 上量化；$\lambda$ 取实值时 $\pi_\lambda$ 作用在 $W$ 本身，取复值时须复化。
- **列分块固定。** $\pi_1$、$\pi_2$ 按 $W=\operatorname{row}[H\ H_A]$ 的列分块（前 $k$ 列、后 $k$ 列）定义；结论依赖这一分块，而不只依赖 $W$ 的抽象同构类。
- **只翻译，不判定。** 本条只把两条秩条件换成投影条件，不含任何"某个 $W$ 满足右端"的断言。
- **不含维数信息。** 本条的结论只有两个等价式；$\dim W$ 的大小与 $\pi_1(W)$、$\pi_2(W)$ 的落点都不在结论内。
- **$R$ 消失。** 翻译后 $R$ 不再出现，但本条不给出 $W$ 的参数化或枚举方式。

## 验收标准

- `lake build Q1.Section05_FibreGeometry.Main`（或对应 Section 入口）通过；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`check_structure.py`、`check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。
