# TODO_LEAN：00.03.01 条件的行空间形式

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/00_原始问题的等价变形/00.03_投影与结构界/00.03.01_条件的行空间形式.md`。

- 当前状态：**partial**
- 已形式化：7 行；待补：1 行

## 已形式化

- 三个投影 $\pi_1,\pi_2,\pi_\lambda$ ｜ `Auxiliary.lean` / `pi1`、`pi2`、`piLam` ｜ 已形式化
- 行对子空间 $W=\operatorname{span}\{(H_i,(H_A)_i)\}$ ｜ `Auxiliary.lean` / `pairRowSpace` ｜ 已形式化
- 投影的像等于相应行空间 ｜ `Auxiliary.lean` / `pi1_pairRowSpace`、`pi2_pairRowSpace`、`piLam_pairRowSpace` ｜ 已形式化
- Claim 1（(5a) 的行空间形式） ｜ `Main.lean` / `conditions_via_W`（第一分量）` ｜ 已形式化
- Claim 2（(5b) 的投影形式） ｜ `Main.lean` / `conditions_via_W`（第二分量）` ｜ 已形式化
- Main Theorem（两部分合取） ｜ `Main.lean` / `conditions_via_W` ｜ 已形式化
- 原始 (5a)(5b) ↔ 投影条件 ｜ `Main.lean` / `raw_conditions_via_W` ｜ 已形式化

## 待补的 Lean 内容

- 实数据、复谱版本（λ∈ℂ 的投影条件）的复化桥接 ｜ — ｜ 未形式化（registry 登记）

## registry 登记的缺口

- 实数据、复谱版本（λ∈ℂ 的投影条件）的复化桥接

## 已知困难与边界（摘自 §4.1/§4.2）

- **只翻译，不判定。** 本条只把两条秩条件换成投影条件，不含任何"某个 $W$ 满足右端"的断言。
- **不含维数信息。** 本条的结论只有两个等价式；$\dim W$ 的大小与 $\pi_1(W)$、$\pi_2(W)$ 的落点都不在结论内。
- **$R$ 消失。** 翻译后 $R$ 不再出现，但本条不给出 $W$ 的参数化或枚举方式。
- **域与参数。** 按 $K=\mathbb R$、$\lambda\in\mathbb C$ 陈述；不讨论 $(5b)$ 在其他取值域上的版本。

## 验收标准

- `lake build Q1.Section00_EquivalentReformulation.Subsection03_Projections.R00_03_01_RowSpaceForm.Main` 通过（或对应 Section 入口）；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`scripts/check_structure.py`、`scripts/lean/check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。

## 从已有声明接续

先为两实投影证明复化与取像可交换；对 λ=u+iv，以实部虚部展开 λπ₁−π₂，再将所得实线性方程与复核对应。最后用秩零度将逐频核条件送回 conditions_via_W。
