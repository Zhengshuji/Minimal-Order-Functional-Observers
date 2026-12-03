# TODO_LEAN：04.01.01 最小阶定理与饱和

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/04_最小阶与构造/04.01_最小阶定理/04.01.01_最小阶定理与饱和.md`。

- 当前状态：**partial**
- 已形式化：6 行；待补：6 行

## 已形式化

- 同域 DEC 的向上封闭性与自由行数阈值等价 ｜ `DEC_of_le`、`exists_DEC_le_iff` ｜ 已形式化
- $\mathrm{DEC}$ 的定义（$q=r_0+r$） ｜ `Definitions.lean` / `DEC` ｜ 已形式化
- Claim 1（补零构造） ｜ `Auxiliary.lean` / `fromRows_zero_mul`、`fromRows_zero_pencil` ｜ 已形式化
- Claim 2（秩不变式） ｜ `Auxiliary.lean` / `rowSpace_fromRows_zero`、`rank_fromRows_zero`、`rowSpace_mul_congr`、`rowSpace_pencil_congr` ｜ 已形式化
- $(5a)(5b)$ 的行空间形式 ｜ `Auxiliary.lean` / `rawAlgebraic_iff_rowSpace`、`rawSpectral_iff_finrank`、`rawConditions_congr` ｜ 已形式化
- Claim 3（单调性） ｜ `Main.lean` / `DEC_succ` ｜ 已形式化（无界行槽版，强于原始范围）

## 待补的 Lean 内容

- Claim 4（饱和性） ｜ — ｜ 未形式化
- Claim 5（MINDEC） ｜ — ｜ 未形式化
- Claim 6（最小阶公式与上界） ｜ — ｜ 未形式化
- 饱和性（Claim 4） ｜ — ｜ 未形式化（registry 登记）
- MINDEC 退化（Claim 5） ｜ — ｜ 未形式化（registry 登记）
- 最小阶公式与上界（Claim 6） ｜ — ｜ 未形式化（registry 登记）

## registry 登记的缺口

- 饱和性（Claim 4）
- MINDEC 退化（Claim 5）
- 最小阶公式与上界（Claim 6）

## 已知困难与边界（摘自 §4.1/§4.2）

- Claim 1–3 只用到"添加零行不改变行空间/秩"，与 $(5a)(5b)$ 的具体判据无关。
- Claim 4–6 使用 00.02.02 的夹逼与逆向可实现性、00.03.01 的投影结构界；不依赖 00.03.02 的复化桥接。
- 最小阶可达性是有限集上的最小值，未给出构造算法；构造见 04.03.02。

## 验收标准

- `lake build Q1.Section04_MinimalOrder.Subsection01_MinimalOrderTheorem.R04_01_01_MinimalOrderTheorem.Main` 通过（或对应 Section 入口）；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`scripts/check_structure.py`、`scripts/lean/check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。

## 从已有声明接续

对增加的自由行数归纳使用 DEC_succ。固定最小见证时，抽取 W/W₀ 的基并提升；反向用自由行张成该商空间得到阶数下界。最后限制到 q≤n，并对无解分支及 r=0 单独验证。
