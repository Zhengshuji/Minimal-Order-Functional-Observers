# TODO_LEAN：04.01.01 最小阶定理与饱和

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/Section04_MinimalOrder/Subsection01_MinimalOrderTheorem/04.01.01_最小阶定理与饱和.md`。

- 当前状态：**partial**
- 已形式化：5 行；待补：3 行

## 已形式化

- $\mathrm{DEC}$ 的定义（$q=r_0+r$） ｜ `Definitions.lean` / `DEC` ｜ 已形式化
- Claim 1（补零构造） ｜ `Auxiliary.lean` / `fromRows_zero_mul`、`fromRows_zero_pencil` ｜ 已形式化
- Claim 2（秩不变式） ｜ `Auxiliary.lean` / `rowSpace_fromRows_zero`、`rank_fromRows_zero`、`rowSpace_mul_congr`、`rowSpace_pencil_congr` ｜ 已形式化
- $(5a)(5b)$ 的行空间形式 ｜ `Auxiliary.lean` / `rawAlgebraic_iff_rowSpace`、`rawSpectral_iff_finrank`、`rawConditions_congr` ｜ 已形式化
- Claim 3（单调性） ｜ `Main.lean` / `DEC_succ` ｜ 已形式化（无界行槽版，强于原始范围）

## 待补的 Lean 内容

- Claim 4（饱和性） ｜ — ｜ 未形式化
- Claim 5（MINDEC） ｜ — ｜ 未形式化
- Claim 6（最小阶公式与上界） ｜ — ｜ 未形式化

## registry 登记的缺口

- 饱和性（Claim 4）
- MINDEC 退化（Claim 5）
- 最小阶公式与上界（Claim 6）

## 已知困难与边界（摘自 §4.2）

- **$q=n$ 的边界.** 原始范围是 $r_0\le q\le n$，$q=n$ 时 $\mathrm{DEC}^{\mathrm{orig}}(n+1)$ 无定义，故原始单调性只写到 $q<n$；补零计算本身对任意 $q\ge r_0$ 成立，故 $\mathrm{DEC}^{\mathrm{slot}}$ 对全部 $q\ge r_0$ 单调。
- **零行与线性相关行.** 行槽模型允许零行与线性相关行；补出的 $R'$ 恰好多一个零行，结论不依赖 $R$ 的行独立性。
- **饱和性的截断.** 若 $r_0+m>n$，原始范围内的最大阶为 $n$，Claim 4(2) 的等式只在 $\mathrm{DEC}^{\mathrm{slot}}$ 中成立。
- **上界 $t_{\min}\le2\ell$** 依赖 00.03.01 的结构界；本条不使用"规定行模测量行独立"假设，因此不主张 $q_{\min}\le n_0-p$（后者需要该假设，见 04.03.01）。
- 本条只证明"增大阶数"方向与饱和性，不讨论减小阶数。
- Claim 1–3 只用到"添加零行不改变行空间/秩"，与 $(5a)(5b)$ 的具体判据无关。

## 验收标准

- `lake build Q1.Section05_FibreGeometry.Main`（或对应 Section 入口）通过；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`check_structure.py`、`check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。
