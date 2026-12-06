# TODO_LEAN：03.03.02 存在论实数归属与判定时间界

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/03_参数化与复杂度/03.03_参数化与存在论/03.03.02_存在论实数归属与判定时间界.md`。

- 当前状态：**partial**
- 待补：1 行


## 已完成

- `threshold_iff_at_cap`：单调谓词的阈值等价。
- `mindec_iff_capped`：`MINDEC` 的有限析取等价于 `min cap n` 处的单点判定。
- 仍缺：`encodeDEC` 的公式编码与满足性等价、两条时间界；需要先定义存在实数公式的语法与编码长度。

## 待补的 Lean 内容

- 本条 ｜ — ｜ 未形式化（见审计记录）

## registry 登记的缺口

- registry 未单独登记可枚举缺口（或缺口已并入上节）。

## 已知困难与边界（摘自 §4.1/§4.2）

- **只给上界**：$\mathrm{DEC}(q)\in\exists\mathbb R$ 是上界一侧；$\exists\mathbb R$-困难性（$q1$）不在本条，且仍开放。
- **未形式化**：3.2 无 Lean 声明。
- **条件性**：结论 27 的两条时间界分别继承 03.02.01/03.03.01 的后端条件；本条自身不重证它们。
- **不声称 $\mathrm{OPT}\in\exists\mathbb R$**：Paper II 没有此断言，本条只到 $\mathrm{MINDEC}$。
- **常数非最优**：归约的规模 $O(n^3)$ 与析取支数 $n+1$ 只用于多项式时间，未优化。

## 验收标准

- `lake build Q1.Section03_ParametricComplexity.Subsection03_Parametric.R03_03_02_Parametric.Main` 通过（或对应 Section 入口）；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`scripts/check_structure.py`、`scripts/lean/check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。

## 从已有声明接续

入口为 `Q1.Section03_ParametricComplexity.Subsection03_Parametric.R03_03_02_Parametric.Main`。

`threshold_iff_at_cap` 给出本条的起点。把 P 实例化为自由行数的 DEC，cap 取原始范围内的 Q−r₀，并单独处理 Q<r₀。将固定阶的图卡多项式编码为存在实数公式，核对编码长度；两条判定时间界需分别给出统一算法及成本。

## Lean 实施框架

现有入口为 `Q1.Section03_ParametricComplexity.Subsection03_Parametric.R03_03_02_Parametric.Main`。 可用声明包括 `threshold_iff_at_cap`。 待证目标见[数学陈述与证明](<../../../../../docs/成果/03_参数化与复杂度/03.03_参数化与存在论/03.03.02_存在论实数归属与判定时间界.md>)的 §2.4 和 §3.1。

### 接口与表示

建议 `Formula.lean` 使用带有理系数的存在实数句法，分别导出 `encodeDEC` 的满足性等价及编码位长界；`Bounds.lean` 合并时间界。

### 声明草图

下列是目标类型的草图。大写辅助谓词、数据类型和未绑定记号按上面的表示补齐，已有声明沿用现有签名。

```text
encode_dec_correct (hq₀ : r₀ ≤ q) (hqn : q ≤ n) :
  (encodeDEC input q).Satisfiable ↔ DECOriginal input q
mindec_iff_capped : MINDEC input cap ↔ r₀ ≤ min cap n ∧ DECOriginal input (min cap n)
```

### 证明顺序

将秩分解、左右逆和 `S(λ)(λX−G)=I` 的系数比较编码成有界变量方程。把 `ω=0` 编为两块为零。用 `threshold_iff_at_cap` 和 `DEC_of_le` 把阈值归约到原始上界内的单阶，再按输入采用两套可验证代价中的较小者。

### 验收

明确 `Q<r₀` 时无可行阶、`Q>n` 时截到 `n`。编码正确性与复杂度后端条件分别陈述。

## 分步实现与验证

1. **先拆出可独立验证的引理**

   将矩阵条目索引做成有限和类型，例如 X、B、G、两个逆和 S 系数各一支。证明赋值到矩阵元组的往返对应，再用 `Matrix.ext` 将每个恒等式解释为全部条目条件。

2. **衔接到本成果的核心证明**

   对多项式矩阵恒等式用 `Polynomial.ext`。只枚举到乘积可达的最高次，超界系数由次数上界为零；`ω=0` 独立分支不生成负指数。阈值只对合法区间实例化 `DEC_of_le`。

3. **收束到可验收的声明**

   复杂度接口单列输入编码长、生成公式时间、后端代价。两条上界若来自不同算法，最小界需要一个可计算的选择策略或并行交错模拟，并记入其代价。

4. **逐层检查**

   在 `lean/` 下先运行 `lake env lean <新增证明文件的相对路径>`，确认当前子引理单独通过；把新增模块导入成果入口后运行 `lake build Q1.Section03_ParametricComplexity.Subsection03_Parametric.R03_03_02_Parametric.Main`。 对最终声明用 `#check @声明名` 检查所有假设和量词，用 `#print axioms 声明名` 检查证明依赖。
