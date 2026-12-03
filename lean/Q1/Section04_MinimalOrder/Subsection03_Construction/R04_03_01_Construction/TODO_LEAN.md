# TODO_LEAN：04.03.01 判定接口与最小阶二分

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/04_最小阶与构造/04.03_判定接口与构造/04.03.01_判定接口与最小阶二分.md`。

- 当前状态：**partial**
- 已形式化：1 行；待补：1 行

## 已形式化

- 证明起点 ｜ `bisectStep` ｜ 辅助声明已编译，主定理待证

## 待补的 Lean 内容

- 本条 ｜ — ｜ 未形式化（见审计记录）

## registry 登记的缺口

- registry 未单独登记可枚举缺口（或缺口已并入上节）。

## 已知困难与边界（摘自 §4.1/§4.2）

- **接口而非算法**：本条的界以判定子程序 $\mathrm{DEC}^{\mathrm{orig}}$ 及其代价 $T(q)$ 为参数；不重证 $T$，也不给出实现。
- **G5 只服务窗口**：去掉 G5 后 $n_0-p$ 上界失效；$q_0$ 仍是代数下界。
- **构造依赖表示**：结论 39(2) 要求 $W$ 以精确实代数描述给出；找到这样的 $W$ 是 04.03.02 的采样步骤，本条不包含。
- **未形式化**：3.2 无 Lean 声明。
- **不声称最优**：$O(\log(\ell+2))$ 是二分调用次数，未优化常数；每次调用的代价完全由 $T(q)$ 决定。

## 验收标准

- `lake build Q1.Section04_MinimalOrder.Subsection03_Construction.R04_03_01_Construction.Main` 通过（或对应 Section 入口）；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`scripts/check_structure.py`、`scripts/lean/check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。

## 从已有声明接续

入口为 `Q1.Section04_MinimalOrder.Subsection03_Construction.R04_03_01_Construction.Main`。

`bisectStep` 给出本条的起点。先判空区间与最大允许阶是否可行。在含首个可行值的闭区间上使用 bisectStep；用 DEC 单调性实例化已证的 `bisectStep_preserves_minimum`，保证首个可行值仍在新区间，再由 midpoint_bounds 建立区间长度递减。调用计数要证明每次长度至少减半。

- 先判空区间与最大允许阶是否可行。在含首个可行值的闭区间上使用 bisectStep；用 DEC 单调性证明首个可行值仍在新区间，再由 midpoint_bounds 建立区间长度递减。调用计数要证明每次长度至少减半。

## Lean 实施框架

现有入口为 `Q1.Section04_MinimalOrder.Subsection03_Construction.R04_03_01_Construction.Main`。 可用声明包括 `bisectStep`。 待证目标见[数学陈述与证明](<../../../../../docs/成果/04_最小阶与构造/04.03_判定接口与构造/04.03.01_判定接口与最小阶二分.md>)的 §2.4 和 §3.1。

### 接口与表示

以 `bisectStep` 为循环体，新建带长度递减的 `firstAccept` 和可执行调用计数。正确性签名应返回 `none` 当且仅当原始窗口内无可行阶，返回 `some q` 时给出可行性及窗口内最小性。

### 声明草图

下列是目标类型的草图。大写辅助谓词、数据类型和未绑定记号按上面的表示补齐，已有声明沿用现有签名。

```text
firstAccept_spec (accept : ℕ → Bool) (mono : Monotone accept) :
  firstAccept accept lo hi = some q ↔
    lo ≤ q ∧ q ≤ hi ∧ accept q = true ∧ ∀ j, lo ≤ j → j < q → accept j = false
```

### 证明顺序

先检查空窗口和右端，再用 DEC 单调性证明首个可行点保持在闭区间。`midpoint_bounds` 给下降，长度至少减半给对数调用数。把右端取为已证有效窗口与 `n−r₀` 的交，若使用 Fernando 上界就在接口显式传入该上界的条件。

### 验收

单点、空窗口、右端才可行、以及所有阶不可行均应能单独求值。按实际调用计入端点检查。

## 分步实现与验证

1. **先拆出可独立验证的引理**

   实现时可先用 `fuel : ℕ`，循环参数是 `lo hi`，在 `lo < hi` 时调用 `bisectStep`，`lo = hi` 返回该点。外层判空及 `accept hi`。正确性归纳所需假设是窗口长 ≤2^fuel 和存在最小可行点；计算端按已证明的收缩不等式给 fuel。

2. **衔接到本成果的核心证明**

   维护 `lo ≤ first ≤ hi` 和 `accept i = true ↔ first ≤ i`。先证明 `midpoint_bounds` 给窗口合法。命中时用阈值等价得 `first ≤ mid`，未命中则 `mid+1 ≤ first`。用 `omega` 解决闭区间算术，二等分的整除不等式先独立说清长度按端点差或点数计。

3. **收束到可验收的声明**

   用 `Finset.Icc` 规格刻画无结果、正确性与最小性，再证明调用成本是循环里每次加一及端点检查。不要用 `Classical.decEq` 来实现布尔 DEC，程序应接收可执行 `accept`。

4. **逐层检查**

   在 `lean/` 下先运行 `lake env lean <新增证明文件的相对路径>`，确认当前子引理单独通过；把新增模块导入成果入口后运行 `lake build Q1.Section04_MinimalOrder.Subsection03_Construction.R04_03_01_Construction.Main`。 对最终声明用 `#check @声明名` 检查所有假设和量词，用 `#print axioms 声明名` 检查证明依赖。

### 可运行的子引理

在导入 `Mathlib` 的文件中可单独验证以下步骤，然后替换成上文的成果专用参数。

```lean
example (accept : ℕ → Bool) {lo hi first : ℕ}
    (hlo : lo ≤ first) (hhi : first ≤ hi)
    (threshold : ∀ q, accept q = true ↔ first ≤ q) :
    let mid := (lo + hi) / 2
    let next := if accept mid then (lo, mid) else (mid + 1, hi)
    next.1 ≤ first ∧ first ≤ next.2 := by
  dsimp only
  by_cases hit : accept ((lo + hi) / 2) = true
  · simp [hit, hlo, (threshold _).mp hit]
  · have lower : (lo + hi) / 2 + 1 ≤ first :=
      Nat.succ_le_of_lt (lt_of_not_ge (mt (threshold _).mpr hit))
    simp [hit, lower, hhi]
```
