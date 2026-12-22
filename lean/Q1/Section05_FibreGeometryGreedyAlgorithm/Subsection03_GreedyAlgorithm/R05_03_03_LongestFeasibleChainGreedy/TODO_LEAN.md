# TODO_LEAN：05.03.03 最长可行链的贪心选择

- 状态：**未开始**（`Main.lean` 只有 `import Mathlib` 占位；入口文件当前带 UTF-8 BOM，`lake build ...R05_03_03_LongestFeasibleChainGreedy.Main` 报 `expected token`）。没有任何本条声明，不能登记为“仅陈述”或“部分证明”。
- 文档：`docs/成果/05_基于纤维几何的贪心算法/05.03_贪心算法/05.03.03_最长可行链的贪心选择.md` §3–§5。
- 原则：05.03.01–02 未给出实际定义和定理前，不新增以抽象假设代替原结论的条件版定理。

## 1. 必须先完成的最小前驱

### 05.03.01 容量条件与判定

定义（建议接口名见该 Result 的 §5）：

- `baseMatrix`：$\mathcal K$ 的列基 $K_b$。
- `gammaFamily`：$\Gamma(\lambda)=(\lambda I-\mathcal A)K_b$。
- `genericCapacity`：$g_d=\operatorname{rank}_{\mathbb C(\lambda)}[\Gamma(\lambda)\mid N_d]-h$。
- `capacitySpace`：$E_d(\alpha)$（$\alpha\in\mathbb C$）与 $E_d(\infty)$。
- `capacityCondition`：$\dim E_d(x)\ge j$ 对所有 $x\in\mathbb C\cup\{\infty\}$。
- `FeasibleOrderedPrefix`：非增链长、两项独立性检验、空前缀约定及相容性。

定理：

- `tailCapacity_iff`：固定与 $d$ 相容的可行有序前缀（已有 $j-1$ 条链）时，存在长度 $d$ 的新链使链尾保持独立，当且仅当 $\dim E_d(\infty)=\operatorname{rank}[K_b\mid\mathcal A^{d-1}N_d]-h\ge j$。
- `headCapacity_iff`：固定前缀与 $\alpha\in\mathbb C$ 时，存在长度 $d$ 的新链使 $\alpha$ 处链首保持独立，当且仅当 $\dim E_d(\alpha)=\operatorname{rank}[\Gamma(\alpha)\mid N_d]-h\ge j$。
- `capacitySpace_mono`：$e\ge d$ 时 $E_e(x)\subseteq E_d(x)$ 对每个 $x\in\mathbb C\cup\{\infty\}$。
- `capacity_necessary`、`exists_twoPoint_head_of_capacity`：容量条件成立时，对任意有限集 $S\subseteq\mathbb C$ 可选 $v\in\mathfrak B_d$ 同时保链尾与 $S$ 上的链首独立；特别地 $g_d\ge j$。
- `capacity_iff_minors`：容量条件当且仅当 $\operatorname{rank}[K_b\mid\mathcal A^{d-1}N_d]\ge h+j$ 且 $[\Gamma(\lambda)\mid N_d]$ 的全部 $(h+j)$ 阶子式的首一 gcd 为 $1$（空族或全零族 gcd 约定为 $0$）；并给出 $g_d$ 为有限点容量的最大值。

### 05.03.02 基于余量的分析

定义：

- `deltaVector`：对候选链族取全部 $(h+j)$ 阶子式；不存在该阶时取零向量。
- `deltaNoCommonRoot`：$\gcd\Delta=1$ 的判定；同时固定 $\deg\Delta$、$\gcd\Delta$ 与空向量的约定。

定理：

- `extend_chain_of_genericCapacity`：可行有序前缀、容量条件成立且 $g_d>j$ 时，存在 $v\in\mathfrak B_d$ 使追加后成为可行有序前缀。
- `delta_degree`：候选链族通过链尾检验、总长 $\sigma=\sum_i d_i$ 时，$\deg\Delta=h+j-\sigma$（$\Delta\ne0$ 由链尾独立性保证）。
- `feasible_of_delta_noCommonRoot`：全谱链首独立当且仅当 $\gcd\Delta=1$。
- `tight_chain_comparison`：$g_d=j$，两组各 $j$ 条、每条链长至少 $d$ 的链族中，第一组过链尾检验且总长 $\sigma$，第二组可行且总长 $\sigma'$，则 $\deg(\gcd\Delta)=\sigma'-\sigma$；故 $\sigma\le\sigma'$，取等当且仅当第一组可行。
- `feasible_extension_iff`：固定相容可行前缀且容量满足，任选使追加后链尾独立的 $v\in\mathfrak B_d$ 及其子式向量 $\Delta_v$，则存在长度 $d$ 的可行延拓当且仅当 $g_d>j$，或 $g_d=j$ 且 $\gcd\Delta_v=1$。

### 最终正确性的其他最小前驱

`05.02.03.5`（链尾独立性与链基结构）、`05.02.03.7`（空间谱可行子空间的链族表示）、`05.02.03.8`（最小投影维数的链表示）、`05.02.01.4`（入口检验）、`05.01.02.1`、`05.01.02.4`（空间谱可行性与 $\omega_*$ 定义）。这些 Result 的 Lean 目前也都是未迁移；不能先用抽象假设包装它们。

## 2. 本条义务与建议顺序

1. 等 05.03.01.1–3 和 05.03.02.1 的定义落地后，建立本条的链族/前缀语境。目标先写命题类型（`Statements.lean` 或主题文件），不加入全局实例或公理。
2. `greedy_exchange_step`（对应 05.03.03.1）：两可行有序前缀各有 $j-1$ 条链、总长 $\sigma\ge\sigma'$；若 $d$ 与两者相容且第二前缀可追加长度 $d$ 的可行链，则第一前缀也可。
3. `greedyLongestChains`（对应 05.03.03.2.def）：实现 §3.2.3 的选择规则——候选上界 $D$、容量检验、初选链首、$g_d>j$ 与 $g_d=j$ 分支、首个成功记录、返回共同零化子 $U$ 与 $\omega_*$。算法必须是实际选择规则，不能把“存在某个 $v$”放进前提。
4. 单步与范围：`greedy_step_iff_extension`、`greedy_range_exhaustive`、`greedy_invariant`（对应 `.2.step`、`.2.invariant`）。
5. 终止性：`greedy_terminates`（对应 `.2.termination`），用 $\sigma$ 严格增加且 $\sigma\le\mu-\dim Q_0$ 作为终止度量。
6. 最优性与输出：`greedy_dominates`、`greedy_total_length_max`、`greedy_returns_space`（对应 `.2.optimal`、`.2.space`）。
7. 唯一性：`greedy_choice_independent`（对应 05.03.03.3），由逐项支配与无余量比较推出；不声称链首或共同零化子唯一。
8. 最后组合 `greedyLongestChains_spec`，必须同时包含：可行性、对任意可行非增链长序列的逐项支配/总长最大、终止性、返回 $U$ 谱可行且 $\dim U=\omega_*$。

## 3. 卡点与禁止事项

- 05.03.01、05.03.02 的 Lean 目录目前都只有占位入口，尚无定义和定理；这是本条的首要阻塞。
- 不得用“若存在可行延拓则选择它”这类抽象假设代替 §3.2.3 的选择规则；不得把待证命题放进结构字段或实例。
- 不得为通过构建而新增公理、`sorry`、`admit`；不得把条件版结论登记为完成。
- 05.03.01–02 的实现接口与该文档 §5 表保持一致；若发现正文陈述有疑义，先按组织规范 §10 记录差异，不改前提。

## 4. 验收命令

```bash
cd lean && export PATH=$HOME/.elan/bin:$PATH
lake build Q1.Section05_FibreGeometryGreedyAlgorithm.Subsection03_GreedyAlgorithm.R05_03_03_LongestFeasibleChainGreedy.Main
```

以及仓库根目录的 `check_no_placeholders.py`、`check_mapping.py`、`check_dependency_closure.py`。在完整前驱尚未落地时，只编译本条的目标模块并在 `§5` 如实记录“未运行/阻塞”，不得引用旧日志代替。
