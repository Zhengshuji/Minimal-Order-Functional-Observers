# AGENT.md — Lean 交接文档

> 本文件面向下一个接手的 agent / 会话。目标：不靠聊天记录也能继续推进。
> 最后更新：2026-12-05；对应分支 `restructure/atomic-results`，提交 `9ef80bf`。

## 1. 仓库与构建

- WSL 路径：`/home/zsj/WorkSpace/lean4/Minimal-Order-Functional-Observers`
- 当前分支：`restructure/atomic-results`
- Lean：`leanprover/lean4:v4.35.0` + Mathlib
- 构建命令：

```bash
cd /home/zsj/WorkSpace/lean4/Minimal-Order-Functional-Observers/lean
export PATH="$HOME/.elan/bin:$PATH"
lake build Q1.SectionXX....RYY_YY_YY.Main
```

- 全量构建：`lake build Q1.All`
- 仓库检查：

```bash
cd /home/zsj/WorkSpace/lean4/Minimal-Order-Functional-Observers
python3 scripts/check_docs.py
python3 scripts/lean/check_no_placeholders.py
python3 scripts/lean/check_mapping.py
python3 scripts/lean/check_dependency_closure.py --render lean/docs/DEPENDENCY_AUDIT.md
python3 scripts/check_structure.py
```

- 当前 `9ef80bf` 的 `lean` / `docs` CI 均 success。

## 2. 登记状态（重要）

`lean/docs/results.json` 是 Result 的登记表：

- 41 个 Result；
- 17 个 `complete`；
- 24 个 `partial`。

规则：

- `complete` 只表示该 Result **自身**的陈述已 Lean 完成；
- 下游依赖、接口需求不算前面 Result 的未完成项；
- 不要为了下游去改写前面 Result 的陈述；
- `results.json` 的 `claims` 必须与真实声明名一致，否则 dependency closure / CI 失败；
- 主工作树可能残留其他并行会话未提交的 06 文件；**不要 `git add -A`**，只提交本次相关文件。

## 3. 硬性工作规则

1. **依赖判断细到模块 / 声明级**
   - 不只看 Subsection / Result 的整体 `status`；
   - 某个 Result 整体 blocked，不代表其中所有模块 blocked；
   - 只实现“自身依赖已完成 Lean 且可靠”的模块 / 引理；
   - 但不得把 Result 标为 `complete`，也不得把条件性声明当作完成。

2. **不跳跃**
   - 不因为“以后会用到”就提前实现依赖未完成的最终定理；
   - 前置的 Lean 没做扎实，不启动后继 Result。

3. **TODO_LEAN 是给子 agent 的接口文档**
   - 每个 Result 的 `TODO_LEAN.md` 应包含：精确签名、拆解、证明顺序、可复用声明、卡点、验收命令；
   - 派子 agent 时，先让它读对应 `TODO_LEAN.md`，只做其中一个最小目标；
   - 子 agent 产出必须由主会话逐行审读、编译、补文档后才能提交。

4. **子 agent 并行边界**
   - 只并行“彼此无依赖、且自身依赖已可靠”的模块；
   - 子 agent 只编译目标模块，不跑 `Q1.All`；
   - 子 agent 不 commit / push / 不碰主工作树；
   - 主会话统一合并、更新 `results.json`、`TODO_LEAN.md`、成果文档，再提交。

5. **验证纪律**
   - 禁止 `sorry` / `admit` / 新公理；
   - 每个新模块至少编译目标模块；
   - 提交后等干净 CI 通过；
   - 新声明要登记 `claims`，必要时更新 `missing`、3.2 表、索引。

6. **ChatGPT**
   - 复杂设计先自己推进到具体问题，再用**短提示词**问 ChatGPT；
   - 提示词少带自己的结论，避免引导；
   - ChatGPT 仍生成时不要反复重试；等它完成或把提示词交给用户；
   - 采用其建议前要核对仓库当前状态。

## 4. 当前主要缺口（按 Result）

### 03.01.02 系数规模界 — `partial`（原 03.01.01；输入数据部分已移到 02.04.02）

已完成：

- 位长算术、Bareiss 基础、Gram 元素位长；
- 20(1)(2) 的接口；
- 20(3) 的 λ-系数、窗口矩阵、清分母整数系数；
- 任意有理输入的分母因子：
  `ratPencil_minor_coeff_den_dvd`；
- 极大子式枚举：
  `MinorEnum.lean`（`minorIndex`、`majorMinorCoeff`、`intPencil_window_gramEntry_bitLen_le_47_enumerated`）；
- 输入建模：
  `RatPencilInputModel.lean`（`ratPencil_minor_coeff_bitLenRat_le_of_leftFactor`）。

剩余：

- 20(4) 的 `Φ/β` 定义与输入数据构造；
- 附录 A（结论 28–34）；
- 尚未把 `bL,bN,bA` 化成显式 `poly(n,L)`。

### 04.02.01 谱下界 — `partial`

已完成：

- 谱下界主链；
- `fullSpectrum_pairBridge` / `fullSpectrum_pairBridge_fromRows`；
- `DECℂ` 复域接口、`DEC_of_DECℂ`、`DECℂ_witness_realConditions`；
- `qMinℂ`、`qMinℂ_lower_bound`、`DECℂ_qMinℂ`、`qMinℂ_le`；
- 实/复最小阶桥：
  `qMin_eq_qMinℂ_of_DECℂ_at_qMin`。

关键数学事实：

> 实 `DEC` 只约束实频率，**不能**推出全复频率谱条件；已有 2×2 反例。
> 因此保留 `qMin^ℝ`（实 DEC）与 `qMin^ℂ`（DECℂ）两个量。

剩余：

- 把 `minFreeRowsℂ` / `qMinℂ` 迁到 04.01.01 定义层（ChatGPT 建议，尚未做）；
- 04.01.01 结构上界的全复频率接口；
- 实 `qMin` 与 `qMinℂ` 的无条件衔接（不是无条件可证，需复域假设）。

### 05.01.02 纤维 gcd 判据 — `partial`

已完成：

- 子式求值、秩–子式判据；
- gcd 与公共根；
- 结论 45 两方向：
  `leadingCoeff_det_genericPencil_submatrix`、
  `exists_good_point_iff_gcd_isUnit`；
- 纤维参数化对接：
  `exists_fibre_iff_exists_param`；
- 结论 48 的有理见证存在性：
  `RationalWitness.lean` / `exists_eval_ne_zero`、`exists_rational_eval_ne_zero`。

剩余：

- 结论 48 的**有理见证位长**；
- 结论 48 的位长陈述必须带 `H_D`。

### 00.03.03 整数补基与位长 — `partial`

已完成：

- `Elimination.lean`：可执行消元选行测试、单步位长界；
- `exists_ordered_completion_of_elimination`、`coordinate_change_of_elimination`。

剩余：

- k 步复合的多项式位界；
- 需要 Bareiss 精确除法 / Sylvester（Desnanot–Jacobi）恒等式。

### 06.01.01 — `partial`

已完成：

- `range_rowPair`；
- `comap_map_observable`、`finrank_map_observable`；
- 可观测链账本：
  `chainRank`、`chainIncrement`、`chainRank_mono`、`chainIncrement_eq_count`、`chainIncrement_difference`；
- `PinnedChains.lean`、`outputRowSpace_le_ker_rowPair` 等接口。

剩余：

- 从 KCF 的严格等价证明最大像 = 右块之和；
- 可观测链与右最小指标、标准块坐标的接合。

因此：

- **06.01.02 不能启动**；
- **06.02.01 最终接口不能完成**；
- **06.03 全部 blocked**。

### 06.02.01 — `partial`

模块级已完成（不依赖 06.01.02）：

- `exists_coeff_at_point_iff_hall`；
- `exists_greatest_tight`；
- `Exceptional.lean` 的商空间独立性 / 坏集覆盖接口。

仍 blocked：

- 接入 06.01.02 的实际评价映射与全局闭包。

## 5. 已踩过的坑 / 注意事项

1. **复数 `F × F` 的 Module 菱形**
   `Complexification F × Complexification F` 同时可被 `Prod.instModule` 与
   `Complexification.instModule` 解释。已用 section-local：

   ```lean
   local instance (priority := 10000) instProdModule : Module ℂ (F × F) :=
     Prod.instModule
   ```

   不要改成 `letI`，也不要改 `ComplexRowPair` abbrev。

2. **`relativeDim` 的行空间 / 行对空间桥**
   已有 `relativeDim_pair_eq_matrix` 与
   `relativeDim_rowSpace_fromRows_le`；后者列索引已泛化到任意 `[Fintype m]`。

3. **有理输入 `22n³L` 不成立**
   清分母引入 `ω·size(H.den·H_A.den)`；已形式化为
   `ratPencil_minor_coeff_den_dvd`。

4. **实 DEC ⇏ 全复谱**
   不要试图证明 `DEC_qMin` 见证给出 `realSpectral040201`；
   已有反例。

5. **主树有并行脏文件**
   当前主树可能残留 06.01.01/06.01.02 的未提交改动；
   提交前 `git status --short`，只 add 本次文件。
   如果 `results.json` 混入了未提交的 06 claims，干净 CI 会报
   “claims ... does not occur”；提交前清理。

6. **push 竞争**
   远程可能被并行会话推进；push 前先看 `git status -sb`，
   必要时 fetch/rebase；push 后 `git ls-remote` 核对。

7. **worktree 缓存**
   子 agent 的 worktree 可只读软链主树的 `.lake/packages`；
   不要写主树 `.lake/build`。

## 6. 建议的下一步

优先级建议：

1. **05.01.02 结论 48 位长**：只剩一个明确缺口，适合先做；
2. **03.01.02 20(4)**：`Φ/β` 接口，独立于 20(3) 输入建模；
3. **04.02.01 定义层迁移**：把 `minFreeRowsℂ`/`qMinℂ` 移到 04.01.01，需先与 ChatGPT 确认最小改动；
4. **00.03.03 Bareiss/Sylvester**：数学量大，适合单独长任务；
5. **06.01.01 主定理**：KCF / 右块，当前最硬，必须等前面稳定后再动。

## 7. 常用检查命令

```bash
cd /home/zsj/WorkSpace/lean4/Minimal-Order-Functional-Observers
python3 scripts/check_docs.py
python3 scripts/lean/check_no_placeholders.py
python3 scripts/lean/check_mapping.py
python3 scripts/lean/check_dependency_closure.py --render lean/docs/DEPENDENCY_AUDIT.md
python3 scripts/check_structure.py
```

CI：

```bash
gh run list -R Zhengshuji/Minimal-Order-Functional-Observers --workflow lean.yml --limit 3 \
  --json headSha,status,conclusion
```

## 8. 交接时的最小自检

- [ ] `git log --oneline -3` 与远程一致；
- [ ] 目标模块 `lake build` 通过；
- [ ] `check_docs.py` 0 errors；
- [ ] `check_no_placeholders.py` 0；
- [ ] `results.json` 的 `claims` 只含真实声明；
- [ ] 没有把 06 的未提交 claims 带进提交；
- [ ] CI 对应 head 为 success。
