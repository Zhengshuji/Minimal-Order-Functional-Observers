# TODO_LEAN：06.03.04 原始阶数范围的 DEC、OPT、FIND

- 状态：**partial**
- 未完成：
  1. 构造 `SlotLifter` 的**可计算** `lifter`：把 DP/traceback 的次数列变成矩阵见证（接口与扫描规格已完成，`classicalSlotLifter` 只证明接口非空）；
  2. 位成本与 FIND 输出位长；
  3. 独立变体的实际可达维数表。
- 为什么没有完成：`scanSolver`、`SlotLifter`、`slotScanSolver_spec` 已完成，`classicalSlotLifter` 也证明接口非空；但 06.02.03 的 `traceback` 只返回次数列，06.03.02 的补基存在性用 `choose` 不返回矩阵，因此还没有**可计算**的提升器。若强行用 `classicalSlotLifter`，得到的是非计算 FIND，不是可执行算法。要完成可计算 FIND，需要 06.02.03 返回矩阵数据，或给出构造性补基。
- **FIND 是文档要求，不能降级为只做 DEC/扫描。** 若 06.02.03 只能给 `∃ M`，那是 Lean 侧缺少“返回矩阵”的 traceback/补基，需要补强 06.02.03 或 06.03.02，而不是修改 FIND 目标。
- 需要的帮助（Lean 框架/方法）：
  - 提供可计算的搜索/DP 回溯接口（`Option`/`List` 计算 + 正确性规格），替换经典选择；
  - 提供位成本接口（同 06.03.03）；
  - 需要实际可达维数表；不接受“给定表”的条件版作为最终结果。
- 验收：`lake build ...R06_03_04...Main` 通过；可执行求解器与成本声明有 `#print axioms`；文档 §3.2 与 registry 同步。

## 对现有问题的回复

先做显式表与可计算提升器参数化的求解器：在已证截回上界内按升序扫描阶数，对每个候选用该约定的秩守卫过滤；命中后恢复次数列，调用返回矩阵数据及正确性证明的提升器。若合法路径只给 `∃ M`，则 FIND 的 Lean 实现仍缺（需补强 06.02.03/06.03.02，不能改 FIND 目标）。用扫描前缀均失败证明返回阶最小，用截回定理证明扫描结束返回 `none` 当且仅当无解。将独立行与可冗余行两种维数表分别实例化，最后对读取输入、扫描、回溯、提升及输出计费。保留 `unboundedSlotSolver_spec` 作为结果对照。

## 详细问题与期望帮助

**问题。** `scanSolver`、`SlotLifter`、`slotScanSolver_spec`、`classicalSlotLifter`、`classicalSlotScan_spec` 已完成。但这些仍不是可执行 FIND：`classicalSlotLifter` 用 `Classical.choice`；06.02.03 的 `traceback` 只返回次数列，06.03.02 的补基存在性用 `choose` 不返回矩阵。因此 `FIND` 的 Lean 实现缺一个“把 DP 次数列变成实际矩阵”的可计算 lifter。

**期望帮助。** 需要：
1. 06.02.03 的 `traceback` 返回 `R`（矩阵）及正确性证明，或 06.03.02 给出构造性补基并返回矩阵；
2. 一个可计算 `SlotLifter`：对每个 `q`，从候选次数列/秩守卫得到 `Option (Matrix ...)`，并证明 `none ↔ ¬DEC`、`some R → DEC ∧ SlotGood`；
3. 读取输入、扫描、回溯、提升、输出矩阵的位成本。

**明确要求。** FIND 是成果文档的要求，不能降级为只做 DEC/扫描；若现有接口只给 `∃ M`，应补强 06.02.03/06.03.02，而不是修改 FIND 目标。

**已完成（候选列表版 lifter）。** 用非依赖 SlotCandidate + 递归 listLifterAux 构造了可计算 SlotLifter：
- candidateAt 从固定 N 行矩阵取 
ows 行；
- listLifterAux 按列表顺序找第一个 
ows = r 的候选；
- listLifterAux_spec 证明 
one 时列表无该行数、some 时给出命中候选；
- listSlotLifter 在给定 sound/complete 时满足 SlotLifter 的 correct。

剩余：从 DP/traceback 实际生成这份穷尽候选列表，并证明 sound/complete；以及位成本。

## 针对详细问题的解答

`SlotLifter` 已改为按**新增行数** `r` 索引：`lifter : ∀ r, Option (Matrix (Fin r) (Fin n) K)`，`correct` 对所有 `r` 要求 `none → ¬DEC … r`。这样 `r=0` 是合法的“零新增行”情形，`q<r₀` 的 `q-r₀=0` 减法边界不再出现；总阶由调用方以 `q=r₀+r` 恢复。若已取得有理目标行空间的显式生成元，`scanRationalCoordinateRows_two_batches input extra` 给出保留前缀的独立行扫描及 span 规格，可据实际扫描结果取新增行；需另外证明原始规定行得到保留、行数足够及冗余行补零合法。此步骤仍依赖由次数列生成有理列组和提升前像的算法；只实现补基不能独立完成 FIND。

**附加尝试（未通过）。** 给 `slotScanSolver` 加 lifter 级规格
`none → ∀ r≤N, lifter r = none` / `some x → lifter x.1 = some x.2` 时，
`simpa [slotScanSolver]` 与 `convert` 都无法把 `slotScanSolver L N` 的 `match` motive
与 `scanSolver L.lifter N` 的规格统一（打印出的类型相同，但仍报 type mismatch）。
`slotScanSolver_spec` 已有 DEC/SlotGood 版；lifter 级规格暂缺。

**补充。** 把 slotScanSolver 从 def 改成 bbrev 后，simpa 仍报同一 type mismatch；问题不在 reducibility，而在 match motive 的依赖消除。
