# Section 02.05 剩余 Lean 缺口

本文件记录 02.05 规范工具与复杂度形式化中，当前实现与成果文档目标之间的真实缺口。
完成状态以 `Plan.md`、`Section02.md` 和实际 `lake build` / `check_web` 为准。

## 已完成且可复用的基础

- `Q1.Complexity.Rational.Proofs.BitLength`：有理数位长乘法/加法估计；
- `Q1.Complexity.Rational.Proofs.Bounds`：`bits ≤ 2mn Bits`、矩阵乘法/加法/转置/拼接/
  逐行清分母的 `Bits` 界、Hadamard 行列式界；
- 九个规范工具的 Lean 接口与多数组件的正确性引理：行基、核基、和/交空间基、
  秩分解、广义逆、线性方程解；
- 广义逆的完整存在性与 `M G M = M` 规范性质已闭合；
- 02.05.02 `SystemData` 的定义层已建立并接入蓝图。

## 02.05.01 §3.1 工具接口

- `basisExtension`：已用 Mathlib `Basis.sumExtend` 完成存在性证明
  `exists_basisExtension` 与完整规范性质 `basisExtension_spec`（可逆且前 r 行等于 R），
  并已接入 §3.1 的 `rational.basisExtensionSpec` 节点；其输出位长/位操作代价界仍待补。
- `quotientBasis`：已用 `W` 内的 `Submodule.exists_isCompl` 补空间及映射到环境空间
  的子模基完成 `exists_quotientBasis` 与 `quotientBasis_spec`，并接入
  `rational.quotientBasisSpec` 节点；其输出位长/位操作代价界仍待补。
- `rowBasis` 已改为从原矩阵的行向量中选择行空间基，并已证明
  `BitsMatrix_rowBasis_le` 与 `bitsMatrix_rowBasis_le`，因此其位长界已经闭合。
- `kernelBasis` 仍由 `Module.finBasis` 任意选择；尚未证明输出的 `Bits`/`bits`
  受输入位长控制，不能直接推出 §3.5 的核基位长界。后续应实现从子式/清分母
  构造中选取的核基，或证明 Hadamard 高度界对应的候选集非空并定义最小位长选择。
- `innerInverse` 已有存在性；但其输出位长界仍依赖上述规范选择，不能由当前任意
  `Classical.choose` 直接得到。

## 02.05.01 §3.4 Bareiss

需要完整的一般 `N×N` Bareiss 消元表、行列置换/矩形矩阵/秩亏停止规则，以及：

1. 一般 Sylvester/Desnanot–Jacobi 恒等式；
2. 每一步除法的精确性；
3. 表中元素为原矩阵带符号子式的归纳证明；
4. 用 Hadamard 界和子式位长推出的统一 `H(s,t,B)` 上界。

旧归档 `Q1/archieve/Section03_ParametricComplexity/.../BareissBase.lean` 只覆盖
2×2、3×3 及第一步精确除法，且注释明确说明一般 bordered-minor 归纳未证明，
因此不能直接作为 §3.4 的完成证据。
已将该代数核心迁移到 `Q1.Complexity.Rational.Proofs.BareissBase`：
`bMinor`、`bMinor2`、`bMinor3`、`bStepNum`、`bStep`、第一步的 Sylvester
恒等式与 2×2/3×3 精确除法均已在新命名空间编译通过。一般 N×N 归纳、
行列置换/矩形/秩亏规则和高度界仍是缺口。
另已迁移并证明子式高度界 `Q1.Complexity.Rational.Proofs.BareissBounds`：
Leibniz 行列式界、整数行列式位长界、子式的
`ω*b + bitsInt(ω!)` 界及其统一阶数形式 `N*b + N*N.size + 1`。

## 02.05.01 §3.5–§3.6

- 尚未定义 02.05 的“位操作代价”谓词/模型以及“存在只依赖输入规模的多项式 P”
  的统一接口；
- 九个工具的 `Bits`、`bits` 和位操作代价界尚未逐项陈述与证明；
- `RowBasis` 的 `Bits`/`bits` 界已由 `BitsMatrix_rowBasis_le`、
  `bitsMatrix_rowBasis_le` 证明并接入 §3.5 蓝图；其余工具与位操作代价模型仍待补。
- `SumBasis` 的 `Bits`/`bits` 界已由 `BitsMatrix_sumBasis_le`、
  `bitsMatrix_sumBasis_le` 证明并接入 §3.5 蓝图。
- §3.4 的子式统一高度界 `bitsInt_bMinor_le_size` 已作为 §3.4 的部分节点接入蓝图；
  但这只覆盖子式高度估计，一般 Bareiss 精确除法归纳尚未完成。
- §3.6 的统一多项式界需在 §3.5 各项参数依赖闭合后汇总；
- 当前已证明的 `Bits` 运算界只能作为这些证明的局部输入，不能冒充 §3.5 完成。

## 02.05.02

- §3.1 定义层已进入蓝图；
- §3.2 观测幂 `O` 的位长多项式界依赖迭代矩阵乘法界的组合，尚待证明；
- §3.3 系统结构数据逐项界依赖 §3.4–§3.5 的规范工具高度界；
- §3.4 统一预处理界依赖 §3.3；
- §3.5 的 `W₀ ⊆ W_max ↔ row L₀ ⊆ O` 需利用观测块、核基、行基以及
  `M_pair` 的行空间语义完成，并需给出判定复杂度。

## 02.05.03–02.05.05

- 矩阵路径与子空间路径的候选数据接口、恢复构造与位长界尚未实现；
- 02.05.04 §3.1 已建立 `Q1.Complexity.Rational.Subspace.Definitions` 的
  `subspaceBits`（子空间行基位长）并接入蓝图；§3.2 起的包含检验、商基和恢复
  复杂度尚未实现；
- 判定归约与条件复杂度传递、最小阶候选传递尚未实现；
- 这些文档的陈述已经存在；Lean 层的定义/证明需要先完成 02.05.01 的规范工具
  高度界与 02.05.02 的系统结构界。

## 建议的闭合顺序

1. 为 §3.1 的规范工具建立带位长界的规范候选选择与正确性陈述；
2. 完成 §3.4 的一般 Bareiss 归纳及高度界；
3. 用 §3.4 高度界证明 §3.5 各工具界并汇总 §3.6；
4. 完成 02.05.02 的观测迭代和结构数据界；
5. 按 02.05.03 → 02.05.04 → 02.05.05 实现构造、恢复和归约；
6. 补齐蓝图正文、审计、网页并运行全部验收命令。

## 外部现成 Lean 项目调研（2026-12-25）

- cslib-frontier PR #4478（已并入 main，2026-11-11）：
  `CslibFrontier/Foundations/LinearAlgebra/Matrix/Bareiss.lean` 已证明一般
  Sylvester–Bareiss 主元恒等式、精确整除/`Int.ediv`、子式高度界、RREF、行/核基与线性求解；
  `CslibFrontier/Algorithms/LinearAlgebra/BareissElimination.lean` 已实现
  `rationalElim`、`ratRref`、`ratRank`、`ratRowBasis`、`ratKernelBasis`、`ratSolve`
  并给出 `rationalElim_entry_bounds`、`ratSolve_entry_bounds`；
  `CslibFrontier/Computability/PolyTime/LinearAlgebra/RationalElimination.lean` 证明
  `ComputableInPolyTime`。当前 main 的 lean-toolchain 为 `v4.38.0-rc2`；本项目已升级到
  同一 `v4.38.0-rc2` 且 Mathlib rev 与其 pin 相同。但多项式时间是图灵机模型，不是文档的
  位操作计数模型；仍需成本模型与 API 适配后再比较。
- hex 系列（leanprover/hex-bareiss、hex-bareiss-theory、hex-row-reduce、
  hex-row-reduce-theory）：已验证一般 Bareiss determinant 与精确商、RREF/rank/row span/
  nullspace/inverse/solve 对 Mathlib 的对应关系；当前发布镜像 lean-toolchain 为
  `v4.37.0`，主要覆盖正确性而非位复杂度。
- 本地 Mathlib 已有 `Mathlib/Tactic/Echelon`（`bareissDecomp`、`certifyDecomposition`），
  针对具体矩阵字面量的证书式消元；不是一般有理矩阵算法/位复杂度的完整定理库。
- arXiv:2607.22524 / `JJYYY-JJY/lean-normal-forms` 是 Lean 4 中 Kannan–Bachem SNF
  的算术位复杂度形式化，可作为 §3.5–3.6 的代价模型与多项式包络写法参考，不是本项目对象。
- 未发现直接覆盖 02.05.02–05 功能观测器系统数据/恢复/归约的公开 Lean 项目；
  这些部分仍需在复用上述通用线性代数库后完成项目特定适配。
