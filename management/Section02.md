# Section 02 · 形式化计划（按理论体系模块化）

[Section 02 数学蓝图](../blueprint-my/Section02.md) · [实施总览](Plan.md) · [工作台](Workbench.md)

## 当前进度

Section 01 的 9 篇成果已全部通过 `check_web.py --chapter 01`，共 49 个正文条目、
136 个网页节点（63 个含证明节点）。

Section 02 的 14 篇成果中，`02.01.01–02.04.02` 共 9 篇已完成迁移、证明和网页接入；
当前 `section02` 分组为 **104 个蓝图注解、64 个定理对**，完整 `lake build Q1` 为
0 error、0 sorry，`foundations.py --check` 通过。Section 02 余下 02.05 正在补齐：

- `02.05.01`：
  - §3.1 九个规范工具的 Lean 接口与定义节点已接入蓝图；
  - §3.2 有理矩阵位长界（`bits`/`Bits` 换算、乘法、加法、转置、拼接、逐行清分母）
    与 §3.3 Hadamard 行列式界已证明；
  - 行基、核基、和/交空间基、秩分解、广义逆与线性方程工具的基础正确性引理已证明；
  - `basisExtension` 的存在性与规范性质已证明并接入蓝图
    （`exists_basisExtension`、`basisExtension_spec`、`rational.basisExtensionSpec`）。
  - `quotientBasis` 的存在性与规范性质已证明并接入蓝图
    （`exists_quotientBasis`、`quotientBasis_spec`、`rational.quotientBasisSpec`）。
  - `rowBasis_linearIndependent` 与 `kernelBasis_linearIndependent` 已接入
    `rational.rowBasisIndependent`、`rational.kernelBasisIndependent` 节点：
    行基的各行、核基的各列均线性无关，补足“基”的独立性要求。
  - **尚未完成**：一般 Bareiss 精确消元界
    （§3.4）；九个工具的位长、位操作代价界（§3.5）与统一多项式界（§3.6）。
  - §3.4 已迁移旧归档的 Bareiss 代数核心到 `Q1.Complexity.Rational.Proofs.BareissBase`：
    子式、Bareiss 步、2×2/3×3、第一步 Sylvester 恒等式与精确除法已编译；一般
    N×N 归纳、行列置换/矩形/秩亏规则与高度界仍待完成。另在
    `Q1.Complexity.Rational.Proofs.BareissBounds` 中证明 Leibniz 行列式界、
    整数行列式位长界，以及子式 `ω*b + bitsInt(ω!)` 与统一阶数形式的位长界；
    子式统一高度界已作为 §3.4 的部分节点 `bareiss.minorBits` 接入蓝图。
  - `rowBasis` 已改为从原矩阵行向量中选择行空间基，并证明
    `BitsMatrix_rowBasis_le`、`bitsMatrix_rowBasis_le`，位长界已闭合，并已作为
    §3.5 的 `RowBasis` 部分接入蓝图；`SumBasis` 的
    `BitsMatrix_sumBasis_le`、`bitsMatrix_sumBasis_le` 也已证明并接入。
    §3.5 的其余工具与位操作代价仍未完成。
  - `kernelBasis` 仍由任意有限基选择，输出高度界尚未证明；不能把其余接口节点
    误读为 §3.5 的位长结论。
- `02.05.02`：§3.1 的 `SystemData` 定义与节点已接入；§3.2–§3.5 的观测幂界、
  逐项结构数据界、统一预处理界与 `W₀` 检验尚未完成。
- `02.05.03–02.05.05`：陈述已在成果文档中，Lean 定义、证明和节点尚未实现。

具体缺口、依赖与建议闭合顺序见 [TODO_LEAN_02.05](TODO_LEAN_02.05.md)。
网页检查当前为 14 个待解决项：02.05.01 §3.6，02.05.02 §3.2–§3.5 与
02.05.03–05 的未实现节点；02.01–02.04 无网页覆盖错误。

## 组织形式：按理论建包，不按成果拆碎

不再为每篇成果新建一套 `Definitions / Statements / Proofs / Internal / Main`。
每个理论包只有公共约定、公共定义/规格和按数学主题拆分的证明模块：

```text
Q1/
  LinearAlgebra/
    RowSpace/Sandwich.lean          # 通用夹逼与维数反演（来自归档，先统一移植）
    RowPair/Bridge.lean             # 行对乘积空间与 rowSpace 的桥接（只有确实需要时）
  Observer/
    Compression/                    # 02.02 已落地，矩阵路径压缩
    Subspace/                       # 02.03 三篇共用一个理论包
      Definitions.lean
      Statements.lean
      Proofs/Quotient.lean          # 02.03.01
      Proofs/Bounds.lean            # 02.03.02
      Proofs/MaxFeasible.lean       # 02.03.03
      Main.lean
    MinimalOrder/                   # 02.04 两篇共用
      Definitions.lean
      Statements.lean
      Proofs/Threshold.lean
      Proofs/SpectralTightness.lean
      Main.lean
    Rational/                       # 02.05 的观测矩阵、位长和恢复
      ...
  Complexity/
    Rational/                       # 有理矩阵、Bareiss、Hadamard 的通用工具
```

规则：

1. **通用数学只放一份。** 行空间夹逼（Sandwich）、商空间维数、行对空间桥接等先进入
   `Q1/LinearAlgebra/`，观察器理论包只调用，不再复制局部版本。
2. **同一 subsection 共用一个理论包。** `02.03.01–03` 共享 `Observer.Subspace` 的定义与
   规格；证明文件按数学命题分组（Quotient / Bounds / MaxFeasible），不按成果号机械切目录。
3. **定义/命题/证明仍分开。** `Definitions` 只放对象与记号，`Statements` 只放 `_statement`，
   证明在 `Proofs/`，`Main` 汇总；每个带证明节点仍有独立 `Prop`、LeanArchitect 注解与审计。
4. **不改变数学责任。** 现有成果文档的 Statement 是验收对象；为了模块化而做的只是依赖
   分层、共享引理与命名整理。若需要比原文更强的辅助引理，单独放在通用层并标明。
5. **优先复制归档再改路径。** `Q1/archieve/` 只读参考；复制到新包后改命名空间、导入和
   记号，禁止导入旧 `Q1.Tools`、`Q1.Section*`、`Q1.archieve`。
6. **公共库优先于重复证明。** 仓内已有 `Q1.LinearAlgebra.RowCore`、`RowSpace.Selection`、
   `RowSpace.Actions`、`Observer.Compression`、`ControlTheory.Observability` 等；Mathlib
   已有子空间维数、商空间、线性无关、有限维基、`Rat`/`Int`/`Nat` 基础工具时直接调用。

## 已有 Lean 借鉴清单（本轮先查再写）

| 用途 | 已有内容 | 处理 |
|---|---|---|
| 通用夹逼 / 可实现性 | 归档 `Tools/.../Sandwich/{Auxiliary,Sandwich,RankConverse,Main}.lean` | 复制核心到 `Q1/LinearAlgebra/RowSpace/Sandwich.lean`，去掉旧的 `rowSpace` 依赖 |
| 02.03.01 商空间与自由行 | 归档 `R02_03_01/.../{Definitions,Statements,Proofs,Internal}` | 结论直接借鉴；按新 `RowPair` 的乘积坐标简化，不再搬旧 `splitEquiv` 兼容层若能避免 |
| 02.03.02 结构界 | 归档 `R02_03_02/.../{Statements,Proofs/Bounds}` | 依赖 02.03.01 与已有投影/目标空间定义，仅重写接口 |
| 02.03.03 最大可行空间 | 归档 `R02_03_03/...`；当前 `Q1/ControlTheory/Observability` 已有 `obsStage`、`observableRowSpace`、不动性与生成元定理 | 用当前可观测滤过接口替换旧 `Observable` 工具；旧 `Sandwich` 只作证明参照 |
| 02.04.01 最小阶阈值 | 归档 `R02_04_01/...`；当前 `Q1/Observer/Existence`、`Q1/Observer/Optimization` 已有可行性/最小阶接口 | 先核对旧 Statement 与当前 `qMin`/`Feasible` 接口，能复用就不重建 |
| 02.04.02 谱下界与紧性 | 归档 `R02_04_02/...`；当前 `Q1/Observer/Model/Proofs/ComplexRank` 与 `Q1/Observer/Model/Internal/RowSpace` 的复化工具 | 复化/单射谱部分优先复用之；核验旧证明中的实-复桥 |
| 02.05.01 有理线性代数 | 归档 `RationalTools`、`Complexity` 有理工具、`Tools/RationalBitLen.lean` | 通用位长工具放 `Q1/Complexity/Rational`，先审旧 Statement 的范围和边界 |
| 02.05.02 系统结构数据 | 归档 `R02_05_02` 与 `R02_05_01` | 依赖 02.05.01；只保留系统数据自己的定义和复杂度定理 |
| 02.05.03 矩阵恢复复杂度 | 归档无对应完整实现 | 从文档 §3 写 Statements，复用 `Observer.Compression` 和位长工具 |
| 02.05.04 子空间恢复复杂度 | 归档只有 `Definitions.lean` | 新建 Statements 与证明，复用 `Observer.Subspace`、位长工具 |
| 02.05.05 归约与复杂度传递 | 归档无对应实现 | 从文档 §3 写 Statements；与 02.05.03/04、现有 `Observer.Reductions` 对齐 |

## 实施批次与验收

### 批次 A：02.03 子空间理论包

1. 先移植并编译 `Q1/LinearAlgebra/RowSpace/Sandwich.lean`；用现有行空间基本引理
   替换旧 Tools 导入，确保它是通用定理而不是只服务单篇成果的包装。
2. 在 `Q1/Observer/Subspace/Definitions.lean` 放 `fixedRowPairSpace`、`targetPairSpace`、
   `relativeDimension`、`SubspaceRealization`、`FeasibleSubspace` 等共同定义；
   `Statements.lean` 只写 3 篇的独立 `_statement`。
3. 依次完成 `Proofs/Quotient.lean`（02.03.01）、`Proofs/Bounds.lean`（02.03.02）、
   `Proofs/MaxFeasible.lean`（02.03.03）。先编译定义和规格，再证明，再补审计和网页。
4. 03.03 中涉及可观测滤过的结论优先引用当前 `Q1/ControlTheory/Observability` 的
   `obsStage` / `observableRowSpace`，只有缺口才新增通用引理。

### 批次 B：02.04 最小阶理论包

将两篇放到 `Q1/Observer/MinimalOrder`，共用阈值、结构上界与谱紧性的定义。
先对照当前 `Observer.Optimization`/`Observer.Existence` 接口，避免重复定义 `qMin`/`OPT`。
复化部分优先用已有 `Observer.Model.Proofs.ComplexRank`；不足的桥接引理集中在
`Q1/LinearAlgebra/`，不在两篇中各写一份。

### 批次 C：02.05 有理/位复杂度理论包

先做通用 `Q1/Complexity/Rational`：位长定义、Hadamard/Bareiss 等通用界；
再做 `Q1/Observer/Rational` 的系统结构数据、矩阵恢复、子空间恢复与归约。
03/04/05 三篇的 Statements 先写齐、统一 `_statement`，随后按依赖顺序补证明。
这里可以大量复用 Mathlib 的 `Rat`/`Int`/`Nat` 与线性代数，不复制 Mathlib 已有结果。

## 每批验收入口

在 Windows 根目录：

```sh
python scripts/lean/workbench.py check --target Q1            # 快速编译全部当前库
python scripts/lean/foundations.py --group section02 --check    # 阅读页/审计是否最新
python scripts/lean/check_web.py --chapter 02                   # 全部 14 篇完成后再全量通过
```

需要更新阅读页时运行 `python scripts/lean/foundations.py --group section02`；
需要网页时运行 `python scripts/lean/workbench.py web`；
需要完整隔离验收时，在 WSL 中运行
`python3 scripts/lean/check_section01_layout.py --group section02 --build`。
验收通过后再同步 WSL 副本；Windows 工作树始终是源码权威。

## 当前最优先事项

1. 迁移 `Q1/LinearAlgebra/RowSpace/Sandwich.lean`（本轮先做）。
2. 建立 `Q1/Observer/Subspace` 并完成 02.03.01。
3. 视依赖情况推进 02.03.02、02.03.03；不要先跳到需要更多新工具的 02.05。
