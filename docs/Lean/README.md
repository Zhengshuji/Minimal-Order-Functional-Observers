# Lean 使用说明

> **2026-12-02 架构变更**：Lean 与文档统一为 Section / Subsection / Result 三级结构，
> 不再设 Foundations、DEC 等分支；详见 [组织规范.md](组织规范.md)。下面的结构图是迁移前现状，
> 迁移按规范第 12 节进行。

- 迁移台账（每篇文档 → 模块/声明，含未迁说明）：[迁移台账.md](迁移台账.md)
- 迁移与审查原则（旧 Lean 是素材，不是必须保留的资产）：[迁移原则.md](迁移原则.md)
- 成果与 Lean 形式化组织规范：[组织规范.md](组织规范.md)
- 全项目 Section 映射与迁移总表：[Section_MAP.md](Section_MAP.md)
- Foundations 依赖审计：[Foundations_DEPENDENCY_GRAPH.md](Foundations_DEPENDENCY_GRAPH.md)；编号审计：[Foundations_RENUMBERING.md](Foundations_RENUMBERING.md)

- 成果依赖与覆盖审计（自动生成，含缺口）：[DEPENDENCY_AUDIT.md](DEPENDENCY_AUDIT.md)
- 形式化审计模板（文档命题 ↔ Lean 声明逐条核对）：[审计模板.md](审计模板.md)

## 结构

迁移目标（2026-12-02 起，见 [组织规范.md](组织规范.md)）：

```text
lean/Q1/
├── All.lean
├── Tools/
│   ├── RowSpace.lean
│   └── Complexification.lean
├── Section00_EquivalentReformulation/
│   ├── Main.lean
│   ├── Subsection01_Compression/
│   │   ├── Main.lean
│   │   ├── R00_01_01_RankIdentity/
│   │   └── R00_01_02_CompressionCriterion/
│   ├── Subsection02_Subspaces/
│   │   ├── Main.lean
│   │   ├── R00_02_01_AttainablePairs/
│   │   └── R00_02_02_Sandwich/
│   └── Subsection03_Projections/
│       ├── Main.lean
│       ├── R00_03_01_RowSpaceForm/
│       └── R00_03_02_StructureBound/
├── Section01_OrderProperties/
│   └── Subsection01_Monotonicity/
│       └── R01_01_01_OrderMonotonicity/
├── Section02_FeasibilityCertificates/
│   └── Subsection01_RankConsistency/
│       ├── Main.lean
│       └── R02_01_01_RankConsistency/
└── （Section02 其余 + Section03–06 待迁移）
```

迁移期仍保留 `Q1/DEC/`、`Q1/MinOrder/`、`Q1/FibreGeometry/`、`Q1/Kronecker/` 与各自入口文件；
`Q1/Foundations/` 已随 01.01.01、02.01.01 迁出而删除。

## 常用命令

```bash
cd lean
lake build Q1.Foundations     # 构建一个分支
lake build Q1.All             # 整合构建
```

## 新增一条成果

1. 在 `docs/成果/<Branch>/` 放成果文档（编号与八节格式由 `scripts/check_docs.py` 检查）。
2. 在 `lean/Q1/<Branch>/R<编号>_<Name>/` 建 `Main.lean`（必要时加 `Auxiliary.lean` 等）。
3. 在 `lean/Q1/<Branch>.lean` 里 import 该成果的 `Main`。
4. 在成果文档第 7 节记录：模块、声明名、假设、覆盖范围、是否还有未形式化部分。
5. 按真实依赖 import 前置成果，不为目录顺序制造依赖。

## 检查

```bash
python scripts/lean/check_import_graph.py --self-test   # 分支入口不得越界、不得 import Q1.All
python scripts/lean/check_no_placeholders.py            # 正式区不得有 sorry/admit/axiom
python scripts/lean/check_dependency_closure.py --self-test   # 依赖闭合：complete 不得依赖 partial；partial 必须写缺口
python scripts/lean/check_mapping.py                   # 文档第 7 节引用的 Q1 模块必须存在
```

CI 另跑 `lake build Q1.Foundations Q1.All`。

## 形式化状态

状态记在**对应成果文档的第 7 节**，不另建状态表。未完成的证明：保留已完成部分，不写 `sorry`/`axiom`，在文档中标"部分形式化"。

## 跨分支依赖（已由 check_import_graph.py 强制）

`Foundations → DEC → MinOrder`；`Foundations → FibreGeometry`；`Foundations → Kronecker`。`MinOrder` 与 `Kronecker` 之间没有边。该 DAG 已由 `scripts/lean/check_import_graph.py` 强制执行（含 `--self-test`）。

    R01_01_10_CoefficientSize/
      BareissBase.lean
      Claim15Arithmetic.lean
      GramBitLength.lean
      Main.lean
