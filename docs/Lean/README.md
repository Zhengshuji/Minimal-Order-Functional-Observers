# Lean 使用说明

> **2026-12-02 架构变更**：Lean 与文档统一为 Section / Subsection / Result 三级结构，
> 不再设 Foundations、DEC 等分支；详见 [组织规范.md](组织规范.md)。下面的结构图是迁移前现状，
> 迁移按规范第 12 节进行。

- 迁移台账（每篇文档 → 模块/声明，含未迁说明）：[迁移台账.md](迁移台账.md)
- 迁移与审查原则（旧 Lean 是素材，不是必须保留的资产）：[迁移原则.md](迁移原则.md)
- 成果与 Lean 形式化组织规范：[组织规范.md](组织规范.md)
- Foundations 依赖审计：[Foundations_DEPENDENCY_GRAPH.md](Foundations_DEPENDENCY_GRAPH.md)；编号审计：[Foundations_RENUMBERING.md](Foundations_RENUMBERING.md)

- 成果依赖与覆盖审计（自动生成，含缺口）：[DEPENDENCY_AUDIT.md](DEPENDENCY_AUDIT.md)
- 形式化审计模板（文档命题 ↔ Lean 声明逐条核对）：[审计模板.md](审计模板.md)

## 结构

```
lean/Q1/
  Foundations.lean                 # 分支构建入口：import 本分支各成果 Main
  Foundations/
    R00_01_01_RankIdentity/
      Auxiliary.lean
      Main.lean                    # 一条成果的正式结论入口
    R00_01_02_CompressionCriterion/
      Definitions.lean
      RowSpace.lean
      Auxiliary.lean
      Algebraic.lean
      Spectral.lean
      Main.lean
    R00_01_03_Monotonicity/
      Definitions.lean
      Auxiliary.lean
      Main.lean
    R00_02_01_AttainablePairs/
      Auxiliary.lean
      Main.lean
    R00_02_02_Sandwich/
      Auxiliary.lean
      Sandwich.lean                # Claim 1–2
      Main.lean                    # [Main Theorem]
    R00_02_03_RowSpaceForm/
      Auxiliary.lean
      Main.lean                    # [Main Theorem]
    R00_02_04_StructureBound/
      Auxiliary.lean
      Bound.lean                   # Claim 1–2
      Projection.lean              # Claim 3
      Main.lean                    # [Main Theorem]
  DEC.lean                         # DEC 分支入口
  DEC/
    R01_01_01_RankConsistency/
      Auxiliary.lean
      MinorFamilyBridge.lean
      Claim8_SumSquares.lean
      Claim8_Disjunction.lean
      Claim8_ElemSymm.lean
      Main.lean
    R01_01_02_BezoutBound/
      BezoutDeg.lean
      HyperplaneAvoid.lean
      BezoutFamily.lean
      BezoutReal.lean
      Main.lean
    R01_01_03_RationalBasis/
      BitLen.lean
      BitLenAdd.lean
      InputLen.lean
      Claim12.lean
      RationalBasis.lean
      Main.lean
    R01_01_04_WindowMatrix/
      Auxiliary.lean
      Main.lean
    R01_01_06_ZeroFreeRows/
      BasisExtraction.lean
      MinorRank.lean
      DegreeBounds.lean
      LeftInverseAdjugate.lean
      LeftInverse.lean
      LeftInverseCoefficient.lean
      Claim16.lean
      Claim16Gcd.lean
      Main.lean
    R01_01_12_FixedOrder/
      ChartCount.lean
      Main.lean
    R01_01_08_ExactDecision/
      Definitions.lean
      SolveCriterion.lean
      RatDescent.lean
      BezoutBounded.lean
      Prop4.lean
    R01_01_07_GramCertificate/
      GramSystem.lean
      SpectralMinor.lean
      Complexify.lean
      Claim11_Window.lean
      Claim11_MinorsGram.lean
      Main.lean
    R01_01_09_GramKernel/
      CauchyBinet.lean
      Auxiliary.lean
      Kernel.lean
      Degree.lean
      GramCoefficients.lean
      GramCompression.lean
      RealSquare.lean
      Main.lean
  FibreGeometry.lean               # FibreGeometry 分支入口
  FibreGeometry/
    R02_01_01_FreeRowFibre/
      Fibre.lean
      Main.lean
    R02_01_02_Criterion/
      FamilyGcd.lean
      GcdRoot.lean
      MinorEval.lean
      RankMinor.lean
      Criterion.lean
      Necessity.lean
      Gauss.lean
      CriterionNecessity.lean
      Specialize.lean
      Main.lean
    R02_03_01_FixedRowFibre/
      FixedRow.lean
      FixedRowFibre.lean
      FixedRowFibreDim.lean
      Main.lean
  Kronecker.lean                   # Kronecker 分支入口
  Kronecker/
    R03_02_01_ColumnSelection/
      PinnedTightSets.lean
      Main.lean
    R03_02_02_PrefixCriterion/
      PinnedPrefix.lean
      PinnedPrefixColumns.lean
      Main.lean
    R03_03_01_RowSlotOrder/
      PinnedRankSurplus.lean
      PinnedOrder.lean
      Main.lean
  All.lean                         # 整合入口：只 import 各分支入口
```

- 一条成果一个文件夹，文件夹名 `R` + 编号（点改下划线）+ 英文短名。Lean 模块名不能含数字开头、点或中文，所以不能直接用文档名；对应关系写在成果文档第 7 节。
- 分支入口只 import 本分支成果，不写证明；不另设分支 `Main.lean`，也不设 `Core`/`Models`/`API`。
- 通用引理放在首次需要它的成果文件夹（如 `Auxiliary.lean`），后来者直接 import 该文件夹。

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
