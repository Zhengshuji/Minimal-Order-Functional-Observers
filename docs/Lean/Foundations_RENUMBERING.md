# Foundations 编号映射与迁移方案（2026-12-02，按新规范）

> 新规范：`XX.YY.ZZ` = **Section / Subsection / Result**。编号表达**分类归属**，不表达数学依赖。
> 成果组织是树：每个 Result 只有一个归属；数学证明依赖仍是 DAG，只作审计信息。
> 取消“委托关系”：每个 Result 自己完整负责其定义、Claims、证明、边界；公共工具放 `Shared/`。

## 1. 新编号规则（全项目）

| 编号 | 含义 | 对应论文 | 作用 |
|---|---|---|---|
| `XX` | Section | 章节 | 一个阶段性、相对完整的研究进展 |
| `YY` | Subsection | 小节 | 该阶段中的一个研究方面 |
| `ZZ` | Result | 原子成果 | 具体定义、定理、判据或引理 |

- Section / Subsection **稳定**，Result 可持续增加（如 `00.01.03` 直接加入 00.01，不改已有编号）。
- 出现真正不同的研究阶段时才新增 Section。
- 依赖层级不再入编号；`L` 仅作审计信息（`L_proof` 由证明 DAG 计算，`L_app` 由应用链计算）。
- **不再设置“委托”**：其他成果需要某结论时，直接引用其正式声明；公共工具进 `Shared/`。
- 数学依赖仍由 Lean `import` 与审计记录（`Foundations_DEPENDENCY_GRAPH.md`），但不进入组织目录。

## 2. Foundations 的 Section / Subsection 划分

| Section | 主题 | Subsection | 主题 | 含成果 |
|---|---|---|---|---|
| 00 | 原始问题的等价变形与结构刻画 | 00.01 | 压缩空间与秩恒等式 | 00.01.01、00.01.02 |
| 00 | 同上 | 00.02 | 子空间与可实现性 | 00.02.01、00.02.02 |
| 00 | 同上 | 00.03 | 投影与结构界 | 00.03.01、00.03.02 |
| 01 | 阶数判定的基本性质 | 01.01 | 阶数单调性 | 01.01.01 |

## 3. 编号映射

| 旧编号 | 新编号 | 成果 | 原因 |
|---|---|---|---|
| 00.01.01 | 00.01.01 | 秩恒等式 | 不变（Subsection 00.01） |
| 00.01.02 | 00.01.02 | 压缩判据（代数与谱形式） | 不变 |
| 00.02.01 | 00.02.01 | 可达行对与坐标计数 | 不变（Subsection 00.02） |
| 00.02.02 | 00.02.02 | 子空间夹逼与可实现性 | 不变 |
| 00.02.03 | **00.03.01** | 条件的行空间形式 | 归入新的 Subsection 00.03（投影） |
| 00.02.04 | **00.03.02** | 结构界与投影落在 S | 同上 |
| 00.01.03 | **01.01.01** | 阶数单调性 | 独立成 Section 01（阶数判定性质） |

## 4. 目标目录（docs）

```text
docs/成果/
├── Section_00_原始问题等价变形/
│   ├── Subsection_00_01_压缩空间与秩恒等式/
│   │   ├── 00.01.01_秩恒等式.md
│   │   └── 00.01.02_压缩判据（代数与谱形式）.md
│   ├── Subsection_00_02_子空间与可实现性/
│   │   ├── 00.02.01_可达行对与坐标计数.md
│   │   └── 00.02.02_子空间夹逼与可实现性.md
│   └── Subsection_00_03_投影与结构界/
│       ├── 00.03.01_条件的行空间形式.md
│       └── 00.03.02_结构界与投影落在 S.md
└── Section_01_阶数判定基本性质/
    └── Subsection_01_01_阶数单调性/
        └── 01.01.01_阶数单调性.md
```

## 5. 目标目录（Lean）

```text
lean/Q1/Foundations/
├── Section00_EquivalentReformulation/
│   ├── Subsection00_01_Compression/
│   │   ├── R00_01_01_RankIdentity/
│   │   └── R00_01_02_CompressionCriterion/
│   ├── Subsection00_02_Subspaces/
│   │   ├── R00_02_01_AttainablePairs/
│   │   └── R00_02_02_Sandwich/
│   └── Subsection00_03_Projections/
│       ├── R00_03_01_RowSpaceForm/
│       └── R00_03_02_StructureBound/
├── Section01_OrderProperties/
│   └── Subsection01_01_Monotonicity/
│       └── R01_01_01_OrderMonotonicity/
└── Shared/
    └── RowSpace.lean
```

`Shared/` 不占编号、不属任何 Section，不得 import 具体成果。

## 6. 必须先解决的全局冲突

新规则要求 **全项目 Section 编号唯一**。当前 DEC 分支已占用 `01.01.xx`（12 篇）与 `01.02.xx`（2 篇），
MinOrder 占用 `01.03.xx`（5 篇），与新 Section 01（阶数单调性）冲突。

因此 Foundations 的 `01.01.01` 只有在**全项目重排 Section** 后才能落地。提议的全局 Section 映射（需确认）：

| 新 Section | 主题 | 来源（旧编号） | 篇数 |
|---|---|---|---|
| 00 | 原始问题等价变形 | Foundations 00.01、00.02 | 6 |
| 01 | 阶数判定基本性质 | 原 00.01.03 | 1 |
| 02 | 可行性判定与证书 | DEC 01.01.01–09、01.01.11–12 | 11 |
| 03 | 参数化与复杂度 | DEC 01.01.10、01.02.01–02 | 3 |
| 04 | 最小阶与构造 | MinOrder 01.03.01–05 | 5 |
| 05 | 纤维几何与固定行模型 | FibreGeometry 02.01–02.03 | 18 |
| 06 | Kronecker 结构约化 | Kronecker 03.01–03.03 | 9 |

（02 与 03 的切分按“判定/证书”与“参数化复杂度”区分，可调整；DEC 的 12 篇需要进一步分 Subsection。）

## 7. 迁移清单（确认后执行）

1. 文档：按 §4 建 Section/Subsection 目录，移动 7 篇；`索引.md` 改为 Section/Subsection 树，删除“委托”列；
2. Lean：按 §5 建目录，移动 7 个成果文件夹；模块名由 `R00_02_03_RowSpaceForm` 改为 `R03_...`？——
   模块名保留 `R<编号>_<英文名>`，编号变化即模块名变化（如 `R00_03_01_RowSpaceForm`）；
3. 更新全部 import（含 DEC 对 Foundations 的 7 条）、`Q1/Foundations.lean`、`All.lean`；
4. 更新 `results.json`（id/folder）、迁移台账、7 份审计文件、节内链接；
5. 检查器：`check_docs.py` 支持 Section/Subsection 两级目录；`check_mapping.py` 适配新路径；
   `check_dependency_closure.py` 的 registry 用新 id；
6. 全量构建 + CI；先做 `git commit` 的“纯映射”提交，再做内容迁移，避免中间态。

## 8. 待确认

1. 是否采用 §6 的全局 Section 映射（尤其 DEC 拆成 02/03 的方式）？
2. Subsection 命名是否用 §4/§5 的中英文组合？
3. `01.01.01`（阶数单调性）确认放入 Section 01，而不是留在 Section 00？
