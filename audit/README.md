# Lean 审计目录（PR-0 / PR-1）

本目录只做**审计与登记**，不含 Lean 源码，也不修改旧仓库。流程按"先盘点、再建映射、再判缺口"的顺序；迁移（PR-2 起）在审计通过后才开始。

## 文件

| 文件 | 性质 | 内容 |
|---|---|---|
| `BASELINE.md` | 手写 | 输入版本（三个 commit）、方法、统计、已知局限 |
| `LEAN_FILE_INVENTORY.csv` | **生成** | 每个 Lean 文件一行：模块名、路径、行数、声明数、import 数、sorry 计数、import 列表 |
| `LEAN_DECLARATION_INDEX.csv` | **生成** | 每个声明一行：文件、行号、种类、名字、命名空间、类型片段 |
| `LEAN_IMPORT_GRAPH.md` | **生成** | 本树内部 import 图：入度最高的模块、环检测 |
| `00.01.01_CLAIM_AUDIT.md` | 手写 | 00.01.01 的 C1–C7 逐条数学审计（覆盖/部分/未覆盖） |
| `00.01.01_LEAN_MAPPING.md` | 手写 | C1–C7 ↔ Lean 声明、依赖闭包、复核命令 |
| `DUPLICATE_CANDIDATES.md` | 手写 | D1–D5 重复/推广/表示/层次分类与处理顺序 |
| `FORMALIZATION_GAPS.md` | 手写 | G1–G11 缺口：纸面状态、现有 Lean、缺什么、建议弱版本 |

CSV 与图由 `scripts/lean_audit.py` 生成，**不要手改**；重跑命令见 `BASELINE.md`。

## 本轮结论（一句话）

旧 Lean 树没有 `sorry`/`admit`/`axiom`（0/0/0），但 `00.01.01` 的 Claim 2 在旧 `CLAIMS.md` 里登记的是**同域**版本 `DEC_iff_compressed`；论文的"实设计 + 复谱"需要 `exists_kernel_basis_matrix` → `range_mulVecLin_eq_ker_map_complex` → `DEC_complex_iff_compressed` 三步组合，而这条链**没有被打包、也没有被登记**。因此 C4 判为"部分"。

## 下一步（不在本轮范围）

- PR-2：按 `DUPLICATE_CANDIDATES.md` 的处理顺序清理公共基础（先替换引用，再删文件）；
- PR-3：按 `00.01.01_LEAN_MAPPING.md` 迁移纵向切片，并新增 C4 的打包定理；
- PR-4：对 `00.01.02` 重复同一流程（可达行对、坐标数、基变换不变性）。
