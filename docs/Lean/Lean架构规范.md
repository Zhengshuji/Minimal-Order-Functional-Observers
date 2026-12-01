# Lean 架构规范（v2，冻结）

> 本版取代 v1（B00–B04 + Core/Models + API）。冻结日期：2026-12-02。
> 依据：成果文档（`docs/成果/`）是数学组织单位；Lean 按「成果文件夹 → 逻辑分支」两层组织。

## 一、六条原则

1. **成果优先于论文。** Lean 的组织单位是成果文档，不是 Paper I/II/V。
2. **一个成果文件夹是该成果证明的唯一归属。** 同一命题只实现一次，后来的成果 import 它，不复制。
3. **不设独立的 Core/Models 层。** 通用引理放在首次需要它的成果文件夹里（如 `Auxiliary.lean`），后续成果直接 import 该文件夹。
4. **外层按数学证明链组织分支**（Compression、DEC、MinOrder、FibreGeometry、Kronecker、DirectFind），不按论文编号。
5. **逻辑顺序 ≠ 强制依赖。** 每个成果只 import 真正需要的前置；分支之间按真实依赖连边，禁止为目录顺序制造依赖。
6. **未完成留在原成果文件夹**：保留已完成部分，文档标"部分形式化"，不用 `sorry`/`axiom` 冒充。

## 二、两层结构

```
lean/
  lean-toolchain
  lakefile.toml
  lake-manifest.json
  Q1/
    Compression.lean                 # 分支构建入口（模块名 = 分支名）
    Compression/
      Main.lean                      # 分支串联：只 import 本分支成果
      ClaimsCheck.lean               # 分支级 #check
      Audit.lean                     # 分支级 #print axioms（不被入口导入）
      R00_01_01_RankIdentity/
        Auxiliary.lean
        Main.lean                    # 该成果的正式结论入口
    DEC/ … MinOrder/ … FibreGeometry/ … Kronecker/ … DirectFind/
    All.lean                         # 整合入口：只 import 各分支入口
```

**成果层**：一个文档 = 一个文件夹。`Main.lean` 必须存在；其余文件（`Auxiliary.lean`、`Definitions.lean`、按数学内容命名的文件）按实际证明结构决定，**不要求固定套件**。简单成果可以只有 `Main.lean`。

**分支层**：`<Branch>/Main.lean` 只 import 本分支成果的 `Main`，不写证明；`<Branch>.lean` 是构建入口（import `Main` 与 `ClaimsCheck`）；`ClaimsCheck.lean`/`Audit.lean` 是分支级检查。

## 三、文件夹命名（Lean 约束）

Lean 模块路径不能以数字开头、不能含点、不能含中文，所以文件夹名必须合法化：

```
文档 00.01.01_秩恒等式  →  文件夹 R00_01_01_RankIdentity
```

规则：`R` + 文档编号（点改下划线）+ `_` + 英文短名。**文档名与文件夹名的对应以 `docs/Lean/Lean声明映射表.md` 为准**；映射表是唯一权威，文件夹名不承载语义。

## 四、成果文件夹内部

| 文件 | 职责 | 必须 |
|---|---|---|
| `Main.lean` | 该成果的正式命题与证明入口；其它文件不得绕过它对外 | 是 |
| `Auxiliary.lean` | 通用辅助引理（秩恒等式、维数公式等） | 否 |
| `Definitions.lean` | 该成果特有的定义 | 否 |
| 其它 | 按数学内容命名（如 `Algebraic.lean`、`Spectral.lean`） | 否 |

一个文件里可以有多条声明；不按"一条引理一个文件"拆。

## 五、分支与依赖 DAG

```
Compression ──► DEC ──► MinOrder
     │
     ├────────► FibreGeometry
     ├────────► Kronecker
     └────────► DirectFind
```

- 边表示"允许 import"，不表示"必须 import"；`MinOrder` 与 `Kronecker` 之间**没有边**（都研究最小阶，但没有证明依赖）。
- 同一分支内，成果之间按真实依赖 import；分支 `Main` 只 import 本分支成果。
- 跨分支：`DEC` 可 import `Compression` 的成果；`MinOrder` 可 import `Compression` 与 `DEC`；`FibreGeometry`、`Kronecker`、`DirectFind` 只可 import `Compression`。
- 禁止：反向依赖、`All` 被任何分支 import、为凑目录顺序的虚假依赖。

## 六、入口与检查

| 文件 | 职责 |
|---|---|
| `Q1/<Branch>.lean` | 分支构建入口（`lake build Q1.<Branch>`） |
| `Q1/<Branch>/Main.lean` | 分支串联（只 import 本分支成果 `Main`） |
| `Q1/<Branch>/ClaimsCheck.lean` | 每条已登记命题一行 `#check` |
| `Q1/<Branch>/Audit.lean` | 每条正式声明一行 `#print axioms`，单独运行 |
| `Q1/All.lean` | 只 import 各分支入口与 `ClaimsCheck`，不是默认构建目标 |

成果文件夹内**不强制** `ClaimsCheck`；声明确认放在分支级。

## 七、未完成的处理

- 已完成部分按正常模块提交；
- 未完成的主定理**不**写 `sorry`、不写 `axiom`、不用假设字段冒充；
- 在对应成果文档中把该条标为"部分形式化"，并写明缺什么；
- 后续在原文件夹继续推进，不影响其它成果。

## 八、Lake 工程

- 一个 package、一个 `lean-toolchain`（v4.35.0）、一个 `lake-manifest.json`、一个 Mathlib pin；
- `Q1` 库用 `globs = ["Q1.+"]` 覆盖整棵树；`defaultTargets = ["Q1.Compression"]`，随分支增加而更新；
- 构建：`lake build Q1.Compression`、`lake build Q1.All`；`Research` 不再是独立区域（未完成留在成果文件夹）。

## 九、CI 检查

| 检查 | 命令 | 失败含义 |
|---|---|---|
| 构建 | `lake build Q1.Compression Q1.All` | 证明不能编译 |
| import 规则 | `python scripts/lean/check_import_graph.py` | 跨分支越界依赖 |
| 占位符 | `python scripts/lean/check_no_placeholders.py` | 正式区出现 `sorry`/`admit`/`axiom` |

`check_import_graph.py --self-test` 会制造一个 `MinOrder → Kronecker` 的 import，要求被抓住。

## 十、冻结决策

| 项 | 决定 |
|---|---|
| 工程数 | 1 |
| 源码 | `lean/` |
| 命名空间 | `Q1.<Branch>...`（与路径一致；声明名稳定，不随文件夹改名而变） |
| 组织 | 成果文件夹 + 逻辑分支 |
| 文件夹命名 | `R<编号>_<EnglishName>`，映射表权威 |
| 通用引理 | 放首次使用的成果文件夹，不设 Core |
| 跨分支复用 | 直接 import 成果 `Main` |
| 未完成 | 留在成果文件夹，文档标部分 |
| 构建 | 单库 + `globs`，分支入口模块 |
| 检查 | CI 强制 |
