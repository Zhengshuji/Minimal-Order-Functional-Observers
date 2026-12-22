import Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.R01_03_01_OtherModels.Definitions
import Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.R01_03_01_OtherModels.Statements
import Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.R01_03_01_OtherModels.Proofs.FullFree
import Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.R01_03_01_OtherModels.Proofs.Necessary

/-!
# 01.03.01 其他目标模型

## 阅读顺序
1. `Definitions.lean`：`Mod`、`ModelValid`、四种模型定义、`fullFreeData`。
2. `Statements.lean`：4 个正文目标的独立命题。
3. `Proofs/FullFree.lean`：全自由模型的秩零分支。
4. `Proofs/Necessary.lean`：行满秩与输出独立模型的必要条件。
5. `Internal/`：对应辅助引理。

## 正文对应
* 01.03.01.1 — ZeroFreeModel
* 01.03.01.2 — FullFreeModel, fullFreeData
* 01.03.01.3 — fullFree_rankZero
* 01.03.01.4 — RowFullRankModel
* 01.03.01.5 — rowFullRank_necessary
* 01.03.01.6 — OutputIndependentModel
* 01.03.01.7 — outputIndependent_necessary
* 01.03.01.8 — outputIndependent_necessary_of_rankC
* 01.03.01.9 — Mod, ModelValid, ModelFeasible, ModelFIND

## 备注
- `fullFree_rankZero` 当前只断言 0 行可行（存在性）；正文中的 `q_min=0` 等式需由最小行数定义另行推出。
- 模型以自由行数 `r` 参数化，总行数 `q=r0+r`。
-/
