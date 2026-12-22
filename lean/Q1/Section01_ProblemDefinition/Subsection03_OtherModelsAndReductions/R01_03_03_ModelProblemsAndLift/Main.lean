import Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.R01_03_03_ModelProblemsAndLift.Definitions
import Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.R01_03_03_ModelProblemsAndLift.Statements
import Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.R01_03_03_ModelProblemsAndLift.Proofs.ModelLift

/-!
# 01.03.03 模型问题的上标与前后端

## 阅读顺序
1. `Definitions.lean`：`frontEnd`、`backEnd`、`delta`、模型问题与 `MINFIND_mu`。
2. `Statements.lean`：10 个正文目标的独立命题。
3. `Proofs/ModelLift.lean`：前端公式与 OPT+FIND 的模型提升。
4. `Internal/ModelOrders.lean`：模型阶集与最小行数的辅助引理。

## 正文对应
* 01.03.03.1 — frontEnd, backEnd, backEndQ, delta
* 01.03.03.2 — DEC_mu, FIND_mu_fixed
* 01.03.03.3 — MINDEC_mu, OPT_mu, FIND_min_mu
* 01.03.03.4 — MINFIND_mu
* 01.03.03.5 — MINDEC_mu_frontEnd 系列、OPT_mu_frontEnd 系列、OPT_mu_eq_MINDEC_mu
* 01.03.03.6 — OPT_FIND_mu_correct

## 备注
- `MINFIND_mu` 是存在性命题 `∃ q R, FIND_min_mu μ D q R`，不是返回 `(q,R)` 的构造规格。
- 部分前端公式的 Lean 假设宽于正文列出的模型条件（例如 slot 分支的 MINDEC 公式不假设 `rank L0=r0`），逐条见 `Statements.lean` 的注释。
-/
