# TODO_LEAN：03.03.05 固定参数判定的 FPT 复杂度

- 状态：**partial**
- 已迁入：原 03.03.03 的复杂度入口；当前只有 03.03.01 的 `ChartIndex` 范围界可引用。
- 未完成：分支计数、变量数、标量多项式个数、最大总次数与 FPT 时间界。
- 需要的最小接口：`ChartFormula` AST（eqZero/neZero/秩原子）、`Satisfies` 语义、图卡赋值与 03.02.01 `chartPoly_eval` 的桥接，以及早接受分支/坐标卡析取组成的 `chart_sat_iff_dec`。
- 文档：`docs/成果/03_参数化与复杂度/03.03_ell参数化方法/03.03.05_固定参数判定的FPT复杂度.md`
