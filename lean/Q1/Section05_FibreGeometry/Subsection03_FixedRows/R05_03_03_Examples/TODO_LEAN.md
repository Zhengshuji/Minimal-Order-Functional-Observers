# TODO_LEAN：05.03.03 反例与边界实例

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/Section05_FibreGeometry/Subsection03_FixedRows/05.03.03_反例与边界实例.md`。

- 当前状态：**无 Lean 条目**
- 已形式化：0 行；待补：1 行

## 待补的 Lean 内容

- 例 23–27 ｜ — ｜ —

## 已知困难与边界（摘自 §4.2）

- **各例只证其声明.** 例 23 只证给定数据可行；例 24 只证 $s=0$ 非内点；例 25/26 只否定特定启发式；例 27 只证整体闭性不成立。
- **例 23 不声称原矩阵观测器.** 本条不给 $A,C,L_0$ 与证书，故不声称"对应观测器可在 $\mathbb Q$ 上实现"；该声称已从例 23 删除。
- **例 24 的 $D(s)$.** 只证存在非零多项式 $D(s)$ 控制坏 $s$，未给出显式展开。
- **例 26 的图卡.** 相容性是图卡中的超平面 $u=0$，不是开条件；这解释了为何稠密采样不能保证相容。
- **例 27 的极限.** $U_\epsilon\to T$ 是 Grassmannian 中的极限；坏集在极限处失去闭性。
- 五例均未形式化；例 23–27 的精确计算目前只有纸面记录，原引用的 `verification/` 脚本不在本仓库。

## 验收标准

- `lake build Q1.Section05_FibreGeometry.Main`（或对应 Section 入口）通过；
- 3.2 表的对应行改为「已形式化」并写明声明名；
- `python3 scripts/lean/check_mapping.py`、`check_structure.py`、`check_dependency_closure.py` 全绿；
- 若状态变化，同步更新 `lean/docs/results.json` 与本 Result 文档的 §1。
