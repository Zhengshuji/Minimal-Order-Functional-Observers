# TODO_LEAN：00.03.03 整数补基与坐标变换位长

- 状态：**partial**
- 未完成：消元程序的**整体 k 步复合位界**。单步 `gsStep` 的位长已经界住，但还没有把 k 步复合的总位操作成本形式化。
- 为什么没有完成：k 步复合需要 Bareiss 精确除法，以及 Sylvester/Desnanot–Jacobi 的“表中元素 = 边界子式”恒等式；当前 Lean 树里没有这套消元表的接口，只有单步 `gsStep` 的位长引理。
- 需要的帮助（Lean 框架/方法）：
  - 提供 Bareiss 消元或 Sylvester 恒等式的 Lean 接口（哪怕是抽象的表结构 + 精确除法条件）；
  - 或者给出一种把 k 步复合位界化成“单步界 + 表项高度归纳”的 Lean 模板；
  - 不接受把整体位界降级为公理；需要能实际归纳 k 步复合的 Lean 接口。
- 验收：`lake build ...R00_03_03...Main` 通过；整体位界声明带 `#print axioms`；文档 §3.2 与 registry 同步。

数学内容见 `docs/成果/00_原始问题的等价变形/00.03_投影与结构界/00.03.03_整数补基与坐标变换位长.md`。

## 对现有问题的回复

把算术正确性和成本放在同一条消元轨迹上。第 k 层状态保存已选行列、上一主元及活动子表；先约定有序行列，交换时单独记符号。归纳不变量取“活动表项等于对应的加边子式”。相邻阶子式恒等式给出 `pivotPrev * next = pivot * entry - left * top`；先证明整除和前主元非零，再执行整数除法。首步令前主元为 1，找不到非零枢轴时进入秩终止分支。

高度可直接复用 03.01.02 的 `BareissBase.lean` 的 `bitLenInt_bMinor_le_size`（注意模块依赖方向，可以在下游装配）。用同阶子式界控制每层存储项，另界定除法前的乘积与差。把扫描、乘减和精确除法的位成本按活动表大小求和。`bitLenRat_gsStep_le` 单独迭代会重复放大上界，不能代替子式不变量。

## 详细问题与期望帮助

**问题。** `Elimination.lean` 只到单步消元：`bitLenRat_gsStep_le` 给出一次投影的位长。要得到整体 k 步位界，需要一张“活动子表”，并证明每个表项等于对应的加边子式；相邻阶恒等式形如 `pivotPrev * next = pivot * entry - left * top`，还要证明整除与主元非零。当前没有这个表结构，也没有把单步界迭代成 k 步的 Lean 模板，所以无法只靠 `bitLenRat_gsStep_le` 重复乘。

**期望帮助。** 希望提供或指定以下 Lean 接口之一：
1. 一个 `BareissState`（活动行列、上一主元、活动子表）+ 不变量 `entry = borderedMinor`，以及递推式与精确除法的证明模板；
2. 或一个通用的“迭代映射位长”模板：给定每步高度界和输出高度界，证明 k 步复合的位操作上界；
3. 或明确指出 Mathlib 中可复用的 Bareiss/Sylvester 恒等式，或可接受的下游装配方式（例如从 03.01.02 的 `bitLenInt_bMinor_le_size` 取子式界）。

**验收接口。** 最终声明应形如 `bitLen (iterate k step) ≤ polynomial(k, inputSize)`，并显式列出“表项=子式”的不变量；不能把整体位界直接作为公理。

## 针对详细问题的解答

建议把步数放进状态类型：`Rows : Fin k ↪ Fin m`、`Cols : Fin k ↪ Fin n` 保存有序枢轴，`entry i j` 只取未用指标。规格 `entry i j = det A[Rows ++ [i], Cols ++ [j]]` 中把新指标追加在末尾，以固定符号；`prev = det A[Rows,Cols]` 在 k=0 时为 1。选定活动格 (u,v) 非零后，用相邻子式恒等式先证明 `prev ∣ num`，再以 `prev ≠ 0` 消去乘因子，得到 `num / prev` 等于下一阶子式。归纳目标应同时包含不变量、存储高度与累计成本：`cost k ≤ ∑ t ∈ range k, calls t * opCost (H t)`；在后继步展开 `Finset.sum_range_succ`。这里 H(t) 用 t+1 阶子式界实例化；扫描全零时停机，不再做除法。
