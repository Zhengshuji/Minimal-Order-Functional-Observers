# TODO_LEAN：06.02.03 动态规划与压缩

> 本文件说明本条尚未形式化的内容、卡点与验收标准；数学内容见 `docs/成果/06_Kronecker结构约化/06.02_组合判据与动态规划/06.02.03_动态规划与压缩.md`。

- 当前状态：**partial**


## 待补的 Lean 内容

- 从几何输入计算 c、g 和 D_det，并证明前缀测试与几何可行性等价
- D_det 的商环公式和无穷远项

## 实施顺序

保留 prefixCheck 的 (列数, 累加次数, 新次数) 顺序。c 在参考子式根及无穷远对完整列族求秩；D_det 的有限、反向两图固定同一组一般独立列。先对给定 Smith 见证证明商环秩公式，反向图用大于最大局部指数的截断。用真实数值与几何定义的等价实例化 DP，再接 traceback。证明合法终态的 count+totalDegree≤源维数，防止 Nat 减法截断掩盖非法状态。仅在所有转移结束后按维数合并终态。

## 目标声明草图

下列签名用于确定接口。辅助谓词及实参按对应模块补齐。

```text
source_dims_correct : w ∈ computedSourceDimensions input ↔ ∃ W, PinnedFeasible W ∧ finrank K W = w
```

先在对应成果 Main 中验收中间声明的假设、量词和输出，再用 #print axioms 检查依赖。条件性声明保留实际未完成的几何或成本接口为显式假设，通过后同步登记正文覆盖表及 results.json。
