# Section 01 数学责任索引

[数学蓝图](Foundations.md) · [阅读指南](../generated/foundations.md)

## 从证明责任定位

| 蓝图责任 | 绑定 ID 或待核查内容 |
|---|---|
| F1、R1 | observer.algebraicLift、observer.spectralLift 处理复化与乘法。observer.replace 在实矩阵系统上同时转移两条条件 |
| F2、M1 | 定义入口及 variants.*、reduction.inclusion |
| R2、R5 | search.*，其中 successor 和 saturation 提供向上传递 |
| R3、R4 | order.*、slot.*。slot.select 处理任意固定行，内部 exists_validRows_of_rank 在满行秩时特化 |
| E1–E3 | control.* 与 observer.extension、free、total、full，补行和频率等式见[详细支撑](Observer/ObservableExtension.md) |
| M2–M4 | reduction.stack、slot、compose 处理解映射，lift.* 处理原生问题及偏移 |
| C1、C2 | bits.*、rational.*、uniform.*，分别核对尺度、逐维度证书、统一证书 |

[逐节点陈述、证明思路与源码](../generated/foundations.md) · [LeanArchitect 陈述依赖和证明依赖](../generated/foundations.graph.md)

声明绑定由各领域 Lean 文件中的稳定标签提供。节点和依赖随代码生成，本文只记录跨节点的数学责任。
