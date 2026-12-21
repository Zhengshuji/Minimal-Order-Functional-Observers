# TODO_LEAN：04.02.01 线丛截面与对偶表示

- 状态：**partial**；旧截面维数与对偶中间接口已迁入，`Multiplier.lean` 已给出 `S_d` 的去齐次化系数模型、乘子表示存在唯一性、`d < a` 零映射及单块乘线性形式。
- 未完成：
  1. 射影直线、标准线丛 $\mathcal O(d)$、直和与扭转的几何模型；
  2. 全局截面与上同调 $H^0$、$H^1$ 的一般接口（目前以系数模型替代）；
  3. 右块数据、右块基及 `rightBlockDualEquiv`、`feasibleSpaceDualEquiv` 等具体坐标识别；
  4. 一般环境直和 $E$ 上逐分量的 $M_\ell$ 接口与线丛乘子识别的连接。
- 需要帮助：提供 $\mathbb P^1$ 标准线丛的局部标架/转移函数模型，以及一般矩阵束到右块基的严格等价桥接。
- 验收：`lake build Q1.Section04_KroneckerDynamicProgramming.Main` 通过，且 04.02.01 §5 的 3.1–3.3、3.8、3.9 与一般环境乘子接口关闭。
