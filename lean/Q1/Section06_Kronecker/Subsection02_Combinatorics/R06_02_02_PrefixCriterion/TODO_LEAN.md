# TODO_LEAN：06.02.02 前缀判据

**当前状态**：`PinnedSections.lean` 从规定行零化子定义允许截面空间。`exists_pinned_section_frame` 提取有限标架并识别评价像，`exists_pinned_capacity_profile` 给出一般秩、有限异常点和无穷远的容量测试。无穷远嵌套由 `shift_mem_pinnedSectionSpace` 完成。

**待接**：接入原始观测器压缩到右块多项式坐标的等价，证明紧前缀的饱和行列式确实给出次数差，并与 06.02.01 的全频率充分性合并。

紧前缀先在一般点选出独立列，使行列式截面非零。证明这个截面在两张图上的转移指数为 $D_{\det}(e)-\sum_i e_i$。指数非负后调用 `nowhere_zero_polynomial_section_iff`，把处处非零变成指数为零。此处需要证明饱和像的行列式次数与 06.02.03 的商环秩一致。
