# Section 03 参数化与复杂度

## 对应成果

理论目录：[docs/成果](../../docs/%E6%88%90%E6%9E%9C/03_%E5%8F%82%E6%95%B0%E5%8C%96%E4%B8%8E%E5%A4%8D%E6%9D%82%E5%BA%A6/)

| 编号 | 成果 |
|---|---|
| 02.04.03 | [02.04.03_输入派生数据与压缩数据的位长界](../../docs/%E6%88%90%E6%9E%9C/02_%E5%8F%AF%E8%A1%8C%E6%80%A7%E5%88%A4%E5%AE%9A%E4%B8%8E%E8%AF%81%E4%B9%A6/02.04_%E6%9C%89%E7%90%86%E6%95%B0%E6%8D%AE%E4%B8%8E%E4%BD%8D%E9%95%BF/02.04.03_%E8%BE%93%E5%85%A5%E6%B4%BE%E7%94%9F%E6%95%B0%E6%8D%AE%E4%B8%8E%E5%8E%8B%E7%BC%A9%E6%95%B0%E6%8D%AE%E7%9A%84%E4%BD%8D%E9%95%BF%E7%95%8C.md) |
| 03.02.01 | [03.02.01_固定阶判定与多项式时间上界](../../docs/%E6%88%90%E6%9E%9C/03_%E5%8F%82%E6%95%B0%E5%8C%96%E4%B8%8E%E5%A4%8D%E6%9D%82%E5%BA%A6/03.02_%E5%9B%BA%E5%AE%9A%E9%98%B6%E5%88%A4%E5%AE%9A%E4%B8%8EXP%E5%A4%8D%E6%9D%82%E5%BA%A6/03.02.01_%E5%9B%BA%E5%AE%9A%E9%98%B6%E5%88%A4%E5%AE%9A%E7%B3%BB%E7%BB%9F%E4%B8%8E%E7%AD%89%E4%BB%B7%E6%80%A7.md) |
| 03.03.01 | [03.03.01_固定参数判定与 FPT 上界](../../docs/%E6%88%90%E6%9E%9C/03_%E5%8F%82%E6%95%B0%E5%8C%96%E4%B8%8E%E5%A4%8D%E6%9D%82%E5%BA%A6/03.03_%E5%9B%BA%E5%AE%9A%E5%8F%82%E6%95%B0%E5%88%A4%E5%AE%9A%E4%B8%8EFPT%E5%A4%8D%E6%9D%82%E5%BA%A6/03.03.01_%E4%BD%8E%E7%BB%B4%E7%BA%A6%E5%8C%96%E4%B8%8EGrassmann%E5%9D%90%E6%A0%87%E5%8D%A1%E5%88%A4%E5%AE%9A%E7%B3%BB%E7%BB%9F.md) |
| 03.04.01 | [03.04.01_存在论实数归属与判定时间界](../../docs/%E6%88%90%E6%9E%9C/03_%E5%8F%82%E6%95%B0%E5%8C%96%E4%B8%8E%E5%A4%8D%E6%9D%82%E5%BA%A6/03.04_%E7%BB%9F%E4%B8%80%E5%A4%8D%E6%9D%82%E5%BA%A6%E4%B8%8E%E5%AD%98%E5%9C%A8%E8%AE%BA%E5%AE%9E%E6%95%B0/03.04.01_%E5%AD%98%E5%9C%A8%E8%AE%BA%E5%AE%9E%E6%95%B0%E5%BD%92%E5%B1%9E%E4%B8%8E%E7%BB%9F%E4%B8%80%E5%88%A4%E5%AE%9A%E6%97%B6%E9%97%B4%E7%95%8C.md) |

## 从成果到算法

03 把“固定阶/固定参数”写成坐标卡枚举 + 精确判据的搜索；当前实现保留 `UNKNOWN`，因为缺少完整实代数后端。03.01 的规模界与 03.04.01 的 $\exists\mathbb R$ 归属没有独立代码。

## Subsection

| Subsection | 主题 | 算法状态 |
|---|---|---|
| [Subsection01_SizeBounds](Subsection01_SizeBounds/README.md) | 规模界 | 无独立算法 |
| [Subsection02_FixedOrder](Subsection02_FixedOrder/README.md) | 固定阶多项式判定 | 部分 |
| [Subsection03_Parametric](Subsection03_Parametric/README.md) | 参数化与存在论 | 部分 |
