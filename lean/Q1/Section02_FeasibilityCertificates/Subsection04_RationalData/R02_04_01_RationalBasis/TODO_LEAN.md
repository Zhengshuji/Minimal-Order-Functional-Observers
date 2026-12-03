# TODO_LEAN 02.04.01 有理基、零化子与 chart 数据的位长界

## Lean 实施框架

现有入口为 `Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.R02_04_01_RationalBasis.Main`。 可用声明包括 `claim12_iff_gram`、`bitLenMat_le_inputLen`、`exists_rational_bases_bounded`。 待证目标见[数学陈述与证明](<../../../../../docs/成果/02_可行性判定与证书/02.04_有理数据与位长/02.04.01_有理基与零化子的位长界.md>)的 §2.4 和 §3.1。

### 接口与表示

新增 `ChartData.lean`。数据字段存 `N`、各子空间的基及补基 `E_Q`，正确性字段分别写核等式、行空间等式、拼接基等式。将 `W₀ ≤ V` 作为补基步骤的输入。

### 声明草图

下列是目标类型的草图。大写辅助谓词、数据类型和未绑定记号按上面的表示补齐，已有声明沿用现有签名。

```text
structure ChartData (input : RationalInput) where
  nullBasis : Matrix (Fin n) (Fin k) ℚ
  intersectionBasis : Matrix (Fin d) (Fin (2*k)) ℚ
  complementBasis : Matrix (Fin t) (Fin (2*k)) ℚ
  spansIntersection : rowSpace intersectionBasis = V
  extendsFixed : rowSpace (Matrix.fromRows E₀ complementBasis) = V
```

### 证明顺序

用 `exists_rational_bases_bounded` 构造各行基和核基。交空间由系数对 `(u,v)` 满足 `u A_T = v A_S` 的核取像得到，再取行基。拼接 `E₀` 后按枢轴选补行。按每一步实际矩阵尺寸传递位长，另以可执行消元及调用数证明时间。

### 验收

覆盖 `W₀ ⊄ V` 的拒绝分支、零维交空间和满占用补基。抽象存在性与可计算复杂度分别给声明。此缺口来自成果文档的结论 19。

## 分步实现与验证

1. **先拆出可独立验证的引理**

   先实现 `intersectFromBases`。堆叠 `A_T` 与 `-A_S`，把系数对视为 `Fin dT ⊕ Fin dS → ℚ`，其左核向量送到 `u*A_T`。对交空间元素两边各取一组系数，反向拼成核向量；两个方向用 `Submodule.mem_map`、`Matrix.vecMul` 及 `Fintype.sum_sum_type`。

2. **衔接到本成果的核心证明**

   把核基矩阵向目标映射后可能有线性相关行，重新使用有理行基提取。补基用逐行加入：只在 `rank` 增加时保留该行。维护 `E₀` 始终为前缀、已取行独立且张成和扫描过的行一致。

3. **收束到可验收的声明**

   位长证明每次消元分别传入行数、列数、输入有理系数位长。复杂度实现给每次消元可执行接口和次数；若仓库只有有界基的存在性，先完成 `ChartData` 正确性记录，数值复杂度在可执行实现处证明。

4. **逐层检查**

   在 `lean/` 下先运行 `lake env lean <新增证明文件的相对路径>`，确认当前子引理单独通过；把新增模块导入成果入口后运行 `lake build Q1.Section02_FeasibilityCertificates.Subsection04_RationalData.R02_04_01_RationalBasis.Main`。 对最终声明用 `#check @声明名` 检查所有假设和量词，用 `#print axioms 声明名` 检查证明依赖。
