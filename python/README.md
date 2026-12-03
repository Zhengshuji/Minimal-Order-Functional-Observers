# Python 算法成果

本目录展示本项目正式提出的算法实现，与 `docs/`（数学成果）和 `lean/`（形式化证明）并列，**不是**面向终端用户的功能观测器设计软件。

## 定位

- 每个算法文件夹对应一项或一组正式成果，README 注明来源、输入输出、程序框图与实现状态；
- 先保证原样迁移的旧实现可运行，再逐步重构与补测试；
- 算法成果与数学成果的对应关系见 [ALGORITHMS.md](ALGORITHMS.md)。

## 环境

Paper I 的算法只使用 Python 标准库的 `Fraction`；Kronecker 需要 SymPy。

```bash
conda create -n mofobs python=3.12
conda activate mofobs
pip install "sympy>=1.13"
```

运行时不安装本目录，直接在仓库根目录设置 `PYTHONPATH`：

```bash
export PYTHONPATH=python
```

## 算法分类

| 目录 | 内容 | 对应成果 |
|---|---|---|
| `paper_i/zero_free_rows/` | 零自由行精确 DEC（Paper I 特殊情形） | 02.03.03、02.03.01 |
| `paper_i/fixed_order/` | 固定阶 DEC（Paper I Algorithm 1） | 03.02.01 |
| `paper_i/parameterized/` | 固定参数 FPT DEC（Paper I Algorithm 2） | 03.03.01 |
| `kronecker/` | Kronecker 求解器（DEC/OPT/FIND） | 06.03.01–06.03.04 |

## 最简运行

```bash
export PYTHONPATH=python

python -m paper_i.zero_free_rows.solver --demo
python -m paper_i.fixed_order.solver --demo
python -m paper_i.parameterized.solver

python kronecker/solver.py --self-test
python kronecker/solver.py --example
```

Kronecker 的通用入口：

```bash
python kronecker/solver.py <input.json> --mode paper-ii --q 4 --output result.json
```

模型名：`paper-ii`（行槽模型）、`row-full-rank`、`output-independent`。

## 算例

统一算例放在 `examples/systems/`。Paper II 八维算例：

- 输入：`examples/systems/paper_ii_appendix.json`
- 期望输出：`examples/systems/paper_ii_appendix.expected.json`（`q_min = 4`）

## 测试

测试体系尚未迁移，后续补充；当前以各目录的 `--demo` / `--self-test` 作为最小可运行检查。
