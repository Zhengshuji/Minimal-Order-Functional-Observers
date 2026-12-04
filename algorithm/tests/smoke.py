"""algorithm/ 的冒烟测试：导入、压缩、Kronecker 自检。

在仓库根目录运行：python algorithm/tests/smoke.py
"""

from __future__ import annotations

import importlib
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

MODULES = [
    "algorithm.shared.exact_linear_algebra",
    "algorithm.shared.polynomial",
    "algorithm.shared.verify_candidate",
    "algorithm.shared.sympy_linear_algebra",
    "algorithm.Section00_EquivalentReformulation.Subsection01_Compression.r00_01_02_compression",
    "algorithm.Section02_FeasibilityCertificates.Subsection03_Certificates.r02_03_02_gram_certificate",
    "algorithm.Section02_FeasibilityCertificates.Subsection03_Certificates.r02_03_03_zero_free_rows",
    "algorithm.Section03_ParametricComplexity.Subsection02_FixedOrder.r03_02_01_fixed_order",
    "algorithm.Section03_ParametricComplexity.Subsection03_Parametric.r03_03_01_fpt",
    "algorithm.Section04_MinimalOrder.Subsection02_SpectralBounds.r04_02_01_spectral_bound",
    "algorithm.Section06_Kronecker.Subsection01_GeometricReduction.r06_01_01_reduction",
    "algorithm.Section06_Kronecker.Subsection02_Combinatorics.r06_02_01_fixed_type",
    "algorithm.Section06_Kronecker.Subsection02_Combinatorics.r06_02_03_dp",
    "algorithm.Section06_Kronecker.Subsection03_RowSlotComplexity.r06_03_01_min_order",
    "algorithm.Section06_Kronecker.Subsection03_RowSlotComplexity.r06_03_02_witness_recovery",
    "algorithm.Section06_Kronecker.main",
]


def main() -> int:
    for name in MODULES:
        importlib.import_module(name)

    from sympy import Matrix

    from algorithm.Section00_EquivalentReformulation.Subsection01_Compression.r00_01_02_compression import (
        compress,
    )

    A = Matrix([[0, 0], [0, 0]])
    C = Matrix([[1, 0]])
    L0 = Matrix([[0, 1]])
    data = compress(A, C, L0)
    assert data["N"].shape == (2, 1), data["N"].shape
    assert data["H"].shape == (1, 1) and data["HA"].shape == (1, 1)

    from algorithm.Section04_MinimalOrder.Subsection02_SpectralBounds.r04_02_01_spectral_bound import (
        spectral_lower_bound,
    )

    assert spectral_lower_bound([[0, 1, 0], [0, 0, 1], [0, 0, -1]], [[1, 0, 0]], [[0, 0, 1]]).value == 2
    assert spectral_lower_bound([[0, 0], [0, 0]], [[1, 0]], []).valid is False

    from algorithm.Section06_Kronecker import main as kronecker

    assert kronecker.run_self_tests() is True
    print("PASS: algorithm smoke（导入、压缩、Kronecker 自检）")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
