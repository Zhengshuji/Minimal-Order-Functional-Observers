"""00.01.02 压缩判据：N、H、H_A 与行对 M 的构造。"""

from __future__ import annotations

import sympy as sp
from sympy import Matrix, zeros

from algorithm.shared.sympy_linear_algebra import columns, rank


def compress(A, C, L0):
    """返回 N、H = L0 N、H_A = L0 A N 与 M = [N | A N]。"""
    n = A.rows
    constraints = C.col_join(C * A)
    N = columns(n, constraints.nullspace())
    H = L0 * N
    HA = L0 * A * N
    return {"N": N, "H": H, "HA": HA, "M": N.row_join(A * N),
            "W0": H.row_join(HA)}
