"""04.02.01 谱下界：由 (5b) 与结构界给出的最小阶下界。

算法化要点：
- 取 N = ker[C; CA] 的基，H = L0 N、H_A = L0 A N；
- s0 = rank([H | H_A])，rank_UV = rank([H ; H_A])；
- W0 != 0 时，q_min >= r0 + max(0, rank_UV - s0 + 1)。

W0 = 0 时结构界的下界不成立（零阶可行），返回值标 valid=False。
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Optional

from sympy import Matrix

from algorithm.shared.sympy_linear_algebra import columns, matrix_from_data, rank


@dataclass(frozen=True)
class SpectralBound:
    value: Optional[int]
    r0: int
    s0: int
    rank_uv: int
    valid: bool
    note: str


def _mat(data, name: str, ncols: int | None = None) -> Matrix:
    return data if isinstance(data, Matrix) else matrix_from_data(data, name, ncols)


def spectral_lower_bound(A, C, L0) -> SpectralBound:
    """返回 04.02.01 的谱下界；W0 = 0 时 valid=False、value=None。"""
    A = _mat(A, "A")
    n = A.rows
    C = _mat(C, "C", n)
    L0 = _mat(L0, "L0", n)
    r0 = L0.rows

    constraints = C.col_join(C * A)
    N = columns(n, constraints.nullspace())
    H = L0 * N
    HA = L0 * A * N

    s0 = rank(H.row_join(HA))
    rank_uv = rank(H.col_join(HA))
    if s0 == 0:
        return SpectralBound(None, r0, 0, rank_uv, False,
                             "W0 = 0：结构界的下界不成立（零阶可行）")
    value = r0 + max(0, rank_uv - s0 + 1)
    return SpectralBound(value, r0, s0, rank_uv, True, "谱下界")
