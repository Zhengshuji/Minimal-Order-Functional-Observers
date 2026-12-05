"""SymPy 版精确线性代数工具（00.01/00.02 共用）。"""

from __future__ import annotations

import sympy as sp
from sympy import Matrix, Poly, QQ, zeros

t = sp.symbols("t")



def as_rational(value):
    import sympy as _sp
    return _sp.Rational(str(value))


def matrix_from_data(data, name, ncols=None):
    from sympy import Matrix as _M, zeros as _z
    if data is None:
        raise ValueError("缺少矩阵 " + name)
    if len(data) == 0:
        if ncols is None:
            raise ValueError("空矩阵 " + name + " 无法推断列数")
        return _z(0, ncols)
    return _M([[as_rational(x) for x in row] for row in data])


def row_basis(M: Matrix) -> Matrix:
    rows = M.rowspace()
    return Matrix.vstack(*rows) if rows else zeros(0, M.cols)


def columns(height: int, vectors: Iterable[Matrix]) -> Matrix:
    vectors = list(vectors)
    return Matrix.hstack(*vectors) if vectors else zeros(height, 0)


def rank(M: Matrix) -> int:
    return int(M.rank())


def qpoly(expr) -> Poly:
    return Poly(sp.expand(expr), t, domain=QQ)


def matrix_to_json(M: Matrix):
    return [[str(sp.cancel(M[i, j])) for j in range(M.cols)] for i in range(M.rows)]


def validate_input(A: Matrix, C: Matrix, L0: Matrix):
    if A.rows != A.cols:
        raise ValueError(f"A must be square, got {A.rows}x{A.cols}")
    n = A.rows
    if C.cols != n or L0.cols != n:
        raise ValueError("A, C, and L0 must have the same state dimension")
    return n


# ---------------------------------------------------------------------------
# Observability staircase and right Kronecker minimal indices
# ---------------------------------------------------------------------------
