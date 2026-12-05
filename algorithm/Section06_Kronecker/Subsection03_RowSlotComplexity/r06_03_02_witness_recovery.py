"""06.03.02 三种阶数约定与见证恢复：lift 与原始条件验证。"""

from __future__ import annotations

import sympy as sp
from sympy import Matrix, Poly, QQ, zeros
from sympy.matrices.normalforms import smith_normal_form

lam = sp.symbols("lam")

from algorithm.shared.sympy_linear_algebra import rank


def lift(realization: Matrix, pinned: Matrix, row_pairs: Matrix, q: int) -> Matrix:
    current = pinned
    images = current * realization

    for i in range(row_pairs.rows):
        image = row_pairs[i, :]
        if rank(images.col_join(image)) > rank(images):
            solution, parameters = realization.T.gauss_jordan_solve(image.T)
            current = current.col_join(solution.subs({p: 0 for p in parameters}).T)
            images = images.col_join(image)

    for kernel_vector in realization.T.nullspace():
        if current.rows == q:
            break
        enlarged = current.col_join(kernel_vector.T)
        if rank(enlarged) > current.rows:
            current = enlarged

    if current.rows != q or rank(current) != q:
        raise ArithmeticError("Could not lift the compressed subspace to the requested row rank")
    return current


def verify_observer(A: Matrix, C: Matrix, L: Matrix, independent_of_output=False):
    CA = C * A
    LA = L * A
    base = L.col_join(CA).col_join(C)
    extended = LA.col_join(L).col_join(CA).col_join(C)
    base_rank = rank(base)
    extended_rank = rank(extended)
    condition_5a = base_rank == extended_rank

    pencil = (lam * L - LA).col_join(CA).col_join(C)
    smith = smith_normal_form(pencil, domain=QQ.poly_ring(lam))
    diagonal = [
        Poly(smith[i, i], lam, domain=QQ)
        for i in range(min(pencil.shape))
    ]
    nonzero = [factor for factor in diagonal if not factor.is_zero]
    normal_rank = len(nonzero)
    condition_5b = (
        normal_rank == base_rank
        and all(factor.degree() == 0 for factor in nonzero)
    )

    output_rank = rank(C)
    output_independent = rank(C.col_join(L)) == output_rank + L.rows
    return {
        "rank_base": base_rank,
        "rank_extended": extended_rank,
        "condition_5a": condition_5a,
        "pencil_normal_rank": normal_rank,
        "condition_5b_all_finite_complex_lambda": condition_5b,
        "smith_nonzero_invariant_factors": [str(f.as_expr()) for f in nonzero],
        "rank_L": rank(L),
        "output_independent": output_independent,
        "requested_output_independence": independent_of_output,
    }


# ---------------------------------------------------------------------------
# High-level DEC / OPT / FIND API
# ---------------------------------------------------------------------------
