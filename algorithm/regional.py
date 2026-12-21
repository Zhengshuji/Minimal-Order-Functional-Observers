"""Regional rank minimization for rational A, C, L0."""
from math import prod
import sympy as sp
import z3

from algorithm.shared.sympy_linear_algebra import columns
from algorithm.Section06_Kronecker.Subsection03_RowSlotComplexity.r06_03_01_min_order import solve_row_slots


def _layer(A, N, L0, q, allowed, timeout_ms, complex_rows):
    solver = z3.SolverFor("QF_NRA")
    solver.set(timeout=timeout_ms)
    variables = {}

    def unknown(name):
        x, y = sp.symbols(name + "_r " + name + "_i", real=True)
        variables[x], variables[y] = z3.Real(str(x)), z3.Real(str(y))
        return x + sp.I*y

    def polynomial(p):
        if p in variables:
            return variables[p]
        if p.is_Rational:
            return z3.RealVal(str(p))
        if p.is_Add:
            return sum(map(polynomial, p.args))
        if p.is_Mul:
            return prod(map(polynomial, p.args))
        if p.is_Pow and p.exp.is_Integer and p.exp > 0:
            return polynomial(p.base) ** int(p.exp)
        raise ValueError(p)

    def vanish(p):
        for part in sp.expand(p).as_real_imag():
            if part != 0:
                solver.add(polynomial(part) == 0)

    def free(i, j):
        entry = unknown(f"R{i}_{j}")
        return entry if complex_rows else entry.as_real_imag()[0]

    R = sp.Matrix(q-L0.rows, A.rows, free)
    L = L0.col_join(R)
    F = sp.Matrix(q, q, lambda i,j: unknown(f"F{i}_{j}"))
    for entry in L*(A*N) - F*(L*N):
        vanish(entry)
    # Compare coefficients of det(tI-F) with the product of linear factors.
    coeffs = [sp.S.One]
    for i in range(q):
        root = unknown(f"w{i}")
        solver.add(allowed(*map(polynomial, root.as_real_imag())))
        coeffs = [a-root*b for a,b in zip(coeffs+[0], [0]+coeffs)]
    for a,b in zip(F.charpoly().all_coeffs(), coeffs):
        vanish(a-b)
    result = solver.check()
    if result != z3.sat:
        return str(result), solver.reason_unknown() if result == z3.unknown else None
    model = solver.model()

    def value(expr):
        return tuple(model.eval(polynomial(p), model_completion=True).sexpr()
                     for p in expr.as_real_imag())

    return "sat", {name: [[value(x) for x in row] for row in mat.tolist()]
                   for name, mat in (("L", L), ("F", F))}


def solve_regional(A, C, L0, region="hurwitz", timeout_ms=0, *, complex_rows=False):
    """Return exact witnesses as pairs of SMT-LIB real expressions.

    A custom predicate allowed(x,y) must describe a NONEMPTY allowed set
    using quantifier-free real polynomial constraints with rational constants.
    """
    n = A.rows
    if A.cols != n or C.cols != n or L0.cols != n:
        raise ValueError("Incompatible dimensions")
    if any(not x.is_Rational for M in (A,C,L0) for x in M):
        raise ValueError("Expected rational input")
    allowed = region if callable(region) else {
        "hurwitz": lambda x,y: x < 0,
        "weak": lambda x,y: x <= 0,
        "schur": lambda x,y: x*x+y*y < 1,
    }[region]
    if callable(region):
        check = z3.SolverFor("QF_NRA")
        check.set(timeout=timeout_ms)
        check.add(allowed(*z3.Reals("allowed_x allowed_y")))
        verdict = check.check()
        if verdict == z3.unsat:
            raise ValueError("Empty allowed set: use the full-spectrum solver")
        if verdict == z3.unknown:
            return dict(status="unknown", reason=check.reason_unknown(),
                        stage="allowed_set")
    pinned = L0
    indices = list(pinned.T.rref()[1])
    L0 = pinned.extract(indices, range(n))
    def optimal(q, L, **certificate):
        fixed = [[(z3.RealVal(str(x)).sexpr(), "0.0") for x in row]
                 for row in pinned.tolist()]
        rows = fixed + L[L0.rows:]
        return dict(report, status="optimal", order=q, row_count=len(rows),
                    L=rows, **certificate)

    N = columns(n, C.col_join(C*A).nullspace())
    H, G = L0*N, L0*A*N
    lower = L0.rows + H.col_join(G).rank() - H.rank()
    if L0.rows:
        _, full = solve_row_slots(A,C,L0)
    else:
        full = L0
    upper = full.rows if full is not None else None
    report = dict(lower=lower, full_order=upper, layers=[], basis_indices=indices)
    for q in range(lower, upper if upper is not None else n+1):
        status, data = _layer(A,N,L0,q,allowed,timeout_ms,complex_rows)
        report["layers"].append((q,status))
        if status == "unknown":
            return dict(report, status=status, unresolved=q, reason=data)
        if status == "sat":
            return optimal(q, **data)
    if full is None:
        return dict(report, status="infeasible")
    return optimal(upper, [[(z3.RealVal(str(x)).sexpr(), "0.0") for x in row]
                           for row in full.tolist()])
