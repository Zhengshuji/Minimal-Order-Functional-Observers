"""Exact real Hurwitz design for a single right block. Only SymPy is needed."""
import sympy as s


def _columns(vectors, rows):
    return s.Matrix.hstack(*vectors) if vectors else s.zeros(rows, 0)


def _coordinates(A, C):
    n = A.rows
    N = _columns(C.col_join(C*A).nullspace(), n)
    d = N.cols
    if not d or N.row_join(A*N).rank() != d+1:
        return None
    # N*y_(i+1) = A*N*y_i in state coordinates.
    pivots = list(N.T.rref()[1])
    left = N[pivots, :].inv()*s.eye(n)[pivots, :]
    Z = left*A*N
    power = s.eye(d)
    equations = s.zeros(0, d)
    for _ in range(d-1):
        equations = equations.col_join((A*N-N*Z)*power)
        power = Z*power
    seeds = equations.nullspace()
    if len(seeds) != 1:
        return None
    chain = [N*seeds[0]]
    for _ in range(d):
        chain.append(A*chain[-1])
    J = s.Matrix.hstack(*chain)
    return J if J.rank() == d+1 else None


def _minors(v):
    a = list(reversed(v))
    q = len(a)-1
    def entry(i, j):
        k = 2*j-i+1
        return a[k] if 0 <= k <= q else 0
    H = s.Matrix(q, q, entry)
    return [s.expand(H[:k, :k].det(method="bareiss")) for k in range(1, q+1)]


def _samples(poly, x):
    if not poly.has(x):
        yield s.S.Zero
        return
    roots = s.Poly(poly, x, domain=s.QQ).sqf_part()
    precision = s.S.One
    while True:
        boxes = [pair for pair, _ in roots.intervals(eps=precision)]
        if all(a[1] < b[0] for a, b in zip(boxes, boxes[1:])):
            break
        precision /= 2
    if not boxes:
        yield s.S.Zero
        return
    yield boxes[0][0]-1
    for a, b in zip(boxes, boxes[1:]):
        yield (a[1]+b[0])/2
    yield boxes[-1][1]+1


def _hyperplane(row):
    q = len(row)-1
    if not min(row) < 0 < max(row):
        return None
    eps = min(abs(a) for a in row if a)/(2**(q+1)*max(map(abs, row)))
    t = s.Symbol("t")
    for i in range(q+1):
        f = s.Poly((t+eps)**i*(1+eps*t)**(q-i), t)
        v = s.Matrix(f.all_coeffs()[::-1])
        value = row.dot(v)
        if not value:
            return v/v[-1]
        if i and value*previous < 0:
            w = abs(value)*last+abs(previous)*v
            return w/w[-1]
        previous, last = value, v
    raise ArithmeticError("sign change missing")


def solve_slice(M):
    """Rows constrain ascending coefficients. Return (status, monic vector)."""
    M = _columns(M.T.columnspace(), M.cols).T
    if not M.rows:
        return "yes", s.Matrix([s.binomial(M.cols-1, i) for i in range(M.cols)])
    if M.rows == 1:
        v = _hyperplane(M)
        return ("no", None) if v is None else ("yes", v)
    basis = M.nullspace()
    lead = next((v for v in basis if v[-1]), None)
    if lead is None:
        return "no", None
    if any(min(row) >= 0 or max(row) <= 0 for row in M.tolist()):
        return "no", None
    if len(basis) > 2:
        return "unknown", None
    v = lead/lead[-1]
    x = s.Symbol("x")
    for w in basis:
        if w != lead:
            v = v+x*(w-w[-1]*v)
    minors = _minors(v)
    if any(p == 0 for p in minors):
        return "no", None
    for a in _samples(s.prod(minors), x):
        if all(p.subs(x, a) > 0 for p in minors):
            return "yes", v.subs(x, a)
    return "no", None


def solve_single_block(A, C, L0):
    """Return optimal or a certified interval and feasible L, or unsupported."""
    A, C, L0 = map(s.Matrix, (A, C, L0))
    n = A.rows
    if any(M.cols != n or any(not x.is_Rational for x in M) for M in (A,C,L0)):
        raise ValueError("expected rational matrices with matching dimensions")
    J = _coordinates(A, C)
    if J is None:
        return {"status": "unsupported"}
    W0 = L0*J
    d = J.cols-1
    offset = L0.rank()-W0.rank()
    lower = W0.rank()
    trace = []
    for q in range(lower, d+2):
        if q == d+1:
            W = s.eye(d+1)
            break
        M = s.Matrix.vstack(*(W0[:, i:i+q+1] for i in range(d-q+1)))
        status, v = solve_slice(M)
        trace.append((q, status))
        if status == "no":
            lower = q+1
        elif status == "yes":
            B = s.zeros(d+1, d-q+1)
            for i in range(d-q+1):
                B[i:i+q+1, i] = v
            W = _columns(B.T.nullspace(), d+1).T
            break
    pivots = list(J.T.rref()[1])
    inverse = J[pivots, :].inv()*s.eye(n)[pivots, :]
    L = L0
    for row in W.rowspace():
        if (L*J).col_join(row).rank() > (L*J).rank():
            L = L.col_join(row*inverse)
    return {"status": "optimal" if lower == q else "bounded",
            "lower": lower+offset, "upper": q+offset,
            "L": L, "trace": trace}
