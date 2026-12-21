"""Minimum admissible projection for Re(lambda)>=0, dim T <= 1."""
import sympy as sp
import z3


def _basis(M):
    return M.extract(list(M.T.rref()[1]), range(M.cols))


def _closure(rows, A):
    B = _basis(rows)
    while True:
        C = _basis(B.col_join(B*A))
        if C.rows == B.rows:
            return B
        B = C


def _right(B):
    return B.T * (B*B.T).inv()


def _hurwitz(coeff):
    # Monic, descending coefficients. Leading Hurwitz determinants.
    n = len(coeff)-1
    H = sp.Matrix(n, n, lambda i,j: coeff[2*j-i+1]
                  if 0 <= 2*j-i+1 <= n else 0)
    return all(H[:i,:i].det() > 0 for i in range(1,n+1))


def _stable_member(coeff, params, timeout):
    """Linear coefficient family. Return rational witness for strict inequalities."""
    if not params:
        return ("sat", {}) if _hurwitz(coeff) else ("unsat", None)
    solver = z3.SolverFor("QF_NRA")
    solver.set(timeout=timeout)
    symbols = {p:z3.Real(str(p)) for p in params}

    def linear(expr):
        return sum(z3.RealVal(str(c))*symbols.get(p, 1)
                   for p,c in sp.expand(expr).as_coefficients_dict().items())

    a = [linear(c) for c in coeff]
    n = len(a)-1
    # Positive Gaussian pivots without symbolic determinants.
    H = [[a[2*j-i+1] if 0 <= 2*j-i+1 <= n else z3.RealVal(0)
          for j in range(n)] for i in range(n)]
    for k in range(n):
        solver.add(H[k][k] > 0)
        for i in range(k+1,n):
            for j in range(k+1,n):
                x = z3.Real(f"h_{k}_{i}_{j}")
                solver.add(H[k][k]*x == H[k][k]*H[i][j]-H[i][k]*H[k][j])
                H[i][j] = x
    status = solver.check()
    if status != z3.sat:
        return str(status), None
    model = solver.model()
    digits = 8
    while True:
        values = {}
        for p,x in symbols.items():
            v = model.eval(x, model_completion=True)
            if z3.is_algebraic_value(v):
                v = v.approx(digits)
            values[p] = sp.Rational(v.numerator_as_long(), v.denominator_as_long())
        if _hurwitz([c.subs(values) for c in coeff]):
            return "sat", values
        digits *= 2


def minimum_projection(A, C, L0, timeout_ms=0):
    """Return omega and a row basis U in coordinates of the returned N."""
    n = A.rows
    if A.cols != n or C.cols != n or L0.cols != n:
        raise ValueError("Incompatible dimensions")
    if any(not x.is_Rational for M in (A,C,L0) for x in M):
        raise ValueError("Expected rational matrices")
    cols = C.col_join(C*A).nullspace()
    N = sp.Matrix.hstack(*cols) if cols else sp.zeros(n,0)
    T = _basis(C*A*A*N)
    if T.rows > 1:
        return dict(status="unsupported", channels=T.rows)
    Q = _basis((L0*N).col_join(L0*A*N))
    Z = _right(N.T).T*A*N
    R = _closure(T,Z)
    W = _basis(R.col_join(_closure(Q,Z)))
    m = W.rows
    J = _right(W)
    M = W*Z*J
    if not _hurwitz(M[R.rows:,R.rows:].charpoly().all_coeffs()):
        return dict(status="infeasible")
    report = dict(N=N, channels=T.rows, layers=[])
    best = W
    if not T.rows:
        return dict(report, status="optimal", omega=m, U=W)
    t = T*J
    Qc = Q*J
    powers = [sp.eye(m)]
    for _ in range(m):
        powers.append(powers[-1]*M)
    a = M.charpoly().all_coeffs()

    def check(d):
        # d is the dimension of the annihilator in W.
        rows = sp.Matrix.vstack(*[Qc*powers[i] for i in range(d)],
                                *[t*powers[i] for i in range(d)])
        rhs = sp.zeros(rows.rows,1)
        rhs[-1,0] = 1
        sol = sp.linsolve((rows,rhs))
        if sol == sp.EmptySet:
            return "unsat", None
        v = sp.Matrix(next(iter(sol)))
        moments = [(t*P*v)[0] for P in powers]
        coeff = [sp.expand(sum(a[j]*moments[i-j] for j in range(i+1)))
                 for i in range(d-1,m)]
        status, values = _stable_member(coeff, v.free_symbols, timeout_ms)
        if status != "sat":
            return status, None
        v = v.subs(values)
        chain = sp.Matrix.hstack(*[powers[i]*v for i in range(d)])
        basis = chain.T.nullspace()
        U = sp.Matrix.hstack(*basis).T*W if basis else sp.zeros(0,N.cols)
        return "sat", U

    lo,hi = 0,m-Q.rows
    while lo < hi:
        mid = (lo+hi+1)//2
        status, U = check(mid)
        report["layers"].append((m-mid,status))
        if status == "unknown":
            return dict(report, status=status, bounds=(m-hi,m-lo), U=best)
        if status == "sat":
            lo,best = mid,U
        else:
            hi = mid-1
    return dict(report, status="optimal", omega=m-lo, U=best)


def minimum_order(A, C, L0, timeout_ms=0):
    """Compute minimum rank, not a lifted design. U is a projection witness."""
    report = minimum_projection(A,C,L0,timeout_ms)
    if report["status"] != "optimal":
        return report
    N,U = report["N"],report["U"]
    w = U.rows
    P = _basis(L0)
    H,G = P*N,P*A*N
    p = H.rank()
    base = P.rows+w-p
    T = _basis(C*A*A*N)
    if not T.rows or U.col_join(T).rank() > w:
        return dict(report,order=base,extra=0)
    if H.row_join(G).rank() > p:
        return dict(report,order=base,extra=0)
    indices = list(H.T.rref()[1])
    H1 = H.extract(indices,range(N.cols))
    G1 = G.extract(indices,range(N.cols))
    V = _basis(H1.col_join(U))
    J = _right(V)
    Z = _right(N.T).T*A*N
    F = G1.col_join(V[p:,:]*Z)*J
    y = sp.Matrix(w-p,1,lambda i,j: sp.Symbol(f"gain_{i}"))
    # Rank-one update: interpolate each coefficient at zero and unit gains.
    initial = coeff = F.charpoly().all_coeffs()
    for i in range(w-p):
        E = sp.zeros(w,1)
        E[p+i,0]=1
        c1 = (F+E*T*J).charpoly().all_coeffs()
        coeff = [a+y[i]*(v-u) for a,v,u in zip(coeff,c1,initial)]
    status,_ = _stable_member(coeff,y.free_symbols,timeout_ms)
    if status == "unknown":
        return dict(report,status=status,bounds=(base,base+1))
    extra = int(status == "unsat")
    return dict(report,order=base+extra,extra=extra)
