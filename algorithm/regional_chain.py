"""Exact closed-right-half-plane chain algorithms (06.01.05–06.01.06).

solve_hurwitz decides one polynomial family. solve_pair_hurwitz optimizes
the original rank via row pairs. solve_chain_hurwitz also reports projection
bounds and tries a direct lift first. Both use rational arithmetic.
"""
from itertools import combinations
import sympy as s


def _in_span(basis, vectors):
    return basis.row_join(vectors).rank() == basis.rank()


def tight_polynomial(A, K, B, lengths, heads=None):
    """Return (spectral variable, scalar polynomial, required degree, heads).

    K and B are bases in X'. Caller supplies the quotient of 06.01.01.
    Optional polynomial heads restrict the search to that specific family.
    """
    m, h = K.shape
    lengths = tuple(lengths)
    if (A.shape != (m, m) or B.rows != m or K.rank() != h
            or B.rank() != B.cols or not lengths
            or any(type(d) is not int or d < 1 for d in lengths)
            or list(lengths) != sorted(lengths, reverse=True)
            or any(not x.is_Rational for M in (A, K, B) for x in M)):
        raise ValueError("Expected rational bases and positive descending lengths")
    spaces = {1: B}
    for d in range(2, lengths[0] + 1):
        spaces[d] = _next_space(A, K, B, spaces[d-1])
    t = s.Dummy("lambda")
    G = (t*s.eye(m)-A)*K
    pool = G.row_join(spaces[lengths[-1]])
    pivots = pool.rref()[1]
    r = h + len(lengths)
    if len(pivots) != r:
        raise ValueError("Prefix is not tight")
    if heads is None:
        cols = []
        for j, d in enumerate(lengths):
            N = spaces[d]
            cols.append(N*s.Matrix(N.cols, 1, lambda i, _: s.Symbol(f"x{j}_{i}", real=True)))
        heads = s.Matrix.hstack(*cols)
    if heads.shape != (m, len(lengths)):
        raise ValueError("Wrong number or dimension of heads")
    for i, d in enumerate(lengths):
        if not _in_span(spaces[d], heads[:, i]):
            raise ValueError("Head outside allowed space")
    ref = pool[:, list(pivots)]
    divisor = s.S.Zero
    chosen = None
    top = -1
    for rows in combinations(range(m), r):
        minor = ref[list(rows), :].det()
        if s.degree(minor, t) > top:
            chosen = (list(rows), minor)
            top = s.degree(minor, t)
        divisor = s.gcd(divisor, minor)
        if top == h and not divisor.has(t):
            break
    rows, minor = chosen
    scalar = s.cancel(G.row_join(heads)[rows, :].det()*divisor/minor)
    p = s.Poly(scalar, t)
    degree = h - sum(d-1 for d in lengths) - s.degree(minor, t) + s.degree(divisor, t)
    return t, p.as_expr(), int(degree), heads


def _strict_linear(forms, variables):
    """Fourier-Motzkin with rational back substitution, forms > 0."""
    if not variables:
        return {} if all(f > 0 for f in forms) else None
    x = variables[-1]
    lower, upper, rest = [], [], []
    for f in forms:
        a = f.coeff(x)
        if not a:
            rest.append(f)
        else:
            (lower if a > 0 else upper).append(s.expand(x-f/a))
    rest.extend(s.expand(u-l) for u in upper for l in lower)
    point = _strict_linear(rest, variables[:-1])
    if point is None:
        return None
    lo = max((f.subs(point) for f in lower), default=None)
    hi = min((f.subs(point) for f in upper), default=None)
    point[x] = ((lo+hi)/2 if lo is not None and hi is not None
                else lo+1 if lo is not None else hi-1 if hi is not None else s.S.Zero)
    return point


def _hurwitz(poly):
    a = poly.all_coeffs()
    n = len(a)-1
    H = s.Matrix(n, n, lambda i, j: a[2*j-i+1] if 0 <= 2*j-i+1 <= n else 0)
    return [a[0]] + [s.expand(H[:i, :i].det()) for i in range(1, n+1)]


def _open_samples(forms, variables):
    """One rational point per open cylindrical cell. Inputs over QQ."""
    if not variables:
        yield {}
        return
    x = variables[-1]
    factors = set()
    for f in forms:
        if f.free_symbols:
            factors.update(g for g, _ in s.factor_list(f, *variables)[1])
    active = [g for g in factors if g.has(x)]
    projected = [g for g in factors if not g.has(x)]
    for g in active:
        projected.extend([s.Poly(g, x).LC(), s.discriminant(g, x)])
    projected.extend(s.resultant(g, h, x) for g, h in combinations(active, 2))
    for base in _open_samples(projected, variables[:-1]):
        product = s.prod((g.subs(base) for g in active), start=s.S.One)
        roots = s.Poly(product, x, domain=s.QQ).intervals(sqf=True)
        if not roots:
            yield {**base, x: s.S.Zero}
            continue
        # Refine all touching intervals before sampling the inner sectors.
        eps = s.S.One
        while any(b >= c for (_, b), (c, _) in zip(roots, roots[1:])):
            eps /= 2
            roots = s.Poly(product, x, domain=s.QQ).intervals(sqf=True, eps=eps)
        yield {**base, x: roots[0][0]-1}
        for (_, left), (right, _) in zip(roots, roots[1:]):
            yield {**base, x: (left+right)/2}
        yield {**base, x: roots[-1][1]+1}


def solve_hurwitz(family, *, nonlinear=True):
    """Decide a polynomial family by strict inequalities and open-cell sampling."""
    t, expr, degree, heads = family
    p = s.Poly(expr, t)
    if p.is_zero or p.degree() != degree:
        return {"status": "unsat"}
    variables = sorted(heads.free_symbols, key=s.default_sort_key)
    for v in heads:
        if variables:
            s.Poly(v, *variables, domain=s.QQ)
        elif not v.is_Rational:
            raise ValueError("Rational polynomial heads required")
    if variables:
        fixed = s.Poly(s.gcd_list(s.Poly(expr, *variables).coeffs()), t).monic()
        if not all(x > 0 for x in _hurwitz(fixed)):
            return {"status": "unsat"}
        p = s.Poly(s.cancel(expr/fixed.as_expr()), t)
    pending = []
    for sign in (1, -1):
        q = p if sign == 1 else -p
        forms = _hurwitz(q)
        # For quadratic polynomials with positive leading coefficient,
        # positivity of the remaining two coefficients is equivalent.
        if q.degree() <= 2:
            forms = q.all_coeffs()
        if any(not f.free_symbols and f <= 0 for f in forms):
            continue
        if variables and any(s.Poly(f, *variables).total_degree() > 1 for f in forms):
            if not nonlinear:
                pending.append(forms)
                continue
            point = next((v for v in _open_samples(forms, variables)
                          if all(f.subs(v) > 0 for f in forms)), None)
        else:
            point = _strict_linear(forms, variables)
        if point is not None:
            witness = s.Poly(expr.subs(point), t)
            if witness.LC() < 0:
                witness = -witness
            if witness.degree() != degree or not all(v > 0 for v in _hurwitz(witness)):
                raise ArithmeticError("Witness failed verification")
            return {"status": "sat", "heads": heads.subs(point), "point": point}
    return ({"status": "unknown", "positive_branches": pending} if pending
            else {"status": "unsat"})


def _no_bad_root(M, size, t):
    """The size-minors have no common closed-right-half-plane zero."""
    if size == 0:
        return True
    g = s.S.Zero
    for rows in combinations(range(M.rows), size):
        for cols in combinations(range(M.cols), size):
            g = s.gcd(g, M.extract(rows, cols).det())
            if not g.has(t) and g != 0:
                return True
    return g != 0 and all(v > 0 for v in _hurwitz(s.Poly(g, t).monic()))


def _next_space(A, K, B, prev):
    m, h = K.shape
    constraints = B.row_join(-K).row_join(s.zeros(m, prev.cols)).col_join(
        (A*B).row_join(s.zeros(m, h)).row_join(-prev))
    cols = [B*w[:B.cols, :] for w in constraints.nullspace()]
    return s.Matrix.hstack(*cols) if cols else s.zeros(m, 0)


def _check_chain(A, K, lengths, V):
    t = s.Dummy("t")
    tails = [A**(d-1)*V[:, i] for i, d in enumerate(lengths)]
    size = K.cols+len(lengths)
    return (s.Matrix.hstack(K, *tails).rank() == size and
            _no_bad_root(((t*s.eye(A.rows)-A)*K).row_join(V), size, t))


def solve_projection(A, K, B):
    """Exact real Hurwitz minimum projection on rational quotient X'.

    Assumes the entrance and quotient construction in 06.01.01.
    Returns annihilator columns L in X'; lift through M before taking dual.
    """
    from itertools import product, count
    m, h = K.shape
    if (A.shape != (m, m) or B.rows != m or K.rank() != h
            or B.rank() != B.cols or any(not x.is_Rational for M in (A,K,B) for x in M)):
        raise ValueError("Rational quotient bases required")
    t = s.Dummy("t")
    G = (t*s.eye(m)-A)*K
    if not _no_bad_root(G, h, t):
        raise ValueError("Quotient fails forbidden-point injectivity")
    spaces, capacity, generic = {}, {}, {}
    N = B
    for d in range(1, m+1):
        if not N.cols:
            break
        spaces[d] = N
        P = G.row_join(N)
        generic[d] = P.rank()-h
        cap = min(generic[d], K.row_join(A**(d-1)*N).rank()-h)
        while cap and not _no_bad_root(P, h+cap, t):
            cap -= 1
        capacity[d] = cap
        N = _next_space(A, K, B, N)
    if N.cols:
        raise ValueError("Remove the invariant core before chain selection")

    empty = s.zeros(m, 0)
    best = ((), empty)
    records = {(0, m): best}
    for i in range(m+1):
        for (j, u), (prefix, old) in list(records.items()):
            if j != i:
                continue
            # Explore length choices only until the next tight state.
            stack = [prefix]
            tail = prefix
            while stack:
                seq = stack.pop()
                if sum(seq) > sum(tail):
                    tail = seq
                k = len(seq)+1
                for d in range(1, min(seq[-1] if seq else u, m-sum(seq))+1):
                    if capacity.get(d, 0) < k:
                        break
                    new = seq+(d,)
                    if generic[d] > k:
                        stack.append(new)
                        continue
                    if sum(new) <= sum(records.get((k,d), ((), empty))[0]):
                        continue
                    cols = [old]
                    for index in range(i, k):
                        basis = spaces[new[index]]
                        coeff = s.Matrix(basis.cols, 1, lambda l, _: s.Symbol(
                            f"v{index}_{l}", real=True))
                        cols.append(basis*coeff)
                    trial = s.Matrix.hstack(*cols)
                    if i == 0 and new[0] == d:
                        # All tails form a basis of the same quotient image.
                        N = spaces[d]
                        T = K.row_join(A**(d-1)*N)
                        piv = [p-h for p in T.rref()[1] if p >= h]
                        trial = N[:, piv]
                        for z, w in enumerate(T.nullspace()):
                            trial += N*w[h:, :]*s.Matrix(1, k, lambda _, l:
                                s.Symbol(f"u{z}_{l}", real=True))
                    ans = solve_hurwitz(tight_polynomial(A, K, B, new, trial))
                    if ans["status"] == "sat":
                        if not _check_chain(A, K, new, ans["heads"]):
                            raise ArithmeticError("Failed tight certificate")
                        records[k,d] = new, ans["heads"]
                    elif ans["status"] != "unsat":
                        raise ArithmeticError("Unresolved tight segment")
            if sum(tail) <= sum(best[0]):
                continue
            V = old
            for index in range(i, len(tail)):
                basis = spaces[tail[index]]
                # Strict feasibility is open. Scale a rational head to integers.
                for radius in count(1):
                    for c in product(range(-radius, radius+1), repeat=basis.cols):
                        if max(map(abs, c)) != radius:
                            continue
                        candidate = V.row_join(basis*s.Matrix(c))
                        if _check_chain(A, K, tail[:index+1], candidate):
                            V = candidate
                            break
                    else:
                        continue
                    break
            best = tail, V
    lengths, V = best
    L = s.Matrix.hstack(empty, *(A**k*V[:, j] for j, d in enumerate(lengths)
                                for k in range(d)))
    if L.rank() != sum(lengths) or not _check_chain(A, K, lengths, V):
        raise ArithmeticError("Failed projection certificate")
    return dict(omega=m-L.cols, lengths=lengths, heads=V, annihilator=L,
                capacity=capacity, generic=generic)



def _basis(m, cols):
    return s.Matrix.hstack(s.zeros(m, 0), *cols)


def _right_inverse(Q):
    E = s.eye(Q.cols)[:, list(Q.rref()[1])]
    return E*(Q*E).inv()


def _compression(A, C, L0):
    n = A.rows
    if (A.cols != n or C.cols != n or L0.cols != n
            or any(not x.is_Rational for M in (A, C, L0) for x in M)):
        raise ValueError("Expected compatible rational matrices")
    N = _basis(n, C.col_join(C*A).nullspace())
    Z = _right_inverse(N.T).T*A*N
    T = _basis(n, N.T.nullspace()).T*A*N
    H, G = L0*N, L0*A*N
    return N, Z, T, H, G


def _minimum_space(Z, T, pinned):
    """Minimize a row space containing pinned, with directions row(T)."""
    k = Z.rows
    K = _basis(k, T.nullspace())
    B = _basis(k, pinned.nullspace())
    D = T.col_join(pinned)
    while True:
        larger = D.col_join(D*Z)
        if larger.rank() == D.rank():
            break
        D = larger[list(larger.T.rref()[1]), :]
    Q = D[list(D.T.rref()[1]), :]
    J = _right_inverse(Q)
    Zq = Q*Z*J
    Kq = _basis(Q.rows, (Q*K).columnspace())
    Bq = _basis(Q.rows, (Q*B).columnspace())
    t = s.Dummy("t")
    if not _no_bad_root((t*s.eye(Q.rows)-Zq)*Kq, Kq.cols, t):
        return {"status": "infeasible"}
    result = solve_projection(Zq, Kq, Bq)
    U = _basis(Q.rows, result["annihilator"].T.nullspace()).T*Q
    W = U.col_join(T)
    if (U.rank() != result["omega"] or not _in_span(U.T, pinned.T)
            or not _in_span(W.T, (U*Z).T)
            or not _no_bad_root((t*U-U*Z).col_join(T), W.rank(), t)):
        raise ArithmeticError("Recovered projection failed original-space checks")
    return dict(result, status="projection_optimal", U=U, quotient=Q)


def project_hurwitz(A, C, L0):
    """Compute a minimum real Hurwitz projection from rational original data."""
    N, Z, T, H, G = _compression(A, C, L0)
    result = _minimum_space(Z, T, H.col_join(G))
    if result["status"] == "infeasible":
        return result
    U = result["U"]
    t = s.Dummy("t")
    c = H.rank()
    while c and not _no_bad_root(t*H-G, c, t):
        c -= 1
    r = U.rows-c
    rho = (t*H-G).rank()
    return dict(result, status="projection_optimal", U=U, N=N, c=c, rho=rho,
                free_bounds=(r, r+int(r > 0 and rho == c)))



def solve_chain_hurwitz(A, C, L0, timeout_ms=0):
    """Try a canonical lift, then optimize the pair space. No Z3 layer remains."""
    if timeout_ms:
        import warnings
        warnings.warn("timeout_ms applied only to the retired Z3 layer; "
                      "the exact chain solver has no timeout", stacklevel=2)
    report = project_hurwitz(A, C, L0)
    if report["status"] == "infeasible":
        return report
    U, N = report["U"], report["N"]
    H = L0*N
    lo, hi = report["free_bounds"]
    b = L0.rank()
    t = s.Dummy("t")
    # Construct one particular lift of a basis complement, with no claim
    # that this particular choice is sufficient in a critical layer.
    piv = H.col_join(U).T.rref()[1]
    V = U[[i-H.rows for i in piv if i >= H.rows], :]
    if V.rows == lo:
        F = _basis(N.cols, U.nullspace())
        P = N.row_join(A*N*F)
        Y = V.row_join(s.zeros(V.rows, F.cols))
        cols = list(P.rref()[1])
        R = Y[:, cols]*_right_inverse(P[:, cols].T).T
        L = L0.col_join(R)
        if (R*P == Y and L.rank() == b+lo and
                _no_bad_root(t*L*N-L*A*N, U.rows, t)):
            return dict(report, status="optimal", order=b+lo, L=L, R=R,
                        witness_U=U, method="basis_lift")
    pair = solve_pair_hurwitz(A, C, L0)
    if pair["status"] != "optimal" or not lo <= pair["R"].rows <= hi:
        raise ArithmeticError("Pair and projection certificates disagree")
    return dict(report, order=pair["order"], L=pair["L"], R=pair["R"],
                status="optimal", method="pair_chain", pair=pair,
                witness_U=pair["witness_U"])


def solve_pair_hurwitz(A, C, L0):
    """Direct minimum order on row-pair coordinates, without projection search."""
    N, _, _, H, G = _compression(A, C, L0)
    M = N.row_join(A*N)
    indices = list(M.T.rref()[1])
    E = M[indices, :]
    k = N.cols
    P, S = E[:, :k], E[:, k:]
    # h = x P, v = x S.  Z P = S, directions are ker(P^T).
    Z = S*_right_inverse(P.T).T
    T = _basis(E.rows, P.T.nullspace()).T
    pinned = H.row_join(G)*_right_inverse(E)
    result = _minimum_space(Z, T, pinned)
    if result["status"] == "infeasible":
        return result
    W = result.pop("U")
    w = result.pop("omega")
    piv = pinned.col_join(W).T.rref()[1]
    extra = W[[i-pinned.rows for i in piv if i >= pinned.rows], :]
    R = extra*s.eye(A.rows)[indices, :]
    L = L0.col_join(R)
    D = C.col_join(C*A)
    X, Y = L*N, L*A*N
    t = s.Dummy("t")
    order = L0.rank()+w-pinned.rank()
    if (R.rows != w-pinned.rank() or L.rank() != order or
            (L*M).rank() != w or R*M != extra*E or
            D.col_join(L).col_join(L*A).rank() != D.col_join(L).rank() or
            not _no_bad_root(t*X-Y, X.rank(), t)):
        raise ArithmeticError("Original rank conditions failed after pair lift")
    return dict(result, status="optimal", order=order, method="pair_chain",
                L=L, R=R, N=N, pair_basis=E, W=W, w=w, w0=pinned.rank(),
                witness_U=X[list(X.T.rref()[1]), :])
