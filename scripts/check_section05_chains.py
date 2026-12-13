"""Exact small-instance checks for 05.04.03–04. Run with Python and SymPy."""
from itertools import combinations, count
from sympy import Matrix, eye, zeros, symbols, gcd

x = symbols("x")


def kernel(M):
    cols = M.nullspace()
    return Matrix.hstack(*cols) if cols else zeros(M.cols, 0)


def minors_gcd(M, size):
    # Test the ideal of minors directly, independent of the greedy proof.
    g = 0
    for rows in combinations(range(M.rows), size):
        for cols in combinations(range(M.cols), size):
            g = gcd(g, M.extract(rows, cols).det())
            if g == 1:
                return g
    return g


def unit(g):
    return g != 0 and not g.has(x)


def curve(B):
    for t in count():
        yield B * Matrix([t**i for i in range(B.cols)])


def solve(Z, T, Q, verify=False):
    """Input row spaces T and Q, return (minimum dimension, chain lengths, U basis)."""
    R = Matrix.vstack(*[T * Z**i for i in range(Z.rows)])
    R = Matrix.vstack(*R.rowspace()) if R.rank() else zeros(0, Z.rows)
    m = R.rows
    if R.col_join(Q).rank() != m:
        return None
    if Q.rank() == 0:
        return 0, [], zeros(0, Z.rows)
    pivots = R.rref()[1]
    right = eye(Z.rows)[:, list(pivots)] * R[:, list(pivots)].inv()
    A, t, q = R * Z * right, T * right, Q * right
    K = kernel(t)
    C = (x * eye(m) - A) * K
    bound = m - q.rank()
    B = {}
    constraints = q
    for d in range(1, bound + 1):
        B[d] = kernel(constraints)
        constraints = Matrix.vstack(constraints, t * A**(d-1), q * A**d)

    P, tails = C, K
    chain_cols, lengths = [], []
    limit = bound
    while limit and P.cols < m:
        d = min(limit, bound - sum(lengths))
        while d:
            N, end = B[d], A**(d-1)
            size = P.cols + 1
            if (tails.row_join(end * N).rank() < size or
                    not unit(minors_gcd(C.row_join(N), size))):
                d -= 1
                continue
            v = next(z for z in curve(N)
                     if P.subs(x, 0).row_join(z).rank() == size
                     and tails.row_join(end * z).rank() == size)
            bad = minors_gcd(P.row_join(v), size)
            if not unit(bad):
                if C.row_join(N).rank() == size:
                    d -= 1
                    continue
                w = next(z for z in curve(N)
                         if P.row_join(v).row_join(z).rank() == size + 1
                         and unit(gcd(bad, minors_gcd(P.row_join(z), size))))
                v = next(v + i*w for i in range(K.cols + 2)
                         if tails.row_join(end * (v+i*w)).rank() == size
                         and unit(minors_gcd(P.row_join(v+i*w), size)))
            P = P.row_join(v)
            tails = tails.row_join(end*v)
            chain_cols.extend(A**i * v for i in range(d))
            lengths.append(d)
            break
        limit = d
    L = Matrix.hstack(*chain_cols) if chain_cols else zeros(m, 0)
    U = kernel(L.T).T * R
    assert U.rows == m - sum(lengths)
    assert U.col_join(Q).rank() == U.rows
    rank = U.col_join(T).rank()
    assert Matrix.vstack(U, T, U*Z).rank() == rank
    assert unit(minors_gcd((x*U - U*Z).col_join(T), rank))

    if verify:
        # Enumerate all nonincreasing length lists, with independent symbolic
        # coefficients for each head. Never reuse a greedy head in this test.
        def enumerate_lists(ds, heads, ends):
            for d in range(1, min(ds[-1] if ds else bound, bound-sum(ds)) + 1):
                if not B[d].cols:
                    continue
                z = B[d] * Matrix(symbols(f"u{len(ds)}_0:{B[d].cols}"))
                E = ends.row_join(A**(d-1)*z)
                if E.rank() < E.cols:
                    continue
                H = heads.row_join(z)
                if unit(minors_gcd(H, H.cols)):
                    seq = ds + [d]
                    assert len(seq) <= len(lengths) and all(
                        i <= j for i, j in zip(seq, lengths)), (seq, lengths, Z, T, Q)
                    if E.cols < m:
                        enumerate_lists(seq, H, E)
        enumerate_lists([], C, K)
    return U.rows, lengths, U


if __name__ == "__main__":
    cases = 0
    for blocks in [(1,), (2,), (1, 1), (3,), (2, 1), (1, 1, 1),
                   (4,), (3, 1), (2, 2), (2, 1, 1)]:
        m = sum(blocks)
        Z, T = zeros(m), zeros(len(blocks), m)
        pos = 0
        for i, length in enumerate(blocks):
            for j in range(pos+1, pos+length):
                Z[j, j-1] = 1
            pos += length
            T[i, pos-1] = 1
        for mask in range(1, 2**m):
            Q = eye(m)[[i for i in range(m) if mask & (1 << i)], :]
            solve(Z, T, Q, verify=True)
            cases += 1
        for Q in [Matrix([[1]*m]), Matrix([[(-1)**i for i in range(m)]])]:
            solve(Z, T, Q, verify=True)
            cases += 1
    # Non-coordinate systems, including a proper reachable subspace.
    for Z, T, Q in [
        (Matrix([[1,2,0],[1,0,1],[0,1,1]]), Matrix([[1,0,0],[0,1,1]]), Matrix([[0,1,2]])),
        (Matrix([[0,1,0],[0,0,0],[0,0,2]]), Matrix([[1,0,0]]), Matrix([[0,1,0]])),
        (Matrix([[0,0,0],[0,0,0],[1,1,0]]), Matrix([[0,0,1]]), Matrix([[1,1,0]])),
    ]:
        solve(Z, T, Q, verify=True)
        cases += 1
    Z = zeros(4)
    Z[1, 0] = Z[2, 1] = Z[3, 2] = 1
    assert solve(Z, eye(4)[3, :], eye(4)[1:3, :])[0] == 4
    assert solve(zeros(2), eye(2)[0, :], eye(2)[1, :]) is None
    assert solve(zeros(2), eye(2)[0, :], zeros(0, 2))[0] == 0
    print(f"{cases} symbolic comparisons and 3 boundary checks passed")
