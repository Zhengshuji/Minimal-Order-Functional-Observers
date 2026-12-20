"""Exact regression for 03.06.01 and 03.06.02. Run with Python 3 and SymPy."""
from collections import Counter
from itertools import combinations_with_replacement, product
from sympy import Matrix, QQ, Symbol, diag, eye, zeros
from sympy.matrices.normalforms import smith_normal_form

x = Symbol("x")


def kernel(M):
    basis = M.nullspace()
    return Matrix.hstack(*basis) if basis else zeros(M.cols, 0)


def ranks(H):
    # Smith factors: nonzero count = normal rank, units = lower bound
    # for minimum rank; a root of the first nonunit attains that bound.
    S = smith_normal_form(H, domain=QQ.poly_ring(x))
    factors = [S[i, i] for i in range(min(S.shape)) if S[i, i] != 0]
    return len(factors), sum(int(not f.has(x)) for f in factors)


def direct(T, spaces, v):
    # Find one nonzero minor, then compute its polynomial coefficients
    # directly, without Vandermonde sampling or quotient spaces.
    rows = None
    columns = []
    for indices in product(*(range(B.cols) for B in spaces)):
        P = Matrix.hstack(T, *(B[:, i] for B, i in zip(spaces, indices)))
        if rows is None:
            pivots = P.T.rref()[1]
            if len(pivots) != P.cols:
                continue  # All minors vanish for this tuple.
            rows = list(pivots)
        f = P[rows, :].det().expand()
        columns.append([f.coeff(x, i) for i in range(v + 1)])
    assert rows is not None
    return Matrix(columns).rank() == 1


def block(T, B, D, v):
    def intersection(t):
        W = T.subs(x, t).row_join(B)
        return D * kernel(W.row_join(-D))[W.cols:, :]
    R = intersection(0)
    return all(R.row_join(intersection(t)).rank() == R.rank()
               for t in range(1, v + 1))


def block_single(T, B, D, v):
    """Corollary 3.14: compute R(0) once and test R(0) subset W(t)."""
    def intersection(t):
        W = T.subs(x, t).row_join(B)
        return D * kernel(W.row_join(-D))[W.cols:, :]
    R0 = intersection(0)
    return all(T.subs(x, t).row_join(B).row_join(R0).rank()
               == T.subs(x, t).row_join(B).rank()
               for t in range(1, v + 1))


def check(A, C, L, counts):
    n = A.rows
    M = C.col_join(L)
    O = Matrix.vstack(*(C * A**i for i in range(n)))
    assert M.rank() == M.rows and O.col_join(L).rank() == O.rank()
    U = kernel(O)
    N = kernel(C.col_join(C*A))
    V = U.row_join(N)
    V = V[:, list(V.rref()[1])[U.cols:]]
    T = U.row_join((x*eye(n) - A)*V)
    h, v = T.cols, V.cols
    J = n - C.rows - h - 1
    data = {}
    stack = zeros(0, n)
    for k in range(1, n + 1):
        stack = stack.col_join(M*A**(k-1))
        B = kernel(stack)
        rho = (C*A**k*B).rank()
        if not rho:
            break
        s, m = ranks(T.row_join(B))
        data[k] = B, rho, s-h, m-h
    for j in range(1, J+1):
        for ks in combinations_with_replacement(reversed(list(data)), j):
            spaces = [data[k][0] for k in ks]
            if any(min(data[k][1], data[k][3]) < i for i, k in enumerate(ks, 1)):
                continue
            tight = [i for i, k in enumerate(ks, 1) if data[k][2] == i]
            if not tight or tight[-1] != j:
                continue
            a = 0
            tests = []
            for b in tight:
                prev = spaces[a-1] if a else zeros(n, 0)
                tests.append(block(T, prev, spaces[b-1], v))
                assert block_single(T, prev, spaces[b-1], v) == tests[-1]
                counts["single"] += 1
                a = b
            result = direct(T, spaces, v)
            assert result == all(tests), (A, C, L, ks, tests)
            # Check the premise of the incremental rule independently.
            old_feasible = all(direct(T, spaces[:i], v) for i in tight[:-1])
            assert old_feasible == all(tests[:-1])
            if old_feasible:
                assert result == tests[-1]
                counts["last_only"] += 1
            counts["pass" if result else "fail"] += 1
            counts["multiple_blocks"] += int(len(tight) > 1)
            counts["wide_block"] += int(len(tight) < j)
            counts["unobservable"] += int(U.cols > 0)
            counts["constant"] += int(v == 0)


def systems():
    # Observable shift chains with the first coordinate measured.
    for lengths in [(2, 2), (3, 2), (4, 2), (3, 3), (3, 2, 2),
                    (4, 2, 2), (3, 3, 2), (4, 3, 2), (3, 2, 2, 2)]:
        n = sum(lengths)
        starts = [sum(lengths[:i]) for i in range(len(lengths))]
        A = zeros(n)
        for i in range(1, n):
            if i not in starts:
                A[i-1, i] = 1
        C = eye(n)[starts, :]
        free = [i for i in range(n) if i not in starts]
        for i in free:
            yield A, C, eye(n)[i, :]
        L = eye(n)[-1, :]
        yield diag(A, 2), C.row_join(zeros(C.rows, 1)), L.row_join(zeros(1, 1))
        # Rational similarity with a mixed target.
        P = eye(n)
        for i in range(n-1):
            P[i, i+1] = QQ(1, 2)
        yield P.inv()*A*P, C*P, (L + eye(n)[free[0], :])*P


if __name__ == "__main__":
    counts = Counter()
    for system in systems():
        counts["systems"] += 1
        check(*system, counts)
    for key in ["pass", "fail", "multiple_blocks", "wide_block", "unobservable",
                "constant", "last_only", "single"]:
        assert counts[key] > 0, key
    print(dict(counts))
