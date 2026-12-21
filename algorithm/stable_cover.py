"""Exact Type I cover tests. B1 is the target and B2 the feedback channel."""
import sympy as sp


def _basis(V):
    return V.extract(range(V.rows), list(V.rref()[1]))


def _solve(A, B):
    if not B.cols:
        return sp.zeros(A.cols, 0)
    X, params = A.gauss_jordan_solve(B)
    return X.xreplace(dict.fromkeys(params, sp.S.Zero))


def _reachable(A, B):
    V = _basis(B)
    while True:
        T = _basis(V.row_join(A*V))
        if T.cols == V.cols:
            return V
        V = T


def _lyap(A, R):
    n = A.rows
    I = sp.eye(n)
    K = sp.kronecker_product(A,I) + sp.kronecker_product(I,A)
    return (K.inv()*R.reshape(n*n,1)).reshape(n,n)


def _hurwitz(A):
    if not A.rows:
        return True
    try:
        X = _lyap(A, -sp.eye(A.rows))
    except sp.matrices.exceptions.NonInvertibleMatrixError:
        return False
    return all(X[:j,:j].det() > 0 for j in range(1,A.rows+1))


def _feedback(A, B):
    """Return a rational stabilizer, or None if the fixed quotient is unstable."""
    R = _reachable(A,B)
    r = R.cols
    T = _basis(R.row_join(sp.eye(A.rows)))
    H = T.inv()
    M = H*A*T
    if not _hurwitz(M[r:,r:]):
        return None
    if not r:
        return sp.zeros(B.cols,A.rows)
    C = M[:r,:r]
    D = (H*B)[:r,:]
    alpha = 1 + max(sum(abs(C[i,j]) for j in range(r)) for i in range(r))
    W = _lyap(C+alpha*sp.eye(r), D*D.T)
    return -D.T*W.inv()*H[:r,:]


def fixed_cover(A, B1, B2, V):
    """Test a proposed column space and construct X with A+B2*X Hurwitz."""
    n = A.rows
    if A.cols != n or any(M.rows != n for M in (B1,B2,V)):
        raise ValueError("Incompatible dimensions")
    if any(not x.is_Rational for M in (A,B1,B2,V) for x in M):
        raise ValueError("Exact rational matrices required")
    V = _basis(V)
    r = V.cols
    if V.row_join(B1).rank() != r:
        return dict(status="missing_target")
    S = _basis(V.row_join(sp.eye(n)))
    H = S.inv()
    M, D = H*A*S, H*B2
    C, E = D[:r,:], D[r:,:]
    try:
        X0 = _solve(E,-M[r:,:r])
    except ValueError:
        return dict(status="not_invariant")
    Y = _feedback(M[r:,r:], E)
    if Y is None:
        return dict(status="unstable_quotient")
    cols = E.nullspace()
    Z = sp.Matrix.hstack(*cols) if cols else sp.zeros(E.cols,0)
    J = _feedback(M[:r,:r]+C*X0,C*Z)
    if J is None:
        return dict(status="unstable_inside")
    X = (X0+Z*J).row_join(Y)*H
    F = A+B2*X
    R = _reachable(F,B1)
    if not _hurwitz(F) or V.row_join(F*V).rank()!=r or V.row_join(R).rank()!=r:
        raise ArithmeticError("Feedback certificate failed")
    return dict(status="stable", feedback=X, reachable=R, order=R.cols)
