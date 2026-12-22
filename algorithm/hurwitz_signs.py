"""Exact reduction from planar sign realisability, Section 06.06."""
import sympy as sp


def sign_family(signs):
    """Columns are the base polynomial, X, Y, b and a directions (ascending)."""
    S = sp.Matrix(signs)
    m, r = S.shape
    if not r or any(v not in (-1, 1) for v in S) or not all(
            [s]*r in S.tolist() for s in (-1, 1)):
        raise ValueError("need a sign matrix containing both constant rows")
    h = 2*m*r
    d = 4*h
    U = sp.zeros(d, d)
    V = sp.zeros(d, 1+2*m+2*r)
    for k in range(1, h+1):
        i, j = divmod((k-1)//2, r)
        z = sp.I*k
        c = (2*z*(1+z)**(2*h)*sp.prod(l*l-k*k for l in range(1,h+1)
                                      if l != k)).expand()
        for derivative in (0, 1):
            row = 4*(k-1)+2*derivative
            for l in range(derivative, d+1):
                w = l*z**(l-1) if derivative else z**l
                for part, value in enumerate(w.as_real_imag()):
                    if l == d:
                        V[row+part, 0] -= value
                    else:
                        U[row+part, l] = value
            if derivative:
                targets = {0:c, 1+2*m+r+j:sp.I*c}
            else:
                targets = {1+i:sp.I*c*S[i,j], 1+m+i:c*S[i,j],
                           1+2*m+j:-c*S[i,j]}
            for col, w in targets.items():
                for part, value in enumerate(w.as_real_imag()):
                    V[row+part, col] += value
    return (U.inv(method="DM")*V).col_join(sp.eye(1,V.cols))


def observer(signs):
    """Return A,C,L0 and the decision threshold, with integer entries."""
    P = sign_family(signs)
    d = P.rows-1
    E = sp.eye(d+2)
    rows = []
    for v in P.T.nullspace():
        rows.append(v.T*sp.ilcm(*(x.q for x in v)))
    return (E[1:,:].col_join(sp.zeros(1,d+2)), E[0,:],
            sp.Matrix.vstack(*rows)*E[d+1:0:-1,:], d)
