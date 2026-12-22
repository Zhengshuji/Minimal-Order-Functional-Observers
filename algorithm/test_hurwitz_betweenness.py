"""Exact small-instance checks for 06.03. These samples do not prove hardness."""
from math import gcd
from itertools import permutations
import unittest
import sympy as s

t = s.Symbol("t")


def aggregate(n, triples):
    N = 2*(n+1)
    J = n+len(triples)
    R = 402*N
    H = 2*(R+1)+1024*J*(2*R+1)**3*(2*(201*N)**2+1)*100*N
    factors = []
    for j, item in enumerate([*triples, *range(n)], 1):
        for sign in (-1, 1):
            w = t-sign*s.I*j*H
            if isinstance(item, int):
                base = w**3+N*w**2+2*N**2*w+2*N**3+1
                terms = {item: w**2-N*w}
            else:
                a,b,c = item
                base = w**3+N*w**2+N**2*w+N**3+1
                terms = {a: -w**2-N**2, b: w**2-N*w, c: N*w+N**2}
            factors.append((s.Poly(base,t,domain="ZZ_I"),terms))
    fixed = s.prod(f for f,_ in factors)
    parts = [s.Poly(0,t,domain="ZZ_I") for _ in range(n)]
    for f,terms in factors:
        rem = fixed.exquo(f)
        for i,p in terms.items():
            parts[i] += rem*s.Poly(p,t,domain="ZZ_I")
    return [p.set_domain("ZZ") for p in [fixed,*parts]]


def hurwitz(p):
    # Routh elimination with positive row rescaling.
    coeff = list(map(int,p.all_coeffs()))
    a,b = coeff[::2],coeff[1::2]
    b += [0]*(len(a)-len(b))
    for _ in range(p.degree()):
        if b[0] <= 0:
            return False
        row = [b[0]*x-a[0]*y for x,y in zip(a[1:],b[1:])]+[0]
        divisor = gcd(*row) or 1
        a,b = b,[x//divisor for x in row]
    return True


class Reduction(unittest.TestCase):
    def test_anchor_and_lift(self):
        base,p = aggregate(1,[])
        d = base.degree()
        E = s.eye(d+2)
        A = E[1:,:].col_join(s.zeros(1,d+2))
        N = E[:,d+1:1:-1]
        def column(f):
            return s.Matrix([f.nth(i) for i in range(d+1)])
        B = column(base).row_join(column(p))
        W0 = s.Matrix.hstack(*B.T.nullspace()).T
        L0 = W0*E[d+1:0:-1,:]
        self.assertEqual(L0.rank(),d-1)
        self.assertEqual((L0*N).col_join(L0*A*N).rank(),d)
        f = base+2*p
        self.assertTrue(hurwitz(f))
        W = s.eye(d).row_join(-column(f)[:d,:])
        L = W*E[d+1:0:-1,:]
        self.assertEqual(L.col_join(L0).rank(),d)
        self.assertEqual(s.Poly((L*(t*E-A)*N).det(),t),f)

    def test_triples(self):
        for triples in [[(0,1,2)],[(0,1,2),(1,0,2)]]:
            base,*terms = aggregate(3,triples)
            d = base.degree()
            self.assertEqual(d,6*(3+len(triples)))
            # Full column rank mod a prime certifies full rank over Q.
            cols = [base,*terms]+[p*t for p in terms]
            T = s.Matrix(d+1,len(cols),lambda i,j: cols[j].nth(i)%1000003)
            self.assertEqual(T.to_DM().convert_to(s.GF(1000003)).rank(),len(cols))
            for x in [*permutations((2,4,6)),(1,1,1),(0,0,0),(800,4,6),(-10**40,4,6)]:
                expected = sorted(x)==[2,4,6] and all(
                    (x[b]-x[a])*(x[c]-x[b])>0 for a,b,c in triples)
                self.assertEqual(hurwitz(sum((p*y for p,y in zip(terms,x)),base)),expected)
