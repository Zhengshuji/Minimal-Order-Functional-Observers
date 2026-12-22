import unittest
import sympy as s
from algorithm.hurwitz_signs import sign_family, observer
from algorithm.test_hurwitz_betweenness import hurwitz


class Signs(unittest.TestCase):
    def test_jets_and_shared_variables(self):
        S = [[1,1],[-1,-1],[1,-1]]
        P = sign_family(S)
        t = s.Symbol("t")
        a = s.Rational(1,10**35)
        eps = a**4
        # Third point is separated only by the slope times its abscissa.
        v = P*s.Matrix([1,0,0,eps,eps,-eps,0,0,0,a,-a])
        p = s.Poly.from_list(list(reversed(v)),t)
        for k in range(1,13):
            z = s.I*k
            c = 2*z*(1+z)**24*s.prod(l*l-k*k for l in range(1,13) if l != k)
            i,j = divmod((k-1)//2,2)
            self.assertEqual((p.eval(z)-c*S[i][j]*[eps,-eps,s.I*eps][i]).expand(),0)
            self.assertEqual((p.diff().eval(z)-c*(1+s.I*(-1)**j*a)).expand(),0)
        self.assertTrue(hurwitz(p.clear_denoms(convert=True)[1]))
        # Same signs at a different scale need not give a stable member.
        a = s.Rational(1,10**18)
        eps = a**2
        v = P*s.Matrix([1,0,0,eps,eps,-eps,0,0,0,a,-a])
        p = s.Poly.from_list(list(reversed(v)),t)
        self.assertFalse(hurwitz(p.clear_denoms(convert=True)[1]))

    def test_design(self):
        S = [[1],[-1]]
        A,C,L0,d = observer(S)
        E = s.eye(d+2)
        N = E[:,d+1:1:-1]
        self.assertEqual(C.col_join(C*A)*N,s.zeros(2,d))
        stacked = (L0*N).col_join(L0*A*N)
        self.assertEqual(stacked.to_DM().convert_to(s.GF(1000003)).rank(), d)
        P = sign_family(S)
        e = s.Rational(1,10**12)
        for sign in [1,0,-1]:
            v = P*s.Matrix([1,0,0,e*sign,-e*sign,0,0])
            p = s.Poly.from_list(list(reversed(v)),s.Symbol("t"))
            self.assertEqual(hurwitz(p.clear_denoms(convert=True)[1]),sign==1)
            W = s.eye(d).row_join(-v[:d,:])
            L = W*E[d+1:0:-1,:]
            self.assertEqual(L0*E[d+1:0:-1,:].T*v,s.zeros(L0.rows,1))
            self.assertEqual(L0[:,0],s.zeros(L0.rows,1))
            self.assertEqual(L*N,s.eye(d))
            self.assertEqual((L*A*N).charpoly().all_coeffs(),p.all_coeffs())
            if sign == 1:
                B = C.col_join(C*A)
                S = L.col_join(B)
                T = L*A*N
                H = (T*L-L*A)[:,:2]
                R = (-B*A-B)*N
                J = (-B*A-B-R*L)[:,:2]
                K = S.inv()*H.col_join(J)
                F = A+K*B
                self.assertEqual(S*F, (T*L).col_join(-B-R*L))
                self.assertEqual(F.charpoly().all_coeffs(),
                                 (p*s.Poly((p.gen+1)**2,p.gen)).all_coeffs())

    def test_invalid(self):
        with self.assertRaises(ValueError):
            sign_family([[1,1],[-1,1]])
