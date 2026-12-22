import unittest
import sympy as s
from algorithm.hurwitz_single_block import solve_slice, solve_single_block, _minors


class SingleBlock(unittest.TestCase):
    def test_hyperplane(self):
        for q in (2, 5, 9):
            row = s.Matrix([[1]+[0]*(q-1)+[-7]])
            status, v = solve_slice(row)
            self.assertEqual(status, "yes")
            self.assertEqual(row*v, s.zeros(1, 1))
            self.assertTrue(all(x > 0 for x in _minors(v)))
            self.assertEqual(solve_slice(abs(row))[0], "no")

    def test_line(self):
        # t^3 + 2 t^2 + x t + 1 is stable iff 2x > 1.
        M = s.Matrix([[1,0,0,-1],[0,0,1,-2]])
        status, v = solve_slice(M)
        self.assertEqual(status, "yes")
        self.assertGreater(2*v[1], 1)
        self.assertEqual(solve_slice(s.Matrix([[1,0,0,-1],[0,0,1,0]]))[0],"no")
        self.assertEqual(solve_slice(s.Matrix([[1,0,-1],[0,1,0]]))[0],"no")

    def test_design(self):
        E = s.eye(4)
        A = E[1:,:].col_join(s.zeros(1,4))
        for a, expected in [(0,3),(2,2)]:
            for T in [E, E+s.ones(4)]:
                L0 = (E[2,:]-a*E[1,:])*T
                result = solve_single_block(T.inv()*A*T,E[0,:]*T,L0)
                self.assertEqual(result["status"], "optimal")
                L = result["L"]
                self.assertEqual(L.rank(), expected)
                self.assertEqual(L[0,:], L0)
                if expected == 2:
                    t = s.Symbol("t")
                    p = s.Poly((L*T.inv()*(t*E-A)*E[:,2:]).det(),t).monic()
                    self.assertTrue(all(c>0 for c in p.all_coeffs()))

    def test_kernel(self):
        E = s.eye(5)
        A = E[1:,:].col_join(s.zeros(1,5))
        L0 = E[0,:].col_join(2*E[0,:])
        out = solve_single_block(A,E[0,:],L0)
        self.assertEqual((out["lower"],out["upper"]),(1,1))
        self.assertEqual(out["L"],L0)
        self.assertEqual(solve_single_block(E,E[0,:],L0)["status"],"unsupported")

    def test_unknown(self):
        M = s.Matrix([[1,0,0,0,-1],[0,1,0,0,-1]])
        self.assertEqual(solve_slice(M)[0],"unknown")
        E = s.eye(6)
        result = solve_single_block(E[1:,:].col_join(s.zeros(1,6)),
                                    E[0,:], M*E[5:0:-1,:])
        self.assertEqual((result["status"],result["lower"],result["upper"]),
                         ("bounded",4,5))

    def test_large_block(self):
        E = s.eye(8)
        A = E[1:,:].col_join(s.zeros(1,8))
        v = s.Matrix([1,6,15,20,15,6,1])
        W = s.Matrix.hstack(*v.T.nullspace()).T
        out = solve_single_block(A,E[0,:],W*E[7:0:-1,:])
        self.assertEqual((out["status"],out["upper"]),("optimal",6))
