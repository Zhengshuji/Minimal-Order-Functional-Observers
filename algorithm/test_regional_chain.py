import unittest
import sympy as s
from algorithm.regional_chain import (tight_polynomial, solve_hurwitz, _open_samples,
                                      solve_projection, solve_pair_hurwitz, solve_chain_hurwitz)


class ChainTests(unittest.TestCase):
    def test_original(self):
        from algorithm.regional_chain import project_hurwitz, solve_chain_hurwitz
        A = s.zeros(11)
        A[:5, :5] = self.A
        A[5, 2] = A[6, 3] = 1
        A[8:, 5:8] = s.eye(3)
        C, L0 = s.eye(11)[8:, :], s.eye(11)[4:5, :]
        ans = project_hurwitz(A, C, L0)
        self.assertEqual(ans["omega"], 3)
        self.assertEqual(ans["free_bounds"], (2, 3))
        self.assertEqual(ans["lengths"], (1, 1))
        out = solve_chain_hurwitz(A, C, L0)
        self.assertEqual(out["order"], 3)
        direct = solve_pair_hurwitz(A, C, L0)
        self.assertEqual((direct["order"], direct["lengths"]), (3, (2, 2)))
        L = L0.col_join(out["R"])
        D = C.col_join(C*A)
        self.assertEqual(D.col_join(L).rank(), D.col_join(L).col_join(L*A).rank())
        H, G = L*ans["N"], L*A*ans["N"]
        F = G*H.T*(H*H.T).inv()
        self.assertEqual(F*H, G)
        self.assertTrue(all(s.re(v) < 0 for v in F.eigenvals()))
        I, O = s.eye(1), s.zeros(0, 1)
        self.assertEqual(project_hurwitz(I, O, I)["status"], "infeasible")
        self.assertEqual(project_hurwitz(-I, O, I)["omega"], 1)
        self.assertEqual(project_hurwitz(I, I, I)["omega"], 0)
        self.assertEqual(project_hurwitz(I, O, O)["omega"], 0)
        self.assertEqual(solve_chain_hurwitz(I, I, I)["order"], 1)
        self.assertEqual(solve_chain_hurwitz(I, O, O)["order"], 0)

    def test_critical_sign(self):
        I = s.eye(4)
        C, L0 = I[:1, :], I[2:3, :]
        for a in [-1, 0, 1, s.Rational(1, 3)]:
            with self.subTest(a=a):
                A = s.Matrix([[0,1,0,0], [0,0,1,a], [0,0,0,1], [0,0,0,0]])
                out = solve_chain_hurwitz(A, C, L0)
                self.assertEqual(out["method"], "pair_chain")
                self.assertEqual(out["free_bounds"], (1, 2))
                self.assertEqual(out["order"], 2 if a > 0 else 3)
                self.assertEqual(out["R"].rows, out["pair"]["w"]-out["pair"]["w0"])
                if a > 0:
                    L, N = out["L"], out["N"]
                    F = L*A*N*(L*N).inv()
                    self.assertLess(F.trace(), 0)
                    self.assertGreater(F.det(), 0)

    def test_dependent_and_invisible_rows(self):
        I = s.eye(4)
        A = s.zeros(4)
        A[:3, 1:] = s.eye(3)
        fixed = I[[2, 2, 0], :]
        ans = solve_pair_hurwitz(A, I[:1, :], fixed)
        self.assertEqual((ans["w0"], ans["order"], ans["L"].rows), (1, 4, 5))
        self.assertEqual(ans["L"][:3, :], fixed)
        self.assertEqual(solve_pair_hurwitz(I, I, I)["R"].rows, 0)
        for a in (0, 1):
            self.assertEqual(solve_pair_hurwitz(a*I, s.zeros(0, 4), I)["status"],
                             "infeasible")

    def setUp(self):
        I = s.eye(5)
        self.A = s.zeros(5)
        self.A[:, 0] = I[:, 2]
        self.A[:, 1] = I[:, 3]-I[:, 4]
        self.A[4, 2] = 1
        self.A[:, 4] = -I[:, 4]
        self.K = I[:, [0, 1, 4]]
        self.B = s.Matrix.hstack(I[:, 2]+I[:, 1], I[:, 0]+I[:, 3], I[:, 0])

    def family(self, a, b):
        V = self.B[:, :2]+self.B[:, 2]*s.Matrix([[a, b]])
        return tight_polynomial(self.A, self.K, self.B, [1, 1], V)

    def test_counterexample(self):
        a, b = s.symbols("a b")
        f = self.family(a, b)
        t, p, degree, _ = f
        self.assertEqual(degree, 3)
        self.assertEqual(s.expand(p-(t+1)*(t**2+a*t-1-b)), 0)
        ans = solve_hurwitz(f)
        self.assertEqual(ans["status"], "sat")
        self.assertGreater(ans["point"][a], 0)
        self.assertLess(ans["point"][b], -1)
        self.assertEqual(solve_hurwitz(self.family(0, b))["status"], "unsat")
        self.assertEqual(solve_hurwitz(self.family(1, -1))["status"], "unsat")

    def test_nonlinear(self):
        x, y = s.symbols("x y")
        self.assertEqual(solve_hurwitz(self.family(x*y, -x*x-1))["status"], "sat")
        self.assertEqual(solve_hurwitz(self.family(-x*x, -2))["status"], "unsat")
        self.assertEqual(solve_hurwitz(self.family(-x*x, -2), nonlinear=False)["status"], "unknown")

    def test_long_chain_and_rectangular_primitive(self):
        I = s.eye(3)
        A = s.zeros(3)
        A[1, 0] = 1
        K = I[:, :1]
        B = I[:, :2]
        f = tight_polynomial(A, K, B, [2])
        self.assertEqual(f[2], 0)
        self.assertEqual(solve_hurwitz(f)["status"], "sat")
        f = tight_polynomial(A, K, I[:, 2:], [1])
        self.assertEqual(f[2], 0)
        self.assertEqual(solve_hurwitz(f)["status"], "sat")
        self.assertEqual(solve_hurwitz(tight_polynomial(A, K, B, [1], K))["status"], "unsat")

    def test_reject_loose(self):
        with self.assertRaises(ValueError):
            tight_polynomial(self.A, self.K, self.B, [1])

    def test_projection(self):
        result = solve_projection(self.A, self.K, self.B)
        self.assertEqual(result["omega"], 3)
        self.assertEqual(result["lengths"], (1, 1))
        I = s.eye(3)
        A = s.zeros(3)
        A[1, 0] = 1
        self.assertEqual(solve_projection(A, I[:, :1], I)["lengths"], (2, 1))
        self.assertEqual(solve_projection(A, I[:, :1], I[:, :0])["omega"], 3)
        with self.assertRaises(ValueError):
            solve_projection(-I, I, I)

    def test_cylinders(self):
        x, y = s.symbols("x y")
        forms = [y-x*x, x-y, y]
        self.assertTrue(any(all(f.subs(v) > 0 for f in forms)
                            for v in _open_samples(forms, [x, y])))
        roots = [x, x**2-2, x-1]
        self.assertEqual(len(list(_open_samples(roots, [x]))), 5)
