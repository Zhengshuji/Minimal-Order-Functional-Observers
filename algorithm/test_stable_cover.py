import unittest
import sympy as sp
from algorithm.stable_cover import fixed_cover


class CoverTest(unittest.TestCase):
    def test_same_dimension(self):
        I = sp.eye(4)
        A = I[:,[1,2,3,3]]
        A[:,3] = -I[:,3]
        for a,status in [(-1,"stable"), (0,"unstable_inside"), (1,"unstable_inside")]:
            V = I[:,2].row_join(I[:,3]+a*I[:,1])
            r = fixed_cover(A,I[:,2],I[:,:2],V)
            self.assertEqual(r["status"],status)
            if a<0:
                self.assertEqual(r["order"],2)

    def test_gap(self):
        for n in range(3,8):
            I = sp.eye(n)
            for a in [-1,0,1]:
                A = I[:,list(range(1,n))+[n-1]]
                A[:,n-1] *= a
                B = I[:,-1]
                r = fixed_cover(A,B,I[:,:2],B)
                self.assertEqual(r["status"],"stable" if a<0 else "unstable_inside")
                if a>=0:
                    r = fixed_cover(A,B,I[:,:2],I[:,1:])
                    self.assertEqual(r["order"],n-1)

    def test_boundaries(self):
        I = sp.eye(2)
        B = I[:,0]
        self.assertEqual(fixed_cover(I,B,B,B)["status"],"unstable_quotient")
        self.assertEqual(fixed_cover(I,B,B,I[:,1])["status"],"missing_target")
        self.assertEqual(fixed_cover(I[:,[1,0]],B,B,B)["status"],"not_invariant")
        self.assertEqual(fixed_cover(I,B,I,I)["status"],"stable")
        self.assertEqual(fixed_cover(-I,B,I[:,:0],B)["order"],1)
        self.assertEqual(fixed_cover(I,I[:,:0],I,I[:,:0])["order"],0)
