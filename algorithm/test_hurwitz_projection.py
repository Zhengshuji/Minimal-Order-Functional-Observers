import unittest
import sympy as s
from algorithm.hurwitz_projection import minimum_projection, _stable_member


class ProjectionTest(unittest.TestCase):
    def test_shift(self):
        A = s.eye(5).extract([1,2,3,4,0], range(5))
        A[4,0] = 0
        e = s.eye(5)
        for k,w in [(-1,2),(0,3),(1,3)]:
            L = e[3,:]+k*e[2,:]
            r = minimum_projection(A,e[0,:],L)
            self.assertEqual(r['omega'],w)
            self.assertEqual(r['U'].col_join(L*r['N']).col_join(L*A*r['N']).rank(),w)
        self.assertEqual(minimum_projection(A,e[0,:],e[4,:])['omega'],3)
        self.assertEqual(minimum_projection(A,e[0,:],e[0,:])['omega'],0)

    def test_zero(self):
        self.assertEqual(minimum_projection(s.eye(2),s.eye(2),s.eye(2))['omega'],0)
        for k in (-1,0,1):
            r=minimum_projection(k*s.eye(2),s.zeros(0,2),s.eye(2))
            self.assertEqual(r['status'],'optimal' if k<0 else 'infeasible')

    def test_family(self):
        x=s.Symbol('x')
        for c,status in [([1,x,1],'sat'),([1,x,-1],'unsat'),
                         ([1,x,2,1],'sat'),([1,x,1,x],'unsat')]:
            self.assertEqual(_stable_member(list(map(s.sympify,c)),{x},0)[0],status)

    def test_order(self):
        from algorithm.hurwitz_projection import minimum_order
        e=s.eye(4)
        for a in (-1,0,1):
            A=s.Matrix([[0,1,0,0],[0,0,1,0],[0,0,0,1],[0,0,0,a]])
            r=minimum_order(A,e[0,:],e[2,:])
            self.assertEqual(r["order"],2 if a<0 else 3)
            A=A[1:,1:]
            for I,expected in [([2],1 if a<0 else 2),([2,1],2)]:
                r=minimum_order(A,s.eye(3)[0,:],s.eye(3)[I,:])
                self.assertEqual(r["order"],expected)

    def test_long_chain(self):
        from algorithm.hurwitz_projection import minimum_order
        A=s.zeros(7)
        for i in range(6):
            A[i,i+1]=1
        e=s.eye(7)
        L=e[4,:]-2*e[3,:]+e[2,:]
        result=minimum_order(A,e[0,:],L)
        self.assertEqual(result['status'],'optimal')
        self.assertEqual(result['U'].rows,result['omega'])
        self.assertEqual(result['U'].col_join(L*result['N']).rank(),result['omega'])
