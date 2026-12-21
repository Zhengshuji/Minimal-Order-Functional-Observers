import unittest
import sympy as sp
from algorithm.regional import solve_regional


class RegionalTest(unittest.TestCase):
    A = sp.Matrix([[0,1,0],[0,0,1],[0,0,-1]])
    C = sp.eye(3)[:1,:]
    L = sp.eye(3)[2:,:]

    def test_same_projection(self):
        a = solve_regional(self.A,self.C,self.L)
        self.assertEqual((a["order"], a["full_order"]), (1,2))
        b = solve_regional(self.A,self.C,self.L,"schur")
        self.assertEqual((b["order"], b["layers"]), (2,[(1,"unsat")]))

    def test_no_full_solution(self):
        C = sp.zeros(0,3)
        a = solve_regional(self.A,C,self.L)
        self.assertEqual((a["order"], a["full_order"]), (1,None))
        self.assertEqual(solve_regional(sp.zeros(1),sp.zeros(0,1),sp.eye(1))["status"],
                         "infeasible")
        self.assertEqual(solve_regional(sp.zeros(1),sp.zeros(0,1),sp.eye(1),"weak")["order"],1)

    def test_construct_free_row(self):
        A = sp.Matrix([[-1,1],[0,-1]])
        a = solve_regional(A,sp.zeros(0,2),sp.eye(2)[:1,:])
        self.assertEqual((a["lower"],a["order"]), (2,2))
        self.assertNotEqual(a["L"][1][1], ("0.0","0.0"))

    def test_reuse(self):
        self.assertEqual(solve_regional(self.A,self.C,self.C)["layers"],[])

    def test_dependent_rows(self):
        A = sp.Matrix([[-1,1],[0,-1]])
        L = sp.Matrix([[1,0],[2,0],[0,0]])
        a = solve_regional(A,sp.zeros(0,2),L)
        self.assertEqual((a["order"],a["row_count"],a["basis_indices"]), (2,4,[0]))
        self.assertEqual(len(a["F"]),2)
        self.assertTrue(all(y == "0.0" for row in a["L"] for x,y in row))
        self.assertEqual(solve_regional(A,sp.zeros(0,2),sp.zeros(3,2))["order"],0)

    def test_unknown_does_not_use_upper(self):
        from unittest.mock import patch
        with patch("algorithm.regional._layer", return_value=("unknown","timeout")):
            a = solve_regional(self.A,self.C,self.L)
        self.assertEqual((a["status"],a["unresolved"],a["full_order"]), ("unknown",1,2))
        self.assertNotIn("order",a)

    def test_custom(self):
        with self.assertRaises(ValueError):
            solve_regional(self.A,self.C,self.L,lambda x,y: x*x < 0)
        a = solve_regional(self.A,self.C,self.L,lambda x,y: x < -2)
        self.assertEqual(a["order"],2)
