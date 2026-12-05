"""06.03.04 主定理与复杂度状态：Kronecker 主线入口 analyze / decide / optimize / find。

运行：python -m algorithm.Section06_Kronecker.main --self-test
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

import sympy as sp
from sympy import Matrix, Poly, QQ, eye, zeros

t = sp.symbols("t")

from algorithm.shared.sympy_linear_algebra import (
    as_rational, matrix_from_data, matrix_to_json, rank, validate_input)
from algorithm.Section06_Kronecker.Subsection01_GeometricReduction.r06_01_01_reduction import (
    observability_staircase, right_block_lengths)
from algorithm.Section06_Kronecker.Subsection02_Combinatorics.r06_02_01_fixed_type import rank_at_roots
from algorithm.Section06_Kronecker.Subsection02_Combinatorics.r06_02_03_dp import Sections
from algorithm.Section06_Kronecker.Subsection03_RowSlotComplexity.r06_03_01_min_order import (
    solve_full_rank, solve_row_slots)
from algorithm.Section06_Kronecker.Subsection03_RowSlotComplexity.r06_03_02_witness_recovery import (
    verify_observer)

FERNANDO_2026B_EXAMPLE = {
    "A": [
        [0, 1, 0, 1, 0, 0, 0, 0],
        [0, -1, 1, 0, 0, 0, 0, -1],
        [1, 0, -1, 1, 0, 0, 1, -1],
        [-1, -1, 0, -2, 0, 0, 0, 0],
        [0, 0, 0, 0, -2, 0, 0, 1],
        [0, 0, 0, 0, 0, -2, 1, 0],
        [0, 0, 0, 0, 0, -1, -2, 1],
        [0, 0, 0, 0, 0, 0, 1, -2],
    ],
    "C": [
        [-2, -2, 2, -2, -1, 0, 1, -3],
        [0, 0, 1, 2, 2, 3, -1, -2],
    ],
    "L0": [
        [-2, -1, -2, -3, -1, 3, 2, 0],
        [1, -1, -2, 1, 0, 2, 0, 1],
    ],
}


def solve_instance(A: Matrix, C: Matrix, L0: Matrix, q=None, mode="row-slots"):
    n = validate_input(A, C, L0)
    r0 = L0.rows
    p = rank(C)
    if r0 > n:
        raise ValueError(f"L0 has {r0} row slots, but n={n}")
    if q is not None:
        if q < r0:
            raise ValueError(f"q={q} is smaller than the number r0={r0} of fixed row slots")
        upper_q = n - p if mode == "output-independent" else n
        if q > upper_q:
            raise ValueError(f"q={q} exceeds the allowed upper bound {upper_q} for mode {mode}")

    observable, increments = observability_staircase(A, C)
    fixed_in_observable = rank(observable.col_join(L0)) == observable.rows
    if not fixed_in_observable:
        return {
            "mode": mode,
            "feasible_orders": [],
            "q_min": None,
            "requested_q": q,
            "dec": False if q is not None else None,
            "witness": None,
            "reason": "The fixed rows are not contained in the observable row space O.",
            "observability_rank": observable.rows,
            "observability_increments": list(increments),
        }

    if mode == "row-slots":
        orders, L = solve_row_slots(A, C, L0, q)
        independent_of_output = False
    elif mode == "row-full-rank":
        if rank(L0) != L0.rows:
            return {
                "mode": mode, "feasible_orders": [], "q_min": None,
                "requested_q": q, "dec": False if q is not None else None,
                "witness": None,
                "reason": "The row-full-rank model requires the fixed rows of L0 to be independent.",
            }
        orders, L = solve_full_rank(A, C, L0, q=q, independent_of_output=False)
        independent_of_output = False
    elif mode == "output-independent":
        if rank(C.col_join(L0)) != p + L0.rows:
            return {
                "mode": mode, "feasible_orders": [], "q_min": None,
                "requested_q": q, "dec": False if q is not None else None,
                "witness": None,
                "reason": "The output-independent model requires [C;L0] to have rank rank(C)+r0.",
            }
        orders, L = solve_full_rank(A, C, L0, q=q, independent_of_output=True)
        independent_of_output = True
    else:
        raise ValueError("mode 必须是 row-slots、row-full-rank 或 output-independent")

    q_min = orders[0] if orders else None
    requested = q if q is not None else q_min
    dec = (q in orders) if q is not None else None

    result = {
        "mode": mode,
        "feasible_orders": list(orders),
        "q_min": q_min,
        "requested_q": requested,
        "dec": dec,
        "witness": None,
        "reason": None if orders else "No feasible observer exists in this model.",
        "observability_rank": observable.rows,
        "observability_increments": list(increments),
        "right_minimal_indices": list(right_block_lengths(increments)),
    }

    if L is not None:
        if L.rows != requested:
            raise ArithmeticError(f"Witness has {L.rows} rows, expected {requested}")
        if L[:r0, :] != L0:
            raise ArithmeticError("FIND did not preserve L0 in its original row slots")
        verification = verify_observer(A, C, L, independent_of_output=independent_of_output)
        if not verification["condition_5a"] or not verification["condition_5b_all_finite_complex_lambda"]:
            raise ArithmeticError(f"Original conditions failed: {verification}")
        if mode == "row-full-rank" and verification["rank_L"] != L.rows:
            raise ArithmeticError("The row-full-rank requirement failed")
        if independent_of_output and not verification["output_independent"]:
            raise ArithmeticError("The output-independence requirement failed")
        result["witness"] = matrix_to_json(L)
        result["verification"] = verification
    return result


# ---------------------------------------------------------------------------
# CLI and self-tests
# ---------------------------------------------------------------------------


def load_instance(path: Path):
    data = json.loads(path.read_text(encoding="utf-8"))
    A = matrix_from_data(data["A"], "A")
    n = A.cols
    C = matrix_from_data(data.get("C", []), "C", n)
    L0 = matrix_from_data(data.get("L0", []), "L0", n)
    return A, C, L0, data.get("q")


def run_self_tests():
    # Fernando 2026b 八维算例：q_min = 4，并做原始矩阵束的精确验证。
    A = matrix_from_data(FERNANDO_2026B_EXAMPLE["A"], "A")
    C = matrix_from_data(FERNANDO_2026B_EXAMPLE["C"], "C", A.cols)
    L0 = matrix_from_data(FERNANDO_2026B_EXAMPLE["L0"], "L0", A.cols)
    result = solve_instance(A, C, L0, mode="row-slots")
    assert result["q_min"] == 4
    assert result["verification"]["condition_5a"]
    assert result["verification"]["condition_5b_all_finite_complex_lambda"]

    # A single right block has a nontrivial exact-order gap in row-full-rank mode.
    shift = Matrix([[0, 0, 0, 0], [1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0]])
    C1 = eye(4)[[3], :]
    orders, witness = solve_full_rank(shift, C1, zeros(0, 4))
    assert orders == (0, 1, 3, 4)
    assert witness is not None

    # 行槽模型允许规定行线性相关。
    repeated = eye(4)[[3, 3], :]
    orders, witness = solve_row_slots(shift, C1, repeated, q=4)
    assert orders == (2, 3, 4)
    assert witness is not None and witness.rows == 4
    assert witness[:2, :] == repeated

    # Output-independent exact-order spectrum remains distinct from row slots.
    shift2 = Matrix([[0, 0], [1, 0]])
    A2 = sp.diag(shift, shift2)
    C2 = eye(6)[[3, 5], :]
    L02 = eye(6)[[4], :]
    orders, witness = solve_full_rank(A2, C2, L02, independent_of_output=True)
    assert orders == (1, 4)
    assert witness is not None
    checked = verify_observer(A2, C2, witness, independent_of_output=True)
    assert checked["condition_5a"] and checked["condition_5b_all_finite_complex_lambda"]
    assert checked["output_independent"]

    # Similarity covariance: a dense rational change of state coordinates must
    # preserve the optimum and still produce a valid rational witness.
    P = eye(8) + sp.ones(8)
    A_sim, C_sim, L0_sim = P * A * P.inv(), C * P.inv(), L0 * P.inv()
    sim_result = solve_instance(A_sim, C_sim, L0_sim, mode="row-slots")
    assert sim_result["q_min"] == 4
    assert sim_result["verification"]["condition_5b_all_finite_complex_lambda"]

    # Exercise the genuinely multicolumn selector: allowed section spaces can
    # have dimension > 1, so FIND must use the fixed-type selection procedure.
    for lengths, pinned in [
        ((2, 1), zeros(0, 5)),
        ((3, 1, 1), zeros(0, 8)),
        ((2, 2, 0), Matrix([[1] * 7])),
    ]:
        section_model = Sections(lengths, pinned)
        for splitting_type in set(section_model.dimensions().values()):
            recovered = section_model.witness(splitting_type)
            assert rank(recovered) == recovered.rows

    # A reducible squarefree modulus with both nonreal and real roots exercises
    # the exact gcd-splitting rank stratification.
    f = Poly((t**2 + 1) * (t - 2), t, domain=QQ)
    test_matrix = Matrix([[t**2 + 1, 0], [0, t - 2]])
    assert rank_at_roots(test_matrix, f) == 1
    return True


def main(argv=None):
    parser = argparse.ArgumentParser(description="精确最小阶功能观测器 DEC/OPT/FIND 求解器（Kronecker 主线）")
    parser.add_argument("input", nargs="?", type=Path, help="JSON file containing A, C, L0, and optionally q")
    parser.add_argument("--example", action="store_true", help="运行 Fernando 2026b 八维算例")
    parser.add_argument("--self-test", action="store_true", help="run built-in exact regression tests")
    parser.add_argument(
        "--mode", choices=["row-slots", "row-full-rank", "output-independent"],
        default="row-slots", help="选择行模型（默认 row-slots）"
    )
    parser.add_argument("--q", type=int, default=None, help="requested observer order; omit to compute OPT")
    parser.add_argument("--output", type=Path, default=None, help="write the full result and witness as JSON")
    args = parser.parse_args(argv)

    if args.self_test:
        run_self_tests()
        print("PASS：Fernando 2026b 算例、相似变换协变、多列选列、精确根分层、行模型回归")
        return 0

    if args.example:
        data = FERNANDO_2026B_EXAMPLE
        A = matrix_from_data(data["A"], "A")
        C = matrix_from_data(data["C"], "C", A.cols)
        L0 = matrix_from_data(data["L0"], "L0", A.cols)
        input_q = None
    elif args.input is not None:
        A, C, L0, input_q = load_instance(args.input)
    else:
        parser.error("provide an input JSON file, --example, or --self-test")

    q = args.q if args.q is not None else input_q
    result = solve_instance(A, C, L0, q=q, mode=args.mode)

    print(f"mode = {result['mode']}")
    print(f"n = {A.rows}, rank(C) = {rank(C)}, r0 = {L0.rows}")
    print(f"observability rank = {result.get('observability_rank')}")
    print(f"rank increments = {result.get('observability_increments')}")
    print(f"right minimal indices = {result.get('right_minimal_indices')}")
    print(f"feasible orders = {result['feasible_orders']}")
    print(f"q_min = {result['q_min']}")

    if q is not None:
        print(f"DEC(q={q}) = {result['dec']}")
    if result.get("reason"):
        print(f"reason: {result['reason']}")
    if result.get("witness") is not None:
        print("FIND witness L =")
        sp.pprint(Matrix([[as_rational(x) for x in row] for row in result["witness"]]))
        verification = result["verification"]
        print("verification:")
        print(f"  rank([L;CA;C]) = {verification['rank_base']}")
        print(f"  rank([LA;L;CA;C]) = {verification['rank_extended']}")
        print(f"  (5a) = {verification['condition_5a']}")
        print(f"  pencil normal rank = {verification['pencil_normal_rank']}")
        print(f"  nonzero Smith factors = {verification['smith_nonzero_invariant_factors']}")
        print(f"  (5b) for every finite complex lambda = {verification['condition_5b_all_finite_complex_lambda']}")

    if args.output is not None:
        args.output.write_text(json.dumps(result, indent=2, ensure_ascii=False), encoding="utf-8")
        print(f"Wrote result JSON: {args.output}")

    if q is not None and not result["dec"]:
        return 1
    if result.get("witness") is None and result["q_min"] is None:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
