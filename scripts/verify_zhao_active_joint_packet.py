#!/usr/bin/env python3
"""Exact-rational joint packet bound for Zhao's active first-zero branch.

The LP solver is used only to discover candidate dual multipliers. Each
multiplier is rounded upward to a rational grid, and the complete dual
feasibility inequalities and dual objective are then checked with Fraction.
No floating-point LP objective is accepted as a proof bound.

The active branch is [0.40, 0.60]. It enumerates:
  (1,1): one zero <= .92 in one class;
  (2,1): two zeros <= .92 in one class;
  (2,2): one zero <= .92 in each of two classes.

Zhao's N(1.09 log(1/lambda_1)) <= 1 cutoff gives a rational lower bound
for the second low zero. For the first three boxes this makes the m=2
allocations impossible; for the remaining boxes it strengthens the
objective contribution of the second low zero.

This closes only the active [0.40,0.60] branch of the imported
zero-packet argument. It does not prove the other first-zero cases or
the pointwise minor-arc estimate needed for strong Goldbach.
"""
from __future__ import annotations

import math
from fractions import Fraction as F
from functools import lru_cache

import numpy as np
from scipy.optimize import linprog

import verify_zhao_middle_case_lambda_1466_exploratory as M
import verify_zhao_active_count_mesh as C
import verify_zhao_active_rank_caps as R


A = M.A
U = M.U
EPS = M.EPSILON
PHI = M.PHI
LEVELS = C.LEVELS
BOXES = C.BOXES
MESH = M.MESH
DUAL_SCALE = 10**12

# Zhao's fixed-class weighted-density parameters from Note 0022.
XT = F(29, 1000)
YT = F(83, 1000)
ZT = F(52, 1000)
KF = 2 * (PHI + 3 * XT + YT + ZT)


def ceil_fraction(x: F, scale: int = 10**9) -> F:
    """The least multiple of 1/scale not smaller than x."""
    return F((x.numerator * scale + x.denominator - 1) // x.denominator,
             scale)


def exp_upper(s: F) -> F:
    return M.exp_negative_bounds(s)[1]


def exp_lower(s: F) -> F:
    return M.exp_negative_bounds(s)[0]


def density_constant() -> F:
    """Outward rational upper bound for C_0(XT,YT,ZT,U), lambda_w=0."""
    b1 = M.B_upper(PHI + XT + YT, U, F(0))
    b2 = M.B_upper(ZT, U, F(0))
    sqrt_upper = M.ceil_sqrt_scaled(b1 * b2, 10**9)
    prefactor = (1 / (XT * ZT)) * (F(1, 2) + (PHI + XT) / YT)
    return ceil_fraction(prefactor * sqrt_upper, 10**9)


CF = density_constant()
TAIL_OBJECTIVE = 100 * exp_upper(M.TAIL_END * M.B_A)


@lru_cache(maxsize=None)
def g_pos(s: F) -> tuple[F, F]:
    return M.g_positive_bounds(s)


@lru_cache(maxsize=None)
def g_neg(s: F) -> tuple[F, F]:
    return M.g_negative_bounds(s)


@lru_cache(maxsize=None)
def psi_difference_lower(a: F, x: F, node: F, right: F) -> F:
    """Lower bound for psi(right)-psi(node), with right <= node."""
    den_lo, den_hi = g_neg(a / x)
    gr_lo, _ = g_pos((right - a) / x)
    _, gn_hi = g_pos((node - a) / x)
    return max(F(0), (gr_lo - gn_hi) / den_hi)


def fixed_detector(a: F, x: F, node: F) -> tuple[F, F]:
    den_lo, den_hi = g_neg(a / x)
    gn_lo, _ = g_pos((node - a) / x)
    xi_upper = (8 * PHI * x / 15) / den_lo
    delta_lower = gn_lo / den_hi - xi_upper
    base = delta_lower**2 - EPS
    if delta_lower <= 0 or base <= 0:
        raise ArithmeticError(("fixed detector margin", a, x, node))
    return delta_lower, base


def unrestricted_detector(a: F, x: F, node: F) -> tuple[F, F, F]:
    den_lo, den_hi = g_neg(a / x)
    gn_lo, _ = g_pos((node - a) / x)
    xi_lower = (8 * PHI * x / 15) / den_hi
    xi_upper = (8 * PHI * x / 15) / den_lo
    delta_lower = gn_lo / den_hi - xi_upper
    gap = delta_lower**2 - xi_upper - EPS
    if delta_lower <= 0 or gap <= 0:
        raise ArithmeticError(("unrestricted detector margin", a, x, node))
    return delta_lower, xi_lower, gap


def choose_unrestricted_scale(a: F, node: F) -> F | None:
    """Floating scan only proposes x; unrestricted_detector verifies it exactly."""
    best_x = None
    best_ratio = float("inf")
    for numerator in range(60, 401, 5):
        x = F(numerator, 100)
        if x < max(F(3, 5), F(4, 5) * a):
            continue
        xf = float(x)
        den = C.g_float(-float(a) / xf)
        if den <= 0:
            continue
        delta = (C.g_float((float(node) - float(a)) / xf) / den
                 - (8.0 * float(PHI) * xf / 15.0) / den)
        xi = (8.0 * float(PHI) * xf / 15.0) / den
        gap = delta * delta - xi - float(EPS)
        if gap <= 1e-7:
            continue
        ratio = (1.0 - xi) / gap
        if ratio < best_ratio:
            best_ratio = ratio
            best_x = x
    return best_x


def upward_dual(marginals: np.ndarray) -> list[F]:
    """Convert HiGHS duals to nonnegative rational multipliers."""
    out: list[F] = []
    for value in marginals:
        y = -float(value)
        # Negative zero/tiny numerical noise is discarded; exact feasibility
        # below decides whether the resulting rational vector is acceptable.
        if y < 0 and y > -1e-8:
            y = 0.0
        if y < 0:
            raise ArithmeticError(f"negative LP dual multiplier: {y}")
        numerator = math.ceil(y * DUAL_SCALE)
        out.append(F(numerator, DUAL_SCALE))
    return out


def exact_dual_objective(
    rows: list[list[F]],
    rhs: list[F],
    objective: list[F],
    dual: list[F],
    extra: F = F(0),
) -> tuple[F, F]:
    """Return exact minimum dual slack and exact dual objective upper bound."""
    if len(rows) != len(rhs) or len(rows) != len(dual):
        raise ArithmeticError("dual dimensions do not match")
    if any(y < 0 for y in dual):
        raise ArithmeticError("negative rational dual multiplier")
    nvars = len(objective)
    min_slack: F | None = None
    for i in range(nvars):
        lhs = sum((dual[j] * rows[j][i] for j in range(len(rows))), F(0))
        slack = lhs - objective[i]
        min_slack = slack if min_slack is None else min(min_slack, slack)
        if slack < 0:
            raise ArithmeticError(("infeasible rational dual", i, slack))
    value = sum((dual[j] * rhs[j] for j in range(len(rows))), F(0))
    return min_slack or F(0), value + extra


def fine_cutoffs(v: F) -> list[F]:
    grid = [F(92, 100) + F(j, 200) for j in range(65)
            if F(92, 100) + F(j, 200) >= v]
    if not grid or grid[0] != v:
        grid = [v] + grid
    return grid + list(MESH)


def solve_class_joint_cap(v: F) -> tuple[F, F]:
    """Bound S_i=sum exp(-A lambda) for a class with all defects >= v."""
    endpoints = fine_cutoffs(v)
    rights = endpoints
    lefts = [v] + endpoints[:-1]
    nvars = len(rights)
    rows: list[list[F]] = []
    rhs: list[F] = []

    for j, node in enumerate(endpoints):
        x = R.choose_fixed_T_scale(v, node)
        delta, base = fixed_detector(v, x, node)
        diffs = [psi_difference_lower(v, x, node, right)
                 for right in rights[:j + 1]]
        rows.append([base + 2 * delta * d for d in diffs]
                    + [F(0)] * (nvars - j - 1))
        rhs.append(F(1))

        xg = choose_unrestricted_scale(v, node)
        if xg is not None:
            delta_g, xi_lower, gap = unrestricted_detector(v, xg, node)
            diffs_g = [psi_difference_lower(v, xg, node, right)
                       for right in rights[:j + 1]]
            rows.append([gap + 2 * delta_g * d for d in diffs_g]
                        + [F(0)] * (nvars - j - 1))
            rhs.append(F(1) - xi_lower)

    rows.append([exp_lower(KF * max(right, U)) for right in rights])
    rhs.append((1 + EPS) * CF)

    objective = [exp_upper(A * left) for left in lefts]
    result = linprog(
        -np.asarray([float(x) for x in objective]),
        A_ub=np.asarray([[float(x) for x in row] for row in rows]),
        b_ub=np.asarray([float(x) for x in rhs]),
        bounds=(0, None),
        method="highs",
    )
    if not result.success:
        raise RuntimeError(("class LP failed", v, result.message))

    dual = upward_dual(result.ineqlin.marginals)
    slack, value = exact_dual_objective(
        rows, rhs, objective, dual, extra=TAIL_OBJECTIVE
    )
    return ceil_fraction(value), slack


def solve_prefix_class_cap(
    a: F,
    known_uppers: tuple[F, ...],
    known_lowers: tuple[F, ...],
) -> tuple[F, F]:
    """Bound a low-prefix class, counting known zeros only once cutoff reaches
    their stated upper bound.

    The additional-zero variables have support > .92 because the allocation
    specifies the exact number of zeros <= .92. The detector rows use the
    weaker class support a, which is valid.
    """
    if len(known_uppers) != len(known_lowers):
        raise ValueError("known zero upper/lower lists differ in length")

    endpoints = list(LEVELS) + list(MESH)
    rights = endpoints
    lefts = [endpoints[0]] + endpoints[:-1]
    nvars = len(rights)
    rows: list[list[F]] = []
    rhs: list[F] = []

    known_objective = sum((exp_upper(A * lower)
                           for lower in known_lowers), F(0))
    known_density = len(known_uppers) * exp_lower(KF * U)

    for j, node in enumerate(endpoints):
        x = R.choose_fixed_T_scale(a, node)
        delta, base = fixed_detector(a, x, node)

        # A known zero with upper bound b is certainly counted only if node>=b.
        counted = [b for b in known_uppers if node >= b]
        known_d = sum((psi_difference_lower(a, x, node, b)
                       for b in counted), F(0))
        known_coeff = len(counted) * base + 2 * delta * known_d
        b_rhs = F(1) - known_coeff
        if b_rhs < 0:
            raise ArithmeticError(("negative prefix detector RHS",
                                   a, known_uppers, node, b_rhs))

        diffs = [psi_difference_lower(a, x, node, right)
                 for right in rights[:j + 1]]
        rows.append([base + 2 * delta * d for d in diffs]
                    + [F(0)] * (nvars - j - 1))
        rhs.append(b_rhs)

    rows.append([exp_lower(KF * max(right, U)) for right in rights])
    rhs.append((1 + EPS) * CF - known_density)
    if rhs[-1] < 0:
        raise ArithmeticError(("negative prefix density RHS", a, known_uppers))

    objective = [exp_upper(A * left) for left in lefts]
    result = linprog(
        -np.asarray([float(x) for x in objective]),
        A_ub=np.asarray([[float(x) for x in row] for row in rows]),
        b_ub=np.asarray([float(x) for x in rhs]),
        bounds=(0, None),
        method="highs",
    )
    if not result.success:
        raise RuntimeError(("prefix LP failed", a, known_uppers, result.message))

    dual = upward_dual(result.ineqlin.marginals)
    slack, value = exact_dual_objective(
        rows, rhs, objective, dual,
        extra=TAIL_OBJECTIVE + known_objective,
    )
    return ceil_fraction(value), slack


def log_cutoff_lower(b: F) -> F:
    """Rational lower bound for 1.09 log(1/b), using 24 positive terms."""
    return F(109, 100) * sum((F(1) - b)**j / j for j in range(1, 25))


def greedy_caps(caps: list[F], tail: F, budget: F, length: int) -> tuple[list[F], F]:
    out: list[F] = []
    remaining = budget
    for i in range(length):
        cap = caps[i] if i < len(caps) else tail
        value = min(cap, max(F(0), remaining))
        out.append(value)
        remaining -= value
    return out, remaining


def concave_majorant_slopes(prefix_bounds: list[F]) -> list[F]:
    """Slopes of the least concave majorant of (k,prefix_bounds[k])."""
    hull: list[tuple[int, F]] = []
    for k, value in enumerate(prefix_bounds):
        hull.append((k, value))
        while len(hull) >= 3:
            x1, y1 = hull[-3]
            x2, y2 = hull[-2]
            x3, y3 = hull[-1]
            s1 = (y2 - y1) / (x2 - x1)
            s2 = (y3 - y2) / (x3 - x2)
            if s1 < s2:
                hull.pop(-2)
            else:
                break

    slopes: list[F] = []
    for (x1, y1), (x2, y2) in zip(hull, hull[1:]):
        slope = (y2 - y1) / (x2 - x1)
        if slope < 0:
            raise ArithmeticError("negative concave-majorant slope")
        slopes.extend([slope] * (x2 - x1))
    if any(slopes[i] < slopes[i + 1] for i in range(len(slopes) - 1)):
        raise ArithmeticError("concave-majorant slopes are not nonincreasing")
    return slopes


def high_suffix_energy(
    a: F,
    m: int,
    env_r: list[F],
    env_t: list[F],
    env_s: list[F],
    budget_r: F,
    budget_t: F,
) -> F:
    cumulative: list[int] = []
    current = 0
    for node in LEVELS:
        x = C.choose_x(a, node)
        count = M.unrestricted_count_upper(a, x, node)[0]
        current = max(current, count)
        cumulative.append(current)

    h = [0]
    for j in range(1, len(LEVELS)):
        h.append(max(h[-1], cumulative[j] - m, 0))
    nclasses = h[-1]

    rank_r: list[F] = []
    rank_t: list[F] = []
    rank_s: list[F] = []
    for j in range(1, len(LEVELS)):
        number = h[j] - h[j - 1]
        if number:
            rank_r.extend([env_r[j - 1]] * number)
            rank_t.extend([env_t[j - 1]] * number)
            rank_s.extend([env_s[j - 1]] * number)
    if not (len(rank_r) == len(rank_t) == len(rank_s) == nclasses):
        raise ArithmeticError("rank-cap list lengths disagree")

    # The independent R/T budgets give one valid prefix majorant.
    # The per-class joint S cap gives a second; take their pointwise minimum.
    length = nclasses + 500
    greedy_r, rem_r = greedy_caps(rank_r, env_r[-1], budget_r, length)
    greedy_t, rem_t = greedy_caps(rank_t, env_t[-1], budget_t, length)
    if rem_r != 0 or rem_t != 0:
        raise ArithmeticError(("tail length did not exhaust budgets", rem_r, rem_t))

    prefix_bounds = [F(0)]
    sum_independent = F(0)
    sum_joint = F(0)
    for i in range(length):
        sum_independent += greedy_r[i] + greedy_t[i]
        joint_cap = rank_s[i] if i < nclasses else env_s[-1]
        sum_joint += joint_cap
        prefix_bounds.append(min(sum_independent, sum_joint))

    slopes = concave_majorant_slopes(prefix_bounds)
    if len(slopes) != length:
        raise ArithmeticError("wrong concave-majorant length")
    return sum((x * x for x in slopes), F(0))


def main() -> None:
    print("Building 65 exact-dual classwise joint packet caps...")
    class_caps: list[F] = []
    min_dual_slack = F(10**100)
    for v in LEVELS:
        cap, slack = solve_class_joint_cap(v)
        class_caps.append(cap)
        min_dual_slack = min(min_dual_slack, slack)
    env_s = R.suffix_maximum(class_caps)

    print("Building the R/T class caps and aggregate budgets...")
    support_r = []
    support_t = []
    for v in LEVELS:
        r_cap, _, _ = R.fixed_R_support_cap(v)
        t_cap, _ = R.fixed_T_support_cap(v)
        support_r.append(r_cap)
        support_t.append(t_cap)
    env_r = R.suffix_maximum(support_r)
    env_t = R.suffix_maximum(support_t)

    budget_r = M.ceil_scaled(M.unrestricted_R_budget(F(23, 25), F(4, 5)))
    _, _, budget_t = M.aggregate_T_budget(F(23, 25))
    if budget_r <= 0 or budget_t <= 0:
        raise ArithmeticError("nonpositive aggregate mass budget")

    branch_rows = []
    for box_index, (a, b) in enumerate(BOXES, start=1):
        print(f"Prefix LPs and high suffix: box {box_index:02d}/21")
        ub = log_cutoff_lower(b)

        # Exactly one zero <= .92 in the (1,1) allocation.
        cap_one, slack_one = solve_prefix_class_cap(a, (b,), (a,))
        min_dual_slack = min(min_dual_slack, slack_one)
        high_one = high_suffix_energy(
            a, 1, env_r, env_t, env_s, budget_r, budget_t
        )
        total_one = cap_one**2 + high_one

        if ub >= F(23, 25):
            # N(.92)<=2 and N(ub)<=1 contradict the two-zero allocation.
            branch_rows.append((box_index, ub, total_one, None, None, None))
            continue

        # Two zeros in one class: lambda_1<=b and lambda_2>ub, lambda_2<=.92.
        cap_same, slack_same = solve_prefix_class_cap(
            a, (b, F(23, 25)), (a, ub)
        )
        min_dual_slack = min(min_dual_slack, slack_same)

        # Two classes: first class has lambda_1<=b; second class has
        # lambda_1>ub and lambda_1<=.92.
        cap_second, slack_second = solve_prefix_class_cap(
            a, (F(23, 25),), (ub,)
        )
        min_dual_slack = min(min_dual_slack, slack_second)

        high_two = high_suffix_energy(
            a, 2, env_r, env_t, env_s, budget_r, budget_t
        )
        total_same = cap_same**2 + high_two
        total_separate = cap_one**2 + cap_second**2 + high_two

        branch_rows.append((
            box_index, ub, total_one, total_same, total_separate, high_two
        ))

    one_values = [(row[2], row[0]) for row in branch_rows]
    same_values = [(row[3], row[0]) for row in branch_rows if row[3] is not None]
    separate_values = [(row[4], row[0]) for row in branch_rows if row[4] is not None]
    maxima = {
        "one": max(one_values),
        "same": max(same_values),
        "separate": max(separate_values),
    }
    closed_one = sum(value < 1 for value, _ in one_values)
    closed_same = sum(value < 1 for value, _ in same_values)
    closed_separate = sum(value < 1 for value, _ in separate_values)
    impossible = 21 - len(same_values)

    if min_dual_slack < 0:
        raise ArithmeticError("a rational dual feasibility check failed")
    if (closed_one, closed_same, closed_separate, impossible) != (21, 18, 18, 3):
        raise ArithmeticError((
            "active branch did not close in the expected allocation count",
            closed_one, closed_same, closed_separate, impossible,
        ))
    if any(value >= 1 for value, _ in one_values + same_values + separate_values):
        raise ArithmeticError("an active-branch packet energy upper bound is >= 1")

    print("PASS: exact rational dual feasibility for 65 class caps and 63 prefix LPs")
    print("minimum exact dual slack =", float(min_dual_slack))
    print("joint support caps: first/last =", class_caps[0], class_caps[-1])
    print("aggregate R,T budgets =", budget_r, budget_t)
    print("allocation summary: (1,1) 21/21 closed")
    print("allocation summary: (2,1) 18/18 feasible closed; 3 impossible")
    print("allocation summary: (2,2) 18/18 feasible closed; 3 impossible")
    for name, (value, box) in maxima.items():
        print(f"worst {name} packet-energy upper bound: box {box:02d}, "
              f"{ceil_fraction(value)}")
    print("PASS: all active [0.40,0.60] allocation/box cases closed")
    print("BOUNDARY: conditional on Zhao's imported zero-location, detector, "
          "and weighted-density lemmas; other first-zero branches and the "
          "pointwise minor-arc problem remain open.")


if __name__ == "__main__":
    main()
