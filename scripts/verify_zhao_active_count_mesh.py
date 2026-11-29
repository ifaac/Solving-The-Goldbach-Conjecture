#!/usr/bin/env python3
"""Exact-rational active-branch unrestricted zero-count mesh at A=263/80.

For each active box [a,b] in [0.40,0.60], this script:
  * chooses detector scales by a floating-point coarse scan only;
  * replays every chosen scale using exact rational transform enclosures;
  * certifies the unrestricted count N(u_j) at 65 levels from 0.92 to 1.24;
  * converts those zero counts into rankwise upper bounds for the number
    of high classes whose first zero is at or below each mesh point.

The class-rank inference uses only disjointness of the zero multisets:
each high class beginning by u_j contributes at least one zero by u_j.
The script does not identify a first-zero interval with a class rank.
It is a count-mesh component, not yet the final packet-energy certificate.
"""
from __future__ import annotations

import math
from fractions import Fraction as F

import verify_zhao_middle_case_lambda_1466_exploratory as M

EPSILON = F(1, 10**8)
PHI = F(1, 3)

BOXES = (
    (F(40, 100), F(405, 1000)),
    (F(405, 1000), F(41, 100)),
    *((F(n, 100), F(n + 1, 100)) for n in range(41, 60)),
)
LEVELS = tuple(F(92, 100) + F(j, 200) for j in range(65))
X_GRID = tuple(F(n, 100) for n in range(60, 181))


def g_float(s: float) -> float:
    """Coarse Simpson scan only; no floating result is used in certification."""
    steps = 80
    h = 2.0 / steps
    total = 0.0
    for j in range(steps + 1):
        t = j * h
        g = ((2.0 - t) ** 3 * (4.0 + 6.0 * t + t * t)) / 30.0
        term = g * math.exp(-s * t)
        weight = 1.0 if j in (0, steps) else (4.0 if j % 2 else 2.0)
        total += weight * term
    return total * h / 3.0


def choose_x(a: F, node: F) -> F:
    """Choose a candidate scale by coarse scan; exact replay follows."""
    af = float(a)
    uf = float(node)
    best = None
    best_ratio = float("inf")
    for x in X_GRID:
        xf = float(x)
        if xf < max(0.6, 0.8 * af):
            continue
        den = g_float(-af / xf)
        if den <= 0:
            continue
        psi = g_float((uf - af) / xf) / den
        xi = (8.0 * (1.0 / 3.0) * xf / 15.0) / den
        delta = psi - xi
        gap = delta * delta - xi - 1e-8
        if gap <= 1e-7:
            continue
        ratio = (1.0 - xi) / gap
        if ratio < best_ratio:
            best_ratio = ratio
            best = x
    if best is None:
        raise ArithmeticError(f"no candidate detector scale for a={a}, u={node}")
    return best


def main() -> None:
    total_rows = 0
    worst_count = 0
    for box_index, (a, b) in enumerate(BOXES, start=1):
        raw_counts = []
        scales = []
        minimum_margin = None
        for node in LEVELS:
            x = choose_x(a, node)
            cap, delta_lower, xi_upper, gap_lower = M.unrestricted_count_upper(
                a, x, node
            )
            if x < max(F(3, 5), F(4, 5) * a):
                raise AssertionError("detector support/scale hypothesis failed")
            if gap_lower <= 0:
                raise AssertionError("nonpositive exact detector margin")
            raw_counts.append(cap)
            scales.append(x)
            minimum_margin = gap_lower if minimum_margin is None else min(
                minimum_margin, gap_lower
            )
            total_rows += 1
        # N(u) is nondecreasing, so replace raw detector bounds by their
        # least nondecreasing majorant before making rank inferences.
        cumulative = []
        current = 0
        for cap in raw_counts:
            current = max(current, cap)
            cumulative.append(current)
        # The allocation fixes exactly m low zero positions at or below .92.
        # Zhao's N(.92)<=2 case tree therefore gives no additional early high
        # class at the base level.  At later nodes, subtract only these m
        # distinguished positions; any further zeros of the low class(es)
        # remain in N and merely make the resulting high-class count safer.
        h_one_low = [0] + [max(0, cumulative[j] - 1) for j in range(1, 65)]
        h_two_low = [0] + [max(0, cumulative[j] - 2) for j in range(1, 65)]
        assert all(h_one_low[i] <= h_one_low[i + 1] for i in range(64))
        assert all(h_two_low[i] <= h_two_low[i + 1] for i in range(64))
        worst_count = max(worst_count, cumulative[-1])

        print(
            f"box {box_index:02d} [{a},{b}]: "
            f"N(.92) <= {raw_counts[0]}, N(1.24) <= {cumulative[-1]}, "
            f"high-class ranks <= {h_one_low[-1]} (m=1), "
            f"{h_two_low[-1]} (m=2)"
        )
        print("  scales first/last =", scales[0], scales[-1])
        print("  count rows =", raw_counts)
        print("  cumulative rows =", cumulative)
        print("  high-class rank bounds m=1 =", h_one_low)
        print("  high-class rank bounds m=2 =", h_two_low)
        print("  minimum exact detector margin =", minimum_margin)

    print("PASS: exact-rational active unrestricted count mesh")
    print("boxes =", len(BOXES), "; levels per box =", len(LEVELS))
    print("exact detector rows =", total_rows)
    print("largest cumulative zero-count cap at 1.24 =", worst_count)
    print("BOUNDARY: rankwise counts are certified; R/T rank caps and packet energy remain to be combined.")


if __name__ == "__main__":
    main()
