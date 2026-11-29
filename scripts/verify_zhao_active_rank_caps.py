#!/usr/bin/env python3
"""Exact-rational active-branch rankwise R/T caps and aligned energy.

Uses the verified unrestricted count mesh to convert global zero counts
into class-rank lower bounds for the first zero of the high-class suffix.
For each support threshold v, it replays:
  * fixed-class R bounds with N*=3,4,5,6 and takes the best certified cap;
  * fixed-class T count rows with a separately selected scale at each mesh node.
The support caps are replaced by their suffix maxima, producing
nonincreasing cap arrays in class-rank order.  The countable aligned-cap
lemma is then replayed by exact rational greedy filling.

This script also handles all three active allocations:
  (m,k)=(1,1): one low zero in one low class;
  (m,k)=(2,1): two low zeros in one class;
  (m,k)=(2,2): one low zero in each of two classes.

It is a rational relaxation certificate conditional on Zhao's imported
zero-location, fixed-class and unrestricted estimates; it does not by
itself establish the full theorem or the other zero-location branches.
"""
from __future__ import annotations

import math
from fractions import Fraction as F

import verify_zhao_middle_case_lambda_1466_exploratory as M
import verify_zhao_active_count_mesh as C

A = M.A
U = M.U
LEVELS = C.LEVELS
BOXES = C.BOXES
PREFIX_X = M.PREFIX_X
MESH = M.MESH
NSTAR_VALUES = (3, 4, 5, 6)
R_SCALE_CANDIDATES = tuple(F(n, 10) for n in (8, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30))
LOW_X_ONE = F(1229, 1000)
LOW_X_TWO = F(1213, 1000)
SCALE = 10**6


def ceil_scaled(x: F, scale: int = SCALE) -> F:
    n = (x.numerator * scale + x.denominator - 1) // x.denominator
    return F(n, scale)


def suffix_maximum(values: list[F]) -> list[F]:
    out = [F(0)] * len(values)
    running = F(0)
    for i in range(len(values) - 1, -1, -1):
        running = max(running, values[i])
        out[i] = running
    return out


def active_zero_count_rows(a: F) -> list[int]:
    """Unrestricted count caps at all levels, computed once per active box."""
    raw = []
    for node in LEVELS:
        x = C.choose_x(a, node)
        cap, _, _, gap = M.unrestricted_count_upper(a, x, node)
        if gap <= 0:
            raise ArithmeticError("nonpositive unrestricted detector gap")
        raw.append(cap)
    cumulative = []
    current = 0
    for n in raw:
        current = max(current, n)
        cumulative.append(current)
    return cumulative


def active_high_rank_counts(cumulative: list[int], m: int) -> list[int]:
    """H_j bounds the number of post-low classes with first zero <= u_j."""
    H = [0]
    for j in range(1, len(LEVELS)):
        H.append(max(H[-1], cumulative[j] - m, 0))
    assert all(H[j] <= H[j + 1] for j in range(len(H) - 1))
    return H


def choose_fixed_R_scales(v: F, node: F = U, top_n: int = 3) -> tuple[F, ...]:
    """Float scan selects a few scales; every retained scale is replayed exactly."""
    vf, uf = float(v), float(node)
    scored: list[tuple[float, F]] = []
    for x in R_SCALE_CANDIDATES:
        if x < max(F(3, 5), F(4, 5) * v) or 2 / x >= A:
            continue
        xf = float(x)
        den = C.g_float(-vf / xf)
        if den <= 0:
            continue
        psi = C.g_float((uf - vf) / xf) / den
        xi = (8.0 * (1.0 / 3.0) * xf / 15.0) / den
        delta = psi - xi
        if delta > math.sqrt(float(M.EPSILON)):
            scored.append((delta * delta, x))
    scored.sort(reverse=True, key=lambda item: item[0])
    if not scored:
        raise ArithmeticError(f"no admissible fixed-class R scale for support {v}")
    return tuple(x for _, x in scored[:top_n])


def fixed_R_support_cap(v: F) -> tuple[F, int, F]:
    """Best exact-rational R cap among the top detector scales in a coarse scan."""
    candidates: list[tuple[F, int, F]] = []
    for x in choose_fixed_R_scales(v):
        for nstar in NSTAR_VALUES:
            result = M.fixed_R_cap(
                first_lower=v,
                second_lower=v,
                third_lower=v,
                x=x,
                nstar=nstar,
            )
            candidates.append((result["R_cap"], nstar, result["R_raw_upper"]))
    return min(candidates, key=lambda x: x[0])


def choose_fixed_T_scale(a: F, node: F) -> F:
    """Coarse scale selection; the chosen scale is replayed exactly."""
    af, nf = float(a), float(node)
    best_x = None
    best_delta_sq = -1.0
    for numerator in range(60, 401, 5):
        x = F(numerator, 100)
        xf = float(x)
        if x < max(F(3, 5), F(4, 5) * a):
            continue
        den = C.g_float(-af / xf)
        if den <= 0:
            continue
        psi = C.g_float((nf - af) / xf) / den
        xi = (8.0 * (1.0 / 3.0) * xf / 15.0) / den
        delta = psi - xi
        # Zhao's detector requires Delta >= sqrt(epsilon), not merely
        # |Delta| >= sqrt(epsilon); reject every negative-Delta candidate.
        if delta > math.sqrt(float(M.EPSILON)) and delta * delta > best_delta_sq:
            best_delta_sq = delta * delta
            best_x = x
    if best_x is None:
        raise ArithmeticError(f"no fixed-class T detector scale for a={a}, u={node}")
    return best_x


def fixed_T_support_cap(v: F) -> tuple[F, tuple[int, ...]]:
    rows = []
    for node in MESH:
        x = choose_fixed_T_scale(v, node)
        # Exact rational replay of the selected scale.
        rows.append(M.detector_row(v, None, x, node))
    rows_tuple = tuple(rows)
    raw = M.t_envelope(rows_tuple)
    return ceil_scaled(raw), rows_tuple


def greedy_aligned_energy(
    rank_R_caps: list[F],
    rank_T_caps: list[F],
    tail_R_cap: F,
    tail_T_cap: F,
    budget_R: F,
    budget_T: F,
) -> tuple[F, dict[str, F | int]]:
    """Exact common-order greedy fill for finite cap prefix + constant tail."""
    if len(rank_R_caps) != len(rank_T_caps):
        raise ValueError("R/T rank cap arrays must have equal length")
    rem_R, rem_T = budget_R, budget_T
    gR: list[F] = []
    gT: list[F] = []
    for a_i, b_i in zip(rank_R_caps, rank_T_caps):
        vR = min(a_i, max(F(0), rem_R))
        vT = min(b_i, max(F(0), rem_T))
        gR.append(vR)
        gT.append(vT)
        rem_R -= vR
        rem_T -= vT

    qR = rem_R.numerator * tail_R_cap.denominator // (
        rem_R.denominator * tail_R_cap.numerator
    ) if tail_R_cap > 0 else 0
    qT = rem_T.numerator * tail_T_cap.denominator // (
        rem_T.denominator * tail_T_cap.numerator
    ) if tail_T_cap > 0 else 0
    rR = rem_R - qR * tail_R_cap
    rT = rem_T - qT * tail_T_cap
    if rR < 0 or rT < 0 or (tail_R_cap and rR >= tail_R_cap) or (tail_T_cap and rT >= tail_T_cap):
        raise ArithmeticError("invalid greedy tail remainder")

    energy = sum((x + y) ** 2 for x, y in zip(gR, gT))
    tail_len = max(qR + (1 if rR else 0), qT + (1 if rT else 0))
    for j in range(tail_len):
        x = tail_R_cap if j < qR else (rR if j == qR else F(0))
        y = tail_T_cap if j < qT else (rT if j == qT else F(0))
        energy += (x + y) ** 2

    return energy, {
        "qR": qR, "rR": rR, "qT": qT, "rT": rT,
        "prefix_R_used": budget_R - rem_R,
        "prefix_T_used": budget_T - rem_T,
        "tail_R_cap": tail_R_cap,
        "tail_T_cap": tail_T_cap,
        "prefix_length": len(rank_R_caps),
    }


def active_rank_caps(
    cumulative: list[int],
    m: int,
    env_R: list[F],
    env_T: list[F],
) -> tuple[list[F], list[F], F, F, list[int]]:
    H = active_high_rank_counts(cumulative, m)
    # A class in H_{j-1}<i<=H_j has lambda_{i,1}>u_{j-1}.
    total_rank = H[-1]
    rank_R: list[F] = []
    rank_T: list[F] = []
    for j in range(1, len(LEVELS)):
        number = H[j] - H[j - 1]
        if number:
            rank_R.extend([env_R[j - 1]] * number)
            rank_T.extend([env_T[j - 1]] * number)
    assert len(rank_R) == total_rank == len(rank_T)
    assert all(rank_R[i] >= rank_R[i + 1] for i in range(max(0, len(rank_R) - 1)))
    assert all(rank_T[i] >= rank_T[i + 1] for i in range(max(0, len(rank_T) - 1)))
    return rank_R, rank_T, env_R[-1], env_T[-1], H


def detector_T_cap_known(a: F, known_upper: tuple[F, ...]) -> F:
    """Fixed-class T envelope using known zero upper positions (one or two)."""
    rows = []
    for x, node in zip(PREFIX_X, MESH):
        den_lo, den_hi = M.g_negative_bounds(a / x)
        gn_lo, gn_hi = M.g_positive_bounds((node - a) / x)
        xi_upper = (8 * M.PHI * x / 15) / den_lo
        delta_lower = gn_lo / den_hi - xi_upper
        if delta_lower <= 0:
            raise ArithmeticError("nonpositive prefix Delta")
        d_lower = F(0)
        for b in known_upper:
            if node >= b:
                gb_lo, _ = M.g_positive_bounds((b - a) / x)
                d_lower += max(F(0), (gb_lo - gn_hi) / den_hi)
        coefficient = delta_lower**2 - M.EPSILON
        if coefficient <= 0:
            raise ArithmeticError("nonpositive prefix detector coefficient")
        threshold = (1 - 2 * delta_lower * d_lower) / coefficient
        cap = max(0, threshold.numerator // threshold.denominator)
        assert (cap + 1) * coefficient + 2 * delta_lower * d_lower > 1
        rows.append(cap)
    return ceil_scaled(M.t_envelope(tuple(rows)))


def low_R_cap(a: F, m_same_class: int) -> F:
    """Low-class R cap over the top coarse-scanned detector scales."""
    second = a if m_same_class == 2 else F(23, 25)
    candidates = []
    for x in choose_fixed_R_scales(a, U, top_n=3):
        for nstar in (3, 4, 5, 6):
            candidates.append(
                M.fixed_R_cap(a, second, F(23, 25), x, nstar=nstar)["R_cap"]
            )
    return min(candidates)


def main() -> None:
    # Global aggregate budgets for the suffix whose support is >=.92.
    U_R = ceil_scaled(M.unrestricted_R_budget(F(23, 25), F(4, 5)))
    _, _, U_T = M.aggregate_T_budget(F(23, 25))
    assert U_R > 0 and U_T > 0

    # Support-dependent uniform class caps (65 rational detector levels).
    support_R = []
    support_T = []
    for v in LEVELS:
        r_cap, _, _ = fixed_R_support_cap(v)
        t_cap, _ = fixed_T_support_cap(v)
        support_R.append(r_cap)
        support_T.append(t_cap)
    env_R = suffix_maximum(support_R)
    env_T = suffix_maximum(support_T)

    worst_total = F(0)
    closed = 0
    case_count = 0
    for box_index, (a, b) in enumerate(BOXES, start=1):
        cumulative = active_zero_count_rows(a)
        prefix_T_one = detector_T_cap_known(a, (b,))
        prefix_T_second = detector_T_cap_known(a, (F(23, 25),))
        prefix_T_two = detector_T_cap_known(a, (b, F(23, 25)))

        # (m,k)=(1,1): one low class containing one low zero.
        rank_R, rank_T, tail_R, tail_T, H = active_rank_caps(
            cumulative, 1, env_R, env_T
        )
        high_energy, _ = greedy_aligned_energy(
            rank_R, rank_T, tail_R, tail_T, U_R, U_T
        )
        R_low = low_R_cap(a, 1)
        total = (R_low + prefix_T_one) ** 2 + high_energy
        case_count += 1
        worst_total = max(worst_total, total)
        status = "CLOSED" if total < 1 else "OPEN"
        if total < 1:
            closed += 1
        print(
            f"box {box_index:02d} [{a},{b}] (m,k)=(1,1): "
            f"lowR={R_low}, lowT={prefix_T_one}, H(1.24)={H[-1]}, "
            f"highQ={ceil_scaled(high_energy)}, totalQ={ceil_scaled(total)} [{status}]"
        )

        # (m,k)=(2,1): two low zeros in one class.
        rank_R, rank_T, tail_R, tail_T, H = active_rank_caps(
            cumulative, 2, env_R, env_T
        )
        high_energy, _ = greedy_aligned_energy(
            rank_R, rank_T, tail_R, tail_T, U_R, U_T
        )
        R_low = low_R_cap(a, 2)
        total = (R_low + prefix_T_two) ** 2 + high_energy
        case_count += 1
        worst_total = max(worst_total, total)
        status = "CLOSED" if total < 1 else "OPEN"
        if total < 1:
            closed += 1
        print(
            f"box {box_index:02d} [{a},{b}] (m,k)=(2,1): "
            f"lowR={R_low}, lowT={prefix_T_two}, H(1.24)={H[-1]}, "
            f"highQ={ceil_scaled(high_energy)}, totalQ={ceil_scaled(total)} [{status}]"
        )

        # (m,k)=(2,2): two low classes, one low zero in each.
        R_low = low_R_cap(a, 1)
        prefix_energy = (
            (R_low + prefix_T_one) ** 2
            + (R_low + prefix_T_second) ** 2
        )
        total = prefix_energy + high_energy
        case_count += 1
        worst_total = max(worst_total, total)
        status = "CLOSED" if total < 1 else "OPEN"
        if total < 1:
            closed += 1
        print(
            f"box {box_index:02d} [{a},{b}] (m,k)=(2,2): "
            f"lowR={R_low}, lowT1={prefix_T_one}, lowT2={prefix_T_second}, "
            f"H(1.24)={H[-1]}, highQ={ceil_scaled(high_energy)}, "
            f"totalQ={ceil_scaled(total)} [{status}]"
        )

    print("support cap rows =", len(LEVELS))
    print("support R first/last =", support_R[0], support_R[-1])
    print("support T first/last =", support_T[0], support_T[-1])
    print("high aggregate budgets R,T =", U_R, U_T)
    print("allocation-box combinations =", case_count)
    print("cap-only combinations below one =", closed)
    print("worst exact active-box cap-only energy <=", ceil_scaled(worst_total))
    print("PASS: exact-rational active rankwise cap and energy replay")
    print("BOUNDARY: a sub-unity result here only closes this active box/allocation branch; all other Zhao cases and the global analytic transfer remain separate.")


if __name__ == "__main__":
    main()
