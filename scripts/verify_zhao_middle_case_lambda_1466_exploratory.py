#!/usr/bin/env python3
"""Exact-rational first-class R/T caps in Zhao's [0.40, 0.60] case.

The zero-location input N_all(0.92) <= 2 leaves two allocations:
  (A) two different classes each contain one zero <= 0.92;
  (B) one class contains both zeros <= 0.92.

For the first i0 classes, the fixed-class R estimate is evaluated from
Zhao (3.42)--(3.43), with the monotonicity extension for larger first two
zero locations.  The T caps use fixed-class detector rows and the exact
Abel/summation-by-parts envelope.

For the remaining classes, every zero defect is >= 0.92.  The script
replays uniform R and T caps for that tail.  This is a local branch
certificate only: it does not prove the coupled packet-energy inequality.
"""
from fractions import Fraction as F
from math import factorial

A = F(263, 80)
U = F(733, 500)
EPSILON = F(1, 10**8)
PHI = F(1, 3)
B_A = F(2609, 1200)
TAIL_END = F(26, 5)

MESH = (
    U, F(31, 20), F(33, 20), F(9, 5), F(2), F(23, 10),
    F(13, 5), F(3), F(7, 2), F(4), F(9, 2), F(26, 5),
)
PREFIX_X = (
    F(7, 5), F(71, 50), F(36, 25), F(147, 100),
    F(149, 100), F(151, 100), F(153, 100), F(151, 100),
    F(149, 100), F(71, 50), F(13, 10), F(109, 100),
)
PREFIX_EXPECTED = None
TAIL_EXPECTED = None

MOMENTS = tuple(
    F(1, 30) * (
        F(32 * 2 ** (n + 1), n + 1)
        - F(40 * 2 ** (n + 3), n + 3)
        + F(20 * 2 ** (n + 4), n + 4)
        - F(2 ** (n + 6), n + 6)
    )
    for n in range(90)
)


def poly_mul(a: list[F], b: list[F]) -> list[F]:
    out = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    out[i + j] += x * y
    return out


def poly_pow(a: list[F], n: int) -> list[F]:
    out = [F(1)]
    for _ in range(n):
        out = poly_mul(out, a)
    return out


def exp_poly(degree: int, scale: F) -> list[F]:
    return [F((-1) ** n, factorial(n)) * scale**n for n in range(degree + 1)]


def g_positive_bounds(s: F) -> tuple[F, F]:
    """Outward rational bounds for G(s), s >= 0."""
    if s < 0:
        raise ValueError("G-positive argument must be nonnegative")
    lo_poly = poly_pow(exp_poly(21, s / 4), 4)
    hi_poly = poly_pow(exp_poly(22, s / 4), 4)
    lo = sum(c * MOMENTS[i] for i, c in enumerate(lo_poly))
    hi = sum(c * MOMENTS[i] for i, c in enumerate(hi_poly))
    if not 0 < lo <= hi:
        raise ArithmeticError("invalid positive-transform enclosure")
    return lo, hi


def g_negative_bounds(v: F) -> tuple[F, F]:
    """Positive Taylor series and geometric remainder for G(-v)."""
    if v < 0:
        raise ValueError("G-negative argument must be nonnegative")
    degree = 20
    lo = sum(v**n * MOMENTS[n] / factorial(n) for n in range(degree + 1))
    ratio = 2 * v / (degree + 2)
    if ratio >= 1:
        raise ValueError("geometric remainder ratio is not below one")
    rem = (
        v ** (degree + 1) * MOMENTS[degree + 1]
        / factorial(degree + 1) / (1 - ratio)
    )
    return lo, lo + rem


def exp_negative_bounds(y: F) -> tuple[F, F]:
    """P_21(y/4)^4 <= exp(-y) <= P_22(y/4)^4."""
    if y < 0:
        raise ValueError("exponential argument must be nonnegative")
    z = y / 4
    if z > F(54, 10):
        raise ValueError(f"exponential enclosure outside certified range: {z}")
    lo = sum(F((-1) ** n, factorial(n)) * z**n for n in range(22))
    hi = sum(F((-1) ** n, factorial(n)) * z**n for n in range(23))
    if not 0 < lo <= hi:
        raise ArithmeticError("invalid exponential enclosure")
    return lo**4, hi**4


def ceil_scaled(value: F, scale: int = 10**6) -> F:
    n = (value.numerator * scale + value.denominator - 1) // value.denominator
    return F(n, scale)


def fixed_R_cap(
    first_lower: F,
    second_lower: F,
    third_lower: F,
    x: F,
    nstar: int = 4,
) -> dict[str, F]:
    """Replay the two branches of Zhao (3.42)--(3.43), with A replacing 10/3.

    The kernel quotient is monotone because 2/x < A.  Zhao's stated
    monotonicity extension permits the preassigned first-two-zero lower
    positions to be used when the actual positions are larger.
    """
    assert x >= F(3, 5)
    assert x >= 4 * first_lower / 5
    assert 2 / x < A

    den_lo, den_hi = g_negative_bounds(first_lower / x)
    gu_lo, gu_hi = g_positive_bounds((U - first_lower) / x)
    xi_hi = (8 * PHI * x / 15) / den_lo
    delta_lo = gu_lo / den_hi - xi_hi
    if delta_lo <= 0 or delta_lo**2 <= EPSILON:
        raise ArithmeticError("fixed-class detector has no positive Delta margin")

    def psi_difference_lower(v: F) -> F:
        gv_lo, _ = g_positive_bounds((v - first_lower) / x)
        return (gv_lo - gu_hi) / den_hi

    d_first = (
        psi_difference_lower(first_lower)
        + psi_difference_lower(second_lower)
    )
    psi_star_difference = psi_difference_lower(third_lower)
    if psi_star_difference <= 0:
        raise ArithmeticError("nonpositive psi(lambda*) - psi(U)")

    def weight_upper(v: F) -> F:
        ev_lo, ev_hi = exp_negative_bounds(A * v)
        eu_lo, eu_hi = exp_negative_bounds(A * U)
        return ev_hi - eu_lo

    d_upper = (
        1 - (nstar + 1) * (delta_lo**2 - EPSILON)
    ) / (2 * delta_lo)
    ratio_upper = weight_upper(third_lower) / psi_star_difference
    first_two = weight_upper(first_lower) + weight_upper(second_lower)

    # N(U) <= N*: the two distinguished zeros plus N*-2 zeros at lambda*.
    small_count = first_two + (nstar - 2) * weight_upper(third_lower)

    # N(U) >= N*: subtract the known first-two detector contributions,
    # then compare all remaining weights to the lambda* kernel quotient.
    remainder_detector = d_upper - d_first
    if remainder_detector < 0:
        large_count = F(0)
    else:
        large_count = first_two + ratio_upper * remainder_detector

    raw = max(small_count, large_count)
    return {
        "delta_lower": delta_lo,
        "xi_upper": xi_hi,
        "D_first_lower": d_first,
        "D_upper": d_upper,
        "kernel_ratio_upper": ratio_upper,
        "R_small_count_upper": small_count,
        "R_large_count_upper": large_count,
        "R_raw_upper": raw,
        "R_cap": ceil_scaled(raw),
    }



def unrestricted_R_budget(a: F, x: F) -> F:
    """R budget from the unrestricted Zhao detector on a union with support >= a."""
    assert x >= F(3, 5)
    assert x >= 4 * a / 5
    assert 2 / x < A
    den_lo, den_hi = g_negative_bounds(a / x)
    gu_lo, gu_hi = g_positive_bounds((U - a) / x)
    xi_lo = (8 * PHI * x / 15) / den_hi
    xi_hi = (8 * PHI * x / 15) / den_lo
    delta_lo = gu_lo / den_hi - xi_hi
    detector_gap = delta_lo**2 - xi_hi - EPSILON
    if delta_lo <= 0 or detector_gap <= 0:
        raise ArithmeticError("unrestricted detector lacks a positive Delta margin")
    assert delta_lo > F(283, 1000)
    assert detector_gap > F(13, 100000)
    psi_diff_lo = (F(8, 9) - gu_hi) / den_hi
    ea_lo, ea_hi = exp_negative_bounds(A * a)
    eu_lo, eu_hi = exp_negative_bounds(A * U)
    weight_hi = ea_hi - eu_lo
    d_hi = (1 - xi_lo) / (2 * delta_lo)
    ratio_hi = weight_hi / psi_diff_lo
    return ratio_hi * d_hi


def B_upper(t: F, lam: F, lam0: F) -> F:
    """Outward rational upper bound for Zhao's B(t,lam,lam0)."""
    aa = lam + lam0
    bb = lam + 2 * lam0
    e_lam_lo, _ = exp_negative_bounds(lam * t)
    e_2aa_lo, e_2aa_hi = exp_negative_bounds(2 * aa * t)
    term1 = (PHI / 2) * (1 - e_2aa_lo) / aa
    term2 = (1 - e_lam_lo) / (lam * aa)
    positive_difference_lo = e_lam_lo - e_2aa_hi
    if positive_difference_lo <= 0:
        raise ArithmeticError("third B-term enclosure has wrong sign")
    term3 = -positive_difference_lo / (aa * bb)
    result = term1 + term2 + term3
    if result <= 0:
        raise ArithmeticError("B upper bound is nonpositive")
    return result


def ceil_sqrt_scaled(value: F, scale: int) -> F:
    import math
    q = value * scale * scale
    n = math.isqrt(q.numerator // q.denominator)
    while F(n * n, scale * scale) < value:
        n += 1
    return F(n, scale)


def aggregate_T_budget(a: F) -> F:
    """Unrestricted T budget for a union whose zero defects are all >= a."""
    x_t, y_t, z_t = F(891, 10000), F(2257, 10000), F(1687, 10000)
    lam_w = a
    k_u = 2 * (2 * PHI + 3 * x_t + y_t + z_t)
    if not 0 < k_u < A:
        raise ArithmeticError("aggregate T exponent is outside the admissible range")
    prefactor = (1 / (x_t * z_t)) * (F(1, 2) + (PHI + x_t) / y_t)
    c2_upper = (
        prefactor**2
        * B_upper(PHI + x_t + y_t, U, lam_w)
        * B_upper(z_t, U, lam_w)
    )
    c_upper = ceil_sqrt_scaled(c2_upper, 10**9)
    assert k_u == F(39851, 15000)
    decay_upper = exp_negative_bounds((A - k_u) * U)[1]
    raw = (1 + EPSILON) * decay_upper * c_upper
    return k_u, c_upper, ceil_scaled(raw, 10**6)


def unrestricted_count_upper(a: F, x: F, node: F) -> tuple[int, F, F, F]:
    """Exact integer N(node) bound from Zhao's unrestricted detector."""
    assert x >= F(3, 5)
    assert x >= 4 * a / 5
    den_lo, den_hi = g_negative_bounds(a / x)
    gn_lo, gn_hi = g_positive_bounds((node - a) / x)
    xi_lo = (8 * PHI * x / 15) / den_hi
    xi_hi = (8 * PHI * x / 15) / den_lo
    delta_lo = gn_lo / den_hi - xi_hi
    gap_lo = delta_lo**2 - xi_hi - EPSILON
    if delta_lo <= 0 or gap_lo <= 0:
        raise ArithmeticError("unrestricted detector condition fails")
    ratio_hi = (1 - xi_lo) / gap_lo
    cap = max(0, ratio_hi.numerator // ratio_hi.denominator)
    assert cap * gap_lo <= 1 - xi_lo
    assert (cap + 1) * gap_lo > 1 - xi_lo
    return cap, delta_lo, xi_hi, gap_lo


def detector_row(a: F, b: F | None, x: F, node: F) -> int:
    """Fixed-class count cap; b supplies one known zero <= b when available."""
    assert x >= F(3, 5)
    assert x >= 4 * a / 5
    den_lo, den_hi = g_negative_bounds(a / x)
    gn_lo, gn_hi = g_positive_bounds((node - a) / x)
    xi_upper = (8 * PHI * x / 15) / den_lo
    delta_lower = gn_lo / den_hi - xi_upper
    if delta_lower <= 0:
        raise ArithmeticError(f"nonpositive Delta at node {node}, x={x}")
    if b is not None and node >= b:
        gb_lo, _ = g_positive_bounds((b - a) / x)
        d_lower = max(F(0), (gb_lo - gn_hi) / den_hi)
    else:
        d_lower = F(0)
    coefficient = delta_lower**2 - EPSILON
    if coefficient <= 0:
        raise ArithmeticError(f"nonpositive detector coefficient at {node}")
    threshold = (1 - 2 * delta_lower * d_lower) / coefficient
    cap = max(0, threshold.numerator // threshold.denominator)
    assert (cap + 1) * coefficient + 2 * delta_lower * d_lower > 1
    return cap


def suffix_minimum(caps: tuple[int, ...]) -> tuple[int, ...]:
    result = [0] * len(caps)
    running = None
    for i in range(len(caps) - 1, -1, -1):
        running = caps[i] if running is None else min(running, caps[i])
        result[i] = running
    return tuple(result)


def tail_remainder_upper() -> F:
    return 100 * exp_negative_bounds(TAIL_END * B_A)[1]


def t_envelope(caps: tuple[int, ...]) -> F:
    bmin = suffix_minimum(caps)
    result = bmin[0] * exp_negative_bounds(A * U)[1]
    for i in range(1, len(MESH)):
        result += (
            bmin[i] - bmin[i - 1]
        ) * exp_negative_bounds(A * MESH[i - 1])[1]
    return result + tail_remainder_upper()


def main() -> None:
    assert MOMENTS[0] == F(8, 9)
    assert F(2, 1) / A == F(160, 263)

    # Allocation i0=2: each of two classes has one zero <= .92.
    two_class = fixed_R_cap(
        first_lower=F(2, 5),
        second_lower=F(23, 25),
        third_lower=F(23, 25),
        x=F(93, 100),
    )

    # Allocation i0=1: both exceptional zeros may belong to one class.
    one_class = fixed_R_cap(
        first_lower=F(2, 5),
        second_lower=F(2, 5),
        third_lower=F(23, 25),
        x=F(1229, 1000),
        nstar=3,
    )

    # Allocation i0=1 with exactly one designated low zero.
    one_low_3 = fixed_R_cap(
        first_lower=F(2, 5),
        second_lower=F(23, 25),
        third_lower=F(23, 25),
        x=F(1229, 1000),
        nstar=3,
    )
    one_low_4 = fixed_R_cap(
        first_lower=F(2, 5),
        second_lower=F(23, 25),
        third_lower=F(23, 25),
        x=F(1229, 1000),
        nstar=4,
    )
    one_low_R_cap = min(one_low_3["R_cap"], one_low_4["R_cap"])

    # Uniform tail R cap for every class with first zero >= .92.
    tail_R = fixed_R_cap(
        first_lower=F(23, 25),
        second_lower=F(23, 25),
        third_lower=F(23, 25),
        x=F(6, 5),
    )

    # Unrestricted aggregate budgets for the union of classes after i0.
    tail_R_budget = ceil_scaled(
        unrestricted_R_budget(F(23, 25), F(4, 5))
    )
    tail_k_u, tail_C_upper, tail_T_budget = aggregate_T_budget(F(23, 25))

    # T cap for each of the at-most-two prefix classes: all its zeros are
    # >= .4 and its first zero is <= .92.
    prefix_T_rows = tuple(
        detector_row(F(2, 5), F(23, 25), x, node)
        for x, node in zip(PREFIX_X, MESH)
    )
    prefix_T = t_envelope(prefix_T_rows)
    prefix_T_cap = ceil_scaled(prefix_T)

    # T cap for every remaining class: all zero defects are >= .92.
    tail_T_rows = tuple(
        detector_row(F(23, 25), None, F(2), node)
        for node in MESH
    )
    tail_T = t_envelope(tail_T_rows)
    tail_T_cap = ceil_scaled(tail_T)

    # Countable aligned-cap bound for the classes after i0, using the
    # unrestricted aggregate budgets and constant uniform class caps.
    r_budget = tail_R_budget
    t_budget = tail_T_budget
    r_cap = tail_R["R_cap"]
    t_cap = tail_T_cap
    q_r, r_remainder = divmod(r_budget, r_cap)
    q_t, t_remainder = divmod(t_budget, t_cap)
    tail_energy = (
        q_r * (r_cap + t_cap)**2
        + (r_remainder + t_cap)**2
        + (q_t - q_r - 1) * t_cap**2
        + t_remainder**2
    )
    tail_energy_cap = ceil_scaled(tail_energy)

    prefix_energy_i0_2 = 2 * (
        two_class["R_cap"] + prefix_T_cap
    )**2
    prefix_energy_i0_1 = (
        one_class["R_cap"] + prefix_T_cap
    )**2
    total_energy_i0_2 = prefix_energy_i0_2 + tail_energy
    total_energy_i0_1 = prefix_energy_i0_1 + tail_energy
    total_energy_one_low = (one_low_R_cap + prefix_T_cap)**2 + tail_energy
    assert total_energy_i0_2 > 1 and total_energy_i0_1 > 1

    print("UNRESTRICTED ACTIVE MESH PROBE at a=0.40, node=0.92")
    for x_probe in (F(4, 5), F(9, 10), F(1), F(11, 10), F(6, 5),
                    F(13, 10), F(7, 5), F(3, 2), F(8, 5), F(17, 10),
                    F(9, 5), F(19, 10), F(2), F(21, 10), F(11, 5)):
        try:
            ncap, delta_probe, xi_probe, gap_probe = unrestricted_count_upper(
                F(2, 5), x_probe, F(23, 25)
            )
            print("count probe x=", x_probe, "N <=", ncap,
                  "Delta >=", delta_probe, "xi <=", xi_probe,
                  "gap >=", gap_probe)
        except (ArithmeticError, AssertionError):
            print("count probe x=", x_probe, "inadmissible")
    print("MIDDLE CASE AT LAMBDA=733/500")
    print("allocation i0=2: raw branches =", two_class["R_small_count_upper"], two_class["R_large_count_upper"], "cap", two_class["R_cap"])
    print("allocation i0=1: raw branches =", one_class["R_small_count_upper"], one_class["R_large_count_upper"], "cap", one_class["R_cap"])
    print("allocation i0=1, one low zero: N*=3 R <=", one_low_3["R_cap"])
    print("allocation i0=1, one low zero: N*=4 R <=", one_low_4["R_cap"])
    print("allocation i0=1, one low zero: cap-only energy <=", ceil_scaled(total_energy_one_low))
    print("tail R raw branches =", tail_R["R_small_count_upper"], tail_R["R_large_count_upper"], "cap", tail_R["R_cap"])
    print("prefix T rows =", list(prefix_T_rows), "envelope", prefix_T, "cap", prefix_T_cap)
    print("tail T rows =", list(tail_T_rows), "envelope", tail_T, "cap", tail_T_cap)
    print("aggregate R budget =", tail_R_budget)
    print("aggregate T parameters and budget =", tail_k_u, tail_C_upper, tail_T_budget)
    print("tail greedy q/remainders =", q_r, r_remainder, q_t, t_remainder)
    print("tail energy exact/cap =", tail_energy, tail_energy_cap)
    print("total i0=2 exact/cap =", total_energy_i0_2, ceil_scaled(total_energy_i0_2))
    print("total i0=1 exact/cap =", total_energy_i0_1, ceil_scaled(total_energy_i0_1))
    print("allocation i0=2: N<=4 branch <=", two_class["R_small_count_upper"])
    print("allocation i0=2: N>=5 branch <=", two_class["R_large_count_upper"])
    print("allocation i0=2: fixed-class R <=", two_class["R_cap"])
    print("allocation i0=1: N<=3 branch <=", one_class["R_small_count_upper"])
    print("allocation i0=1: N>=4 branch <=", one_class["R_large_count_upper"])
    print("allocation i0=1: fixed-class R <=", one_class["R_cap"])
    print("classes after i0: fixed-class R <=", tail_R["R_cap"])
    print("classes after i0: unrestricted aggregate R <=", tail_R_budget)
    print("classes after i0: unrestricted aggregate T k_u =", tail_k_u)
    print("classes after i0: unrestricted aggregate T C <=", tail_C_upper)
    print("classes after i0: unrestricted aggregate T <=", tail_T_budget)
    print("prefix detector count rows =", list(prefix_T_rows))
    print("prefix first-zero interval [0.4,0.92]: T <=", prefix_T_cap)
    print("tail detector count rows =", list(tail_T_rows))
    print("tail first-zero lower bound 0.92: T <=", tail_T_cap)
    print("classes after i0: aligned tail pair energy <=", tail_energy_cap)
    print("cap-only total energy when i0=2 <=", ceil_scaled(total_energy_i0_2))
    print("cap-only total energy when i0=1 <=", ceil_scaled(total_energy_i0_1))
    print("PASS: exact-rational middle-case local R/T caps and cap-only diagnostic")
    print("BOUNDARY: these local caps do not by themselves prove the pair-energy inequality.")


if __name__ == "__main__":
    main()
