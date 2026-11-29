#!/usr/bin/env python3
"""Exact-rational R+T energy certificate for the high-class suffix.

For every class nu>=5, Zhao's zero-location lemma gives lambda_{nu,1}>=857/1000.
We apply Zhao's unrestricted Lemma 3.3 to finite unions of these classes at
u=36/25, with detector scale x=2097/2500, and let the number of classes tend
to infinity. This bounds the aggregate R mass. The previously certified
T budget and classwise R/T caps are transferred from cutoff 733/500 to
36/25 by the exact monotonicity inequalities stated in note 0026.

All numerical enclosures and final arithmetic use fractions only.
"""
from fractions import Fraction as F
from math import factorial

A = F(263, 80)
LAMBDA_OLD = F(733, 500)
LAMBDA_NEW = F(36, 25)
LAMBDA_0 = F(857, 1000)
X = F(2097, 2500)
EPSILON = F(1, 10**8)
PHI = F(1, 3)

MOMENTS = tuple(
    F(1, 30) * (
        F(32 * 2 ** (n + 1), n + 1)
        - F(40 * 2 ** (n + 3), n + 3)
        + F(20 * 2 ** (n + 4), n + 4)
        - F(2 ** (n + 6), n + 6)
    )
    for n in range(24)
)


def exp_poly(z: F, degree: int) -> F:
    return sum(F((-1) ** n, factorial(n)) * z**n for n in range(degree + 1))


def exp_negative_bounds(y: F) -> tuple[F, F]:
    """P_21(y/4)^4 <= exp(-y) <= P_22(y/4)^4."""
    if y < 0:
        raise ValueError("expected y >= 0")
    z = y / 4
    if z > F(54, 10):
        raise ValueError(f"Taylor argument outside [0,5.4]: {z}")
    lower = exp_poly(z, 21)
    upper = exp_poly(z, 22)
    if not 0 < lower <= upper:
        raise ArithmeticError("invalid exponential enclosure")
    return lower**4, upper**4


def g_positive_bounds(s: F) -> tuple[F, F]:
    """Taylor lower/upper enclosures for G(s), for s>=0 and 2s<=5.4."""
    if s < 0 or 2 * s > F(54, 10):
        raise ValueError("G(s) argument outside certified interval")
    lower = sum(((-s) ** n) * MOMENTS[n] / factorial(n) for n in range(22))
    upper = sum(((-s) ** n) * MOMENTS[n] / factorial(n) for n in range(23))
    if not 0 < lower <= upper:
        raise ArithmeticError("invalid positive-transform enclosure")
    return lower, upper


def g_negative_bounds(v: F) -> tuple[F, F]:
    """Positive Taylor series with a geometric remainder for G(-v)."""
    if v < 0:
        raise ValueError("expected v >= 0")
    degree = 20
    lower = sum(v**n * MOMENTS[n] / factorial(n) for n in range(degree + 1))
    ratio = 2 * v / (degree + 2)
    if ratio >= 1:
        raise ValueError("geometric remainder ratio is not below one")
    remainder = (
        v ** (degree + 1)
        * MOMENTS[degree + 1]
        / factorial(degree + 1)
        / (1 - ratio)
    )
    return lower, lower + remainder


def ceil_scaled(value: F, scale: int) -> F:
    product = value * scale
    integer = (product.numerator + product.denominator - 1) // product.denominator
    return F(integer, scale)


def main() -> None:
    assert MOMENTS[0] == F(8, 9)
    assert X >= F(3, 5)
    assert X >= 4 * LAMBDA_0 / 5
    assert 2 / X < A

    # Lower/upper enclosures for xi and Delta at u=LAMBDA_NEW.
    denominator_lower, denominator_upper = g_negative_bounds(LAMBDA_0 / X)
    g_argument = (LAMBDA_NEW - LAMBDA_0) / X
    g_lower, g_upper = g_positive_bounds(g_argument)

    xi_constant = 8 * PHI * X / 15
    xi_lower = xi_constant / denominator_upper
    xi_upper = xi_constant / denominator_lower
    delta_lower = g_lower / denominator_upper - xi_upper
    detector_gap_lower = delta_lower**2 - xi_upper - EPSILON
    assert delta_lower > 0
    assert detector_gap_lower > 0  # Zhao Lemma 3.3: Delta >= sqrt(xi+epsilon)

    # Lower bound for psi(LAMBDA_0)-psi(LAMBDA_NEW).
    psi_difference_lower = (F(8, 9) - g_upper) / denominator_upper
    assert psi_difference_lower > 0

    # Upper bound for exp(-A LAMBDA_0)-exp(-A LAMBDA_NEW).
    weight_upper = (
        exp_negative_bounds(A * LAMBDA_0)[1]
        - exp_negative_bounds(A * LAMBDA_NEW)[0]
    )
    assert weight_upper > 0

    # Zhao Lemma 3.3 gives D <= (1-xi)/(2 Delta), since its N coefficient
    # is positive. Monotonicity of the weight/detector ratio gives
    # R_suffix <= weight_ratio(LAMBDA_0) * D.
    D_upper = (1 - xi_lower) / (2 * delta_lower)
    weight_ratio_upper = weight_upper / psi_difference_lower
    R_raw_upper = weight_ratio_upper * D_upper
    R_suffix_upper = ceil_scaled(R_raw_upper, 10**6)
    assert R_raw_upper <= R_suffix_upper
    assert R_suffix_upper == F(500363, 10**6)  # 0.500363

    # Move the old certified T values from 1.466 down to 1.44:
    # T(1.44) <= exp(A*(1.466-1.44)) T(1.466).
    cutoff_gap = LAMBDA_OLD - LAMBDA_NEW
    assert cutoff_gap == F(13, 500)
    exp_inverse_lower = exp_negative_bounds(A * cutoff_gap)[0]
    scale_factor_upper = ceil_scaled(1 / exp_inverse_lower, 10**6)
    assert scale_factor_upper == F(217847, 200000)  # 1.089235

    old_T_max = F(85626, 10**6)
    old_T_sum = F(1718679, 250000)
    T_max_upper = ceil_scaled(old_T_max * scale_factor_upper, 10**6)
    T_sum_upper = ceil_scaled(old_T_sum * scale_factor_upper, 10**6)
    assert T_max_upper == F(93267, 10**6)  # 0.093267
    assert T_sum_upper == F(3744091, 500000)  # 7.488182

    # Uniform fixed-class R cap from Zhao Lemma 3.3.
    # Every class nu>=5 has all zero defects >= LAMBDA_0=0.857.
    # With detector scale x=2, split into N(u)<=2 and N(u)>=3.
    FIXED_X = F(27, 20)
    assert FIXED_X >= F(3, 5)
    assert FIXED_X >= 4 * LAMBDA_0 / 5
    assert 2 / FIXED_X < A

    fixed_den_lower, fixed_den_upper = g_negative_bounds(LAMBDA_0 / FIXED_X)
    fixed_g_lower, fixed_g_upper = g_positive_bounds(
        (LAMBDA_NEW - LAMBDA_0) / FIXED_X
    )
    fixed_xi_upper = (8 * PHI * FIXED_X / 15) / fixed_den_lower
    fixed_delta_lower = (
        fixed_g_lower / fixed_den_upper - fixed_xi_upper
    )
    assert fixed_delta_lower > 0
    assert fixed_delta_lower**2 > EPSILON

    # If N(u)<=2, each summand in R is at most w_A(LAMBDA_0).
    fixed_weight_upper = (
        exp_negative_bounds(A * LAMBDA_0)[1]
        - exp_negative_bounds(A * LAMBDA_NEW)[0]
    )
    R_small_upper = 2 * fixed_weight_upper

    # If N(u)>=3, the fixed-class detector gives
    # D <= [1-3(Delta^2-epsilon)]/(2 Delta).
    # Also 1-psi(u) >= (G(-a/x)_lower-G((u-a)/x)_upper)/
    #                       G(-a/x)_upper.
    fixed_D_upper = (
        1 - 3 * (fixed_delta_lower**2 - EPSILON)
    ) / (2 * fixed_delta_lower)
    fixed_psi_difference_lower = (
        F(8, 9) - fixed_g_upper
    ) / fixed_den_upper
    assert fixed_D_upper > 0
    assert fixed_psi_difference_lower > 0

    # Since 2/x < A, the ratio
    # (exp(-A*v)-exp(-A*u))/(psi(v)-psi(u))
    # is nonincreasing for v in [a,u], hence is at most its value at a.
    fixed_weight_ratio_upper = (
        fixed_weight_upper / fixed_psi_difference_lower
    )
    R_large_upper = fixed_weight_ratio_upper * fixed_D_upper
    R_raw_upper = max(R_small_upper, R_large_upper)
    R_max_upper = ceil_scaled(R_raw_upper, 10**6)
    assert R_raw_upper <= R_max_upper
    assert R_max_upper == F(57667, 200000)  # 0.288335

    # sum (R_i+T_i)^2 <= Rmax*sumR + Tmax*(2*sumR+sumT).
    energy_raw_upper = (
        R_max_upper * R_suffix_upper
        + T_max_upper * (2 * R_suffix_upper + T_sum_upper)
    )
    energy_upper = ceil_scaled(energy_raw_upper, 10**6)
    assert energy_raw_upper <= energy_upper
    assert energy_upper == F(117001, 125000)  # 0.936008
    assert energy_upper < 1

    # Countable aligned-cap improvement.  Both R and T now have valid
    # uniform per-class caps for every class in the suffix.  Note 0023
    # permits the two greedy fills to be aligned in the same class order.
    R_BUDGET = R_suffix_upper
    T_BUDGET = T_sum_upper
    R_CAP = R_max_upper
    T_CAP = T_max_upper

    q_r, r_remainder = divmod(R_BUDGET, R_CAP)
    q_t, t_remainder = divmod(T_BUDGET, T_CAP)
    assert q_r == 1
    assert q_t == 80
    assert F(0) <= r_remainder < R_CAP
    assert F(0) <= t_remainder < T_CAP

    aligned_energy = (
        q_r * (R_CAP + T_CAP) ** 2
        + (r_remainder + T_CAP) ** 2
        + (q_t - q_r - 1) * T_CAP**2
        + t_remainder**2
    )
    assert aligned_energy == F(183609147931, 200000000000)
    aligned_energy_upper = ceil_scaled(aligned_energy, 10**6)
    assert aligned_energy_upper == F(459023, 500000)  # 0.918046
    assert aligned_energy < aligned_energy_upper < 1

    print("fixed-class uniform R cap: small branch <=", R_small_upper)
    print("fixed-class uniform R cap: large branch <=", R_large_upper)
    print("fixed-class uniform R cap <=", R_CAP)
    print("uniform-cap aligned greedy R fill: full caps =", q_r, "; remainder =", r_remainder)
    print("uniform-cap aligned greedy T fill: full caps =", q_t, "; remainder =", t_remainder)
    print("aligned suffix energy <=", aligned_energy, "=", float(aligned_energy))
    print("outward aligned suffix energy <=", aligned_energy_upper, "=", float(aligned_energy_upper))
    print("aligned suffix energy <=", aligned_energy, "=", float(aligned_energy))
    print("outward aligned suffix energy <=", aligned_energy_upper, "=", float(aligned_energy_upper))

    print("detector parameters: lambda_0 =", LAMBDA_0, "; u =", LAMBDA_NEW, "; x =", X)
    print("xi lower/upper =", xi_lower, xi_upper)
    print("Delta lower =", delta_lower)
    print("Delta^2 - xi - epsilon lower =", detector_gap_lower)
    print("psi(a)-psi(u) lower =", psi_difference_lower)
    print("R suffix <= ", R_suffix_upper, "=", float(R_suffix_upper))
    print("cutoff scale factor <=", scale_factor_upper, "=", float(scale_factor_upper))
    print("T max <=", T_max_upper, "; T sum <=", T_sum_upper)
    print("R max <=", R_max_upper)
    print("sum_{nu>=5} (R_nu+T_nu)^2 <=", energy_upper, "=", float(energy_upper))
    print("PASS: exact-rational high-suffix R+T energy certificate")


if __name__ == "__main__":
    main()
