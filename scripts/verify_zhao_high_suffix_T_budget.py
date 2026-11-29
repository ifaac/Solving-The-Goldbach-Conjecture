#!/usr/bin/env python3
"""Exact-rational high-suffix T budget at A=263/80 and Lambda=733/500.

The input union consists only of ordered classes i>=5, whose zero defects
are all >= 857/1000 by Zhao's imported zero-location bound. Zhao's unrestricted
weighted-density estimate is therefore applied with lambda_0=857/1000.
All exponential and square-root enclosures are rational and outward.
"""
from fractions import Fraction as F
from math import factorial, isqrt

A = F(263, 80)
PHI = F(1, 3)
X = F(891, 10_000)
Y = F(2257, 10_000)
Z = F(1687, 10_000)
LAMBDA = F(733, 500)
LAMBDA_0 = F(857, 1000)
EPSILON = F(1, 1000)
SCALE_C = 10**9
SCALE_UT = 10**6


def exp_poly(z: F, degree: int) -> F:
    return sum(F((-1) ** n, factorial(n)) * z**n for n in range(degree + 1))


def exp_bounds(y: F) -> tuple[F, F]:
    """P_21(y/4)^4 <= exp(-y) <= P_22(y/4)^4 for 0<=y/4<=1."""
    if y < 0:
        raise ValueError("expected y >= 0")
    z = y / 4
    if z > 1:
        raise ValueError(f"Taylor argument exceeds certified interval [0,1]: {z}")
    lower = exp_poly(z, 21)
    upper = exp_poly(z, 22)
    assert 0 < lower <= upper
    return lower**4, upper**4


def B_upper(t: F) -> F:
    """Outward rational upper bound for Zhao's B(t,Lambda,Lambda_0)."""
    a = LAMBDA + LAMBDA_0
    b = LAMBDA + 2 * LAMBDA_0
    e_lam_lower, _ = exp_bounds(LAMBDA * t)
    e_2a_lower, e_2a_upper = exp_bounds(2 * a * t)

    term1_upper = (PHI / 2) * (1 - e_2a_lower) / a
    term2_upper = (1 - e_lam_lower) / (LAMBDA * a)
    positive_difference_lower = e_lam_lower - e_2a_upper
    assert positive_difference_lower > 0
    term3_upper = -positive_difference_lower / (a * b)
    result = term1_upper + term2_upper + term3_upper
    assert result > 0
    return result


def ceil_sqrt_scaled(value: F, scale: int) -> int:
    q = value * scale * scale
    n = isqrt(q.numerator // q.denominator)
    while F(n * n, scale * scale) < value:
        n += 1
    return n


def ceil_scaled(value: F, scale: int) -> int:
    q = value * scale
    return (q.numerator + q.denominator - 1) // q.denominator


def main() -> None:
    k_u = 2 * (2 * PHI + 3 * X + Y + Z)
    assert k_u == F(39851, 15000)
    assert 0 < k_u < A
    assert X > 0 and Y > 0 and Z > 0 and LAMBDA_0 > 0

    prefactor = (1 / (X * Z)) * (F(1, 2) + (PHI + X) / Y)
    c2_upper = prefactor**2 * B_upper(PHI + X + Y) * B_upper(Z)
    c_upper = F(ceil_sqrt_scaled(c2_upper, SCALE_C), SCALE_C)
    assert c2_upper <= c_upper**2
    assert c_upper == F(270541887, 15625000)

    decay_upper = exp_bounds((A - k_u) * LAMBDA)[1]
    decay_decimal_cap = F(396648836192, 10**12)
    assert decay_upper <= decay_decimal_cap
    ut_unrounded_upper = (1 + EPSILON) * decay_upper * c_upper
    ut_integer = ceil_scaled(ut_unrounded_upper, SCALE_UT)
    ut_upper = F(ut_integer, SCALE_UT)
    assert ut_unrounded_upper <= ut_upper
    assert ut_upper == F(1718679, 250000)  # 6.874716

    # In the branch lambda_{1,1} >= 0.702, the first four ordered classes
    # have certified T caps 0.089412; classes i>=5 have cap 0.085626.
    prefix_cap = F(89412, 10**6)
    tail_cap = F(85626, 10**6)
    q, remainder = divmod(ut_upper, tail_cap)
    assert q == 80
    assert remainder == F(6159, 250000)
    energy = 4 * prefix_cap**2 + q * tail_cap**2 + remainder**2
    assert energy == F(38695619097, 62500000000)
    assert energy < 1

    print("x,y,z,lambda_0 =", X, Y, Z, LAMBDA_0)
    print("k_u =", k_u, "< A =", A)
    print("C upper <=", c_upper)
    print("exp(-(A-k_u)Lambda) upper <=", decay_decimal_cap)
    print("high-suffix U_T upper <=", ut_upper, "=", float(ut_upper))
    print("tail cap fill: q =", q, "; remainder =", remainder)
    print("branch T-square cap majorant =", energy, "=", float(energy))
    print("PASS: exact-rational high-suffix T budget and cap fill")


if __name__ == "__main__":
    main()
