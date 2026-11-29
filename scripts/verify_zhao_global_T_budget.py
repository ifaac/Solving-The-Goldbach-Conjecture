#!/usr/bin/env python3
"""Exact-rational verifier for the unrestricted aggregate T budget U_T.

Uses Zhao Lemma 3.1 with the unrestricted exponent k_u and lambda_0=0,
at Lambda=733/500.  Exponential terms are enclosed with alternating
Taylor polynomials after splitting the exponent into four equal pieces.
"""

from fractions import Fraction
from math import factorial, isqrt

F = Fraction
A = F(263, 80)
PHI = F(1, 3)
X = F(29, 1000)
Y = F(83, 1000)
Z = F(52, 1000)
LAMBDA = F(733, 500)
EPSILON = F(1, 1000)

K_U = 2 * (2 * PHI + 3 * X + Y + Z)
PREF = (1 / (X * Z)) * (F(1, 2) + (PHI + X) / Y)


def exp_poly(z: Fraction, degree: int) -> Fraction:
    return sum(F((-1) ** n, factorial(n)) * z**n for n in range(degree + 1))


def exp_bounds(y: Fraction) -> tuple[Fraction, Fraction]:
    z = y / 4
    lower = exp_poly(z, 21) ** 4
    upper = exp_poly(z, 22) ** 4
    assert 0 < lower <= upper
    return lower, upper


def b0_upper(u: Fraction) -> Fraction:
    e1_lower = exp_bounds(u * LAMBDA)[0]
    e2_lower = exp_bounds(2 * u * LAMBDA)[0]
    return (
        (1 - e2_lower) / (6 * LAMBDA)
        + (1 - e1_lower) ** 2 / LAMBDA**2
    )


def ceil_sqrt_scaled(value: Fraction, scale: int) -> int:
    q = value * scale * scale
    candidate = isqrt(q.numerator // q.denominator)
    while F(candidate * candidate, scale * scale) < value:
        candidate += 1
    return candidate


def ceil_scaled(value: Fraction, scale: int) -> int:
    v = value * scale
    return (v.numerator + v.denominator - 1) // v.denominator


def main() -> None:
    assert K_U == F(1333, 750)
    assert A - K_U == F(9061, 6000)

    b1 = b0_upper(PHI + X + Y)
    b2 = b0_upper(Z)
    c_squared_upper = PREF**2 * b1 * b2
    c_scaled = ceil_sqrt_scaled(c_squared_upper, 10**6)
    c_upper = F(c_scaled, 10**6)

    decay_upper = exp_bounds((A - K_U) * LAMBDA)[1]
    u_t_upper = (1 + EPSILON) * decay_upper * c_upper
    rounded = ceil_scaled(u_t_upper, 10**6)

    assert c_squared_upper < F(36725, 1)
    assert c_upper == F(c_scaled, 10**6)
    assert rounded == 20961597

    print("k_u =", K_U)
    print("A - k_u =", A - K_U)
    print("C_0(Lambda)^2 <=", c_squared_upper)
    print("C_0(Lambda) <=", c_upper)
    print("exp(-(A-k_u)Lambda) <=", decay_upper)
    print("U_T <=", F(rounded, 10**6))
    print("PASS: unrestricted aggregate T budget replayed exactly")


if __name__ == "__main__":
    main()
