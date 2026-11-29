#!/usr/bin/env python3
"""Exact rational certificate for Zhao's fixed-class weighted tail cap.

The alternating Taylor polynomial through odd degree 13 is a lower
bound for exp(-x) on [0, 1].  Writing exp(-t) = exp(-t/16)**16
therefore gives a rational lower bound for each exponential used in
B_0(u, 5.2).  This yields a rational upper bound for C^2.
"""

from fractions import Fraction
from math import factorial


PHI = Fraction(1, 3)
X = Fraction(29, 1000)
Y = Fraction(83, 1000)
Z = Fraction(52, 1000)
LAMBDA = Fraction(26, 5)  # 5.2 exactly
SCALE = 16
DEGREE = 13  # odd: the alternating partial sum is a lower bound


def exp_neg_lower(t: Fraction) -> Fraction:
    """Return a rigorous rational lower bound for exp(-t), t >= 0."""
    if t < 0:
        raise ValueError("t must be nonnegative")
    x = t / SCALE
    if x > 1:
        raise ValueError("the alternating-series argument requires t/16 <= 1")

    # For 0 <= x <= 1, the terms x^n/n! decrease.  The odd
    # alternating partial sum is below exp(-x); raising to 16
    # preserves the lower bound and gives a bound for exp(-t).
    partial = sum(
        ((-x) ** n) / factorial(n)
        for n in range(DEGREE + 1)
    )
    if partial <= 0:
        raise ArithmeticError("Taylor lower bound unexpectedly nonpositive")
    return partial**SCALE


def b0_upper(u: Fraction) -> Fraction:
    """Rational upper bound for B_0(u, 5.2)."""
    e1_lower = exp_neg_lower(u * LAMBDA)
    e2_lower = exp_neg_lower(2 * u * LAMBDA)
    return (
        (1 - e2_lower) / (6 * LAMBDA)
        + (1 - e1_lower) ** 2 / LAMBDA**2
    )


def main() -> None:
    u1 = PHI + X + Y
    prefactor = (
        Fraction(1, 1) / (X * Z)
        * (Fraction(1, 2) + (PHI + X) / Y)
    )

    b1_upper = b0_upper(u1)
    b2_upper = b0_upper(Z)
    c_squared_upper = prefactor**2 * b1_upper * b2_upper

    assert u1 * LAMBDA * 2 <= 16
    assert Z * LAMBDA * 2 <= 16
    assert c_squared_upper < 9946
    # The source inequalities carry a (1 + epsilon) factor.  The
    # project fixes epsilon <= 1/1000, and this still leaves C < 100.
    assert Fraction(1001, 1000) ** 2 * c_squared_upper < 10000
    assert Fraction(263, 80) - Fraction(833, 750) > Fraction(2609, 1200)

    print("u1 =", u1)
    print("B0(u1, 5.2) <=", b1_upper)
    print("B0(z, 5.2) <=", b2_upper)
    print("C_0(x_T,y_T,z_T,5.2)^2 <=", c_squared_upper)
    print("C_0(x_T,y_T,z_T,5.2)^2 < 9946")
    print("(1 + 1/1000)^2 * C^2 < 10000")
    print("(1 + epsilon) * C < 100 for 0 < epsilon <= 1/1000")
    print("b_A = 2609/1200 < A-k_f = 13061/6000")


if __name__ == "__main__":
    main()
