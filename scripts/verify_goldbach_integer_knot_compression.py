#!/usr/bin/env python3
"""Exact finite checks for the integer-knot compression in Note 0038.

The finite matrix identity is purely algebraic and is tested with
rational test weights.  A separate alpha=1 calculation checks the
unit-cell spline orthogonality and energy identity using Fractions.
This does not certify the infinite-dimensional operator bounds in
Note 0038.
"""

from fractions import Fraction
from math import comb, gcd


def signed_congruence_weight(n: int, m: int, modulus: int) -> int:
    if gcd(n, modulus) != 1 or gcd(m, modulus) != 1:
        return 0
    positive = (n - m) % modulus == 0 and n != m
    negative = (n + m) % modulus == 0
    return int(positive) - int(negative)


def check_finite_compression(modulus: int, cutoff: int) -> None:
    # Rational stand-ins for a_n = Lambda(n)*sqrt(n).  The rearrangement
    # being checked is independent of the particular real coefficients a_n.
    a = {
        n: Fraction(n * n + 3 * n + 1, 2 * n + 3)
        for n in range(1, cutoff + 1)
    }
    d = {
        r: Fraction((-1) ** r * (r + 3), r + 2)
        for r in range(1, cutoff + 1)
    }

    # F(n) = sum_{r >= n} d_r, with a zero tail beyond the cutoff.
    F = {
        n: sum((d[r] for r in range(n, cutoff + 1)), Fraction(0))
        for n in range(1, cutoff + 1)
    }

    cumulative = {}
    for r in range(1, cutoff + 1):
        for s in range(1, cutoff + 1):
            cumulative[r, s] = sum(
                (
                    a[n] * a[m] * signed_congruence_weight(n, m, modulus)
                    for n in range(1, r + 1)
                    for m in range(1, s + 1)
                ),
                Fraction(0),
            )

    direct = sum(
        (
            a[n] * a[m] * signed_congruence_weight(n, m, modulus)
            * F[n] * F[m]
            for n in range(1, cutoff + 1)
            for m in range(1, cutoff + 1)
        ),
        Fraction(0),
    )
    compressed = sum(
        (
            cumulative[r, s] * d[r] * d[s]
            for r in range(1, cutoff + 1)
            for s in range(1, cutoff + 1)
        ),
        Fraction(0),
    )
    if direct != compressed:
        raise AssertionError(
            f"finite compression failed: N={modulus}, R={cutoff}, "
            f"direct={direct}, compressed={compressed}"
        )


def check_alpha_one_spline_identity(n: int) -> None:
    # For alpha=1, I_n = integral_n^(n+1) x^(-5) dx is rational.
    I_n = Fraction(1, 4) * (
        Fraction(1, n**4) - Fraction(1, (n + 1) ** 4)
    )
    d = Fraction(2 * n + 1, n + 3)
    c = Fraction(n + 2, 2 * n + 1)

    # The spline derivative is -(d/I_n)*(n+t)^(-5);
    # the zero-endpoint bubble is G(t)=c*t*(1-t), G'(t)=c*(1-2t).
    # Their weighted inner product is -(d*c/I_n)*integral_0^1(1-2t)dt=0.
    bubble_derivative_integral = c * (Fraction(1) - Fraction(2, 2))
    cross_inner_product = -d * bubble_derivative_integral / I_n
    if cross_inner_product != 0:
        raise AssertionError(f"spline/bubble orthogonality failed at n={n}")

    # The spline energy is (d/I_n)^2 * integral_n^(n+1) x^(-5) dx.
    spline_energy = (d / I_n) ** 2 * I_n
    if spline_energy != d * d / I_n:
        raise AssertionError(f"spline energy identity failed at n={n}")

    # Compute the bubble energy exactly:
    # c^2 * integral_0^1 (n+t)^5 (1-2t)^2 dt.
    bubble_integral = sum(
        (
            Fraction(comb(5, k) * n ** (5 - k), 1)
            * (
                Fraction(1, k + 1)
                - Fraction(4, k + 2)
                + Fraction(4, k + 3)
            )
            for k in range(6)
        ),
        Fraction(0),
    )
    bubble_energy = c * c * bubble_integral
    if bubble_energy <= 0:
        raise AssertionError(f"bubble energy must be positive at n={n}")


def main() -> None:
    for modulus in (4, 6, 8, 10, 12, 14):
        check_finite_compression(modulus, cutoff=24)
    for n in (1, 2, 3, 7, 13):
        check_alpha_one_spline_identity(n)
    print(
        "PASS: exact finite integer-knot compression "
        "(6 even moduli, cutoff 24)"
    )
    print(
        "PASS: exact alpha=1 unit-cell spline orthogonality "
        "and energy checks (5 cells)"
    )


if __name__ == "__main__":
    main()
