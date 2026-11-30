#!/usr/bin/env python3
"""Exact finite checks for the discrete tail-Sobolev identity in Note 0039.

Uses rational toy coefficients and a symmetric rational model matrix.
It verifies the finite double-difference/telescoping identity and the
tail-transform quadratic-form identity. It does not estimate the
infinite-dimensional norm or prove Goldbach.
"""

from fractions import Fraction
from math import gcd


def arithmetic_weight(n: int, m: int, modulus: int) -> int:
    if gcd(n, modulus) != 1 or gcd(m, modulus) != 1:
        return 0
    return int((n - m) % modulus == 0 and n != m) - int(
        (n + m) % modulus == 0
    )


def run_case(modulus: int, cutoff: int) -> None:
    a = {
        n: Fraction(n * n + 5 * n + 2, 3 * n + 4)
        for n in range(1, cutoff + 1)
    }
    # Symmetric rational stand-in for the continuous cell-average matrix.
    model = {
        (r, s): Fraction(
            (r + 2) * (s + 3) + (s + 2) * (r + 3) + (r - s) ** 2,
            (r + s + 1) ** 2,
        )
        for r in range(1, cutoff + 1)
        for s in range(1, cutoff + 1)
    }

    def k(r: int, s: int) -> Fraction:
        if r == 0 or s == 0:
            return Fraction(0)
        return model[r, s]

    arithmetic = {
        (n, m): a[n] * a[m] * arithmetic_weight(n, m, modulus)
        for n in range(1, cutoff + 1)
        for m in range(1, cutoff + 1)
    }
    local_defect = {
        (n, m): arithmetic[n, m]
        - (k(n, m) - k(n - 1, m) - k(n, m - 1) + k(n - 1, m - 1))
        for n in range(1, cutoff + 1)
        for m in range(1, cutoff + 1)
    }

    # Check that the local defect cumulatively reconstructs C - K.
    for r in range(1, cutoff + 1):
        for s in range(1, cutoff + 1):
            cumulative_defect = sum(
                (
                    local_defect[n, m]
                    for n in range(1, r + 1)
                    for m in range(1, s + 1)
                ),
                Fraction(0),
            )
            cumulative_arithmetic = sum(
                (
                    arithmetic[n, m]
                    for n in range(1, r + 1)
                    for m in range(1, s + 1)
                ),
                Fraction(0),
            )
            assert cumulative_defect == cumulative_arithmetic - k(r, s)

    # w_r = sqrt(I_r) z_r are arbitrary rational test coefficients.
    w = {
        r: Fraction((-1) ** r * (r + 2), r + 1)
        for r in range(1, cutoff + 1)
    }
    tails = {
        n: sum((w[r] for r in range(n, cutoff + 1)), Fraction(0))
        for n in range(1, cutoff + 2)
    }
    tails[cutoff + 1] = Fraction(0)

    lhs = sum(
        (
            (cumulative_arithmetic := sum(
                (
                    arithmetic[n, m]
                    for n in range(1, r + 1)
                    for m in range(1, s + 1)
                ),
                Fraction(0),
            ) - k(r, s))
            * w[r]
            * w[s]
            for r in range(1, cutoff + 1)
            for s in range(1, cutoff + 1)
        ),
        Fraction(0),
    )
    rhs = sum(
        (
            local_defect[n, m] * tails[n] * tails[m]
            for n in range(1, cutoff + 1)
            for m in range(1, cutoff + 1)
        ),
        Fraction(0),
    )
    assert lhs == rhs, (modulus, cutoff, lhs, rhs)


def check_discrete_energy(cutoff: int) -> None:
    # alpha=1 gives I_n = integral_n^(n+1) x^(-5) dx exactly.
    I = {
        n: Fraction(1, 4)
        * (Fraction(1, n**4) - Fraction(1, (n + 1) ** 4))
        for n in range(1, cutoff + 1)
    }
    w = {
        n: Fraction((-1) ** n * (n + 1), n + 2)
        for n in range(1, cutoff + 1)
    }
    tails = {
        n: sum((w[r] for r in range(n, cutoff + 1)), Fraction(0))
        for n in range(1, cutoff + 2)
    }
    tails[cutoff + 1] = Fraction(0)
    energy_from_tails = sum(
        (
            (tails[n] - tails[n + 1]) ** 2 / I[n]
            for n in range(1, cutoff + 1)
        ),
        Fraction(0),
    )
    energy_from_coefficients = sum(
        (w[n] ** 2 / I[n] for n in range(1, cutoff + 1)),
        Fraction(0),
    )
    assert energy_from_tails == energy_from_coefficients


def main() -> None:
    for modulus in (4, 6, 8, 10, 12, 14):
        run_case(modulus, cutoff=20)
    check_discrete_energy(cutoff=15)
    print("PASS: exact local-defect telescoping (6 even moduli, cutoff 20)")
    print("PASS: exact tail-Sobolev quadratic-form identity")
    print("PASS: exact discrete energy identity (alpha=1, 15 cells)")


if ( __name__ == "__main__" ):
    main()
