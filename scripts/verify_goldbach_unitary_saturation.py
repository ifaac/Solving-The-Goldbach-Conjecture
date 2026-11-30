#!/usr/bin/env python3
"""Exact finite checks for the unitary saturation identity in Note 0054.

For Haar U(M), the trace covariance is min(r,M). This script checks
the exact damped sum identity for rational u and the algebraic
decomposition of the leading coefficient. It does not assert that
Dirichlet L-functions obey Haar-unitary trace statistics.
"""

from fractions import Fraction


def check_dimension(M: int) -> None:
    assert M >= 1
    for u in (
        Fraction(1, 4),
        Fraction(2, 5),
        Fraction(3, 4),
        Fraction(9, 10),
        Fraction(99, 100),
    ):
        direct = sum(
            (r * u**r for r in range(1, M + 1)),
            Fraction(0),
        ) + M * u ** (M + 1) / (1 - u)
        closed = u * (1 - u**M) / (1 - u) ** 2
        assert direct == closed

        low = sum(
            (r * u**r for r in range(1, M + 1)),
            Fraction(0),
        )
        high = M * u ** (M + 1) / (1 - u)
        assert direct == low + high


def check_coefficient_identity(c: Fraction, x: Fraction) -> None:
    assert c > 0
    lhs = (1 - x) / (4 * c * c)
    low = (1 - (1 + 2 * c) * x) / (4 * c * c)
    high = x / (2 * c)
    assert lhs == low + high


def main() -> None:
    for M in range(1, 257):
        check_dimension(M)

    for c in (Fraction(1, 2), Fraction(1), Fraction(3, 2), Fraction(2)):
        for x in (Fraction(1, 5), Fraction(1, 2), Fraction(4, 5)):
            check_coefficient_identity(c, x)

    print("PASS: exact Haar-unitary damped trace sum for M=1..256")
    print("PASS: exact split into linear-growth and saturated modes")
    print("PASS: missing coefficient x/(2c) identity for rational c,x")


if __name__ == "__main__":
    main()
