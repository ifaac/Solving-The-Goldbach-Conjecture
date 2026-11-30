#!/usr/bin/env python3
"""Exact finite arithmetic checks for Note 0051.

This verifies:
  * the dyadic conductor weights sum to one;
  * their weighted conductor-drop mean is 1 - 2**(-m);
  * the finite geometric identity (2-v) W_m(v)
    = 1 + (1-v)(v/2)**m for rational v;
  * the omitted geometric tail from r >= R, with the endpoint
    mass at r=m included, is exactly 2**(-R).

It does not verify the CFZ ratios recipe or any L-function moment.
"""

from fractions import Fraction


def check_m(m: int) -> None:
    assert m >= 1

    weights = [Fraction(1, 2 ** (r + 1)) for r in range(m)]
    weights.append(Fraction(1, 2**m))
    assert sum(weights, Fraction(0)) == 1

    mean_drop = sum(
        (r * weights[r] for r in range(m)),
        Fraction(0),
    ) + m * weights[m]
    assert mean_drop == 1 - Fraction(1, 2**m)

    for v in (
        Fraction(1, 1),
        Fraction(3, 2),
        Fraction(7, 4),
        Fraction(2, 1),
        Fraction(5, 3),
    ):
        x = v / 2
        W = sum((x**r / 2 for r in range(m)), Fraction(0)) + x**m
        lhs = (2 - v) * W
        rhs = 1 + (1 - v) * x**m
        assert lhs == rhs

    for R in range(m + 1):
        tail = sum(weights[R:], Fraction(0))
        assert tail == Fraction(1, 2**R)


def main() -> None:
    for m in range(1, 257):
        check_m(m)
    print("PASS: dyadic conductor weights sum to one (m=1..256)")
    print("PASS: exact weighted conductor-drop mean is 1 - 2^(-m)")
    print("PASS: finite geometric identity for five rational v values")
    print("PASS: omitted tail, including conductor-4 endpoint, is 2^(-R)")


if __name__ == "__main__":
    main()
