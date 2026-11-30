#!/usr/bin/env python3
"""Exact rational replay of the three-point unit-tent stencil in Note 0041.

This checks the elementary correlation integrals c_0=2/3 and
c_{+/-1}=1/6, vanishing for |q|>=2, and total mass 1. It does
not verify the asymptotic cell-profile estimates or Goldbach.
"""

from fractions import Fraction


def integrate_linear_product(q: int) -> Fraction:
    # On each interval cut out by {-1, 0, 1, q-1, q, q+1},
    # both tents are affine.  For q in the only relevant range
    # {-2,-1,0,1,2}, evaluate the exact integral by midpoint choice.
    cuts = sorted({Fraction(-1), Fraction(0), Fraction(1),
                   Fraction(q - 1), Fraction(q), Fraction(q + 1)})
    total = Fraction(0)
    for left, right in zip(cuts, cuts[1:]):
        if right <= left:
            continue
        mid = (left + right) / 2

        def tau_affine(t: Fraction, x: Fraction) -> Fraction:
            if abs(x) >= 1:
                return Fraction(0)
            return 1 - abs(x)

        # The product is quadratic on this interval.  Recover its
        # exact quadratic polynomial from its values at 0, 1/2, 1
        # after affine rescaling t=left+(right-left)s.
        width = right - left
        vals = [
            tau_affine(mid, left + width * s)
            * tau_affine(mid, left + width * s - q)
            for s in (Fraction(0), Fraction(1, 2), Fraction(1))
        ]
        # For p(s)=A s^2+B s+C:
        c = vals[0]
        a = 2 * (vals[2] + vals[0] - 2 * vals[1])
        b = vals[2] - vals[0] - a
        integral_unit = a / 3 + b / 2 + c
        total += width * integral_unit
    return total


def main() -> None:
    expected = {
        -3: Fraction(0),
        -2: Fraction(0),
        -1: Fraction(1, 6),
        0: Fraction(2, 3),
        1: Fraction(1, 6),
        2: Fraction(0),
        3: Fraction(0),
    }
    for q, target in expected.items():
        actual = integrate_linear_product(q)
        if actual != target:
            raise AssertionError(f"c_{q}={actual}, expected {target}")
    if sum(expected[q] for q in (-1, 0, 1)) != 1:
        raise AssertionError("tent stencil does not have unit total mass")
    print("PASS: exact rational tent correlations for offsets -3,...,3")
    print("PASS: exact three-point stencil has total mass 1")


if __name__ == "__main__":
    main()
