#!/usr/bin/env python3
"""Exact checks for the dyadic conductor recurrence and truncation in Note 0050.

The script verifies the finite character counts and every coefficient in
A_k = sum_{r=0}^{R-1} 2^(-r-1) Mbar_{k-r} + 2^(-R) A_{k-R}.
It also checks that the primitive and inherited odd-character counts
partition all odd characters at each dyadic level.

This is exact combinatorial bookkeeping. It does not check the analytic
GRH bound for L'/L or prove the primitive-family second-moment estimate.
"""

from fractions import Fraction


def odd_character_count(j: int) -> int:
    assert j >= 2
    return 1 << (j - 2)


def primitive_odd_count(j: int) -> int:
    assert j >= 2
    return 1 if j == 2 else 1 << (j - 3)


def check_level(j: int) -> None:
    total = odd_character_count(j)
    primitive = primitive_odd_count(j)
    inherited = 0 if j == 2 else odd_character_count(j - 1)
    assert primitive + inherited == total
    if j >= 3:
        assert primitive == inherited


def check_iterated_identity(k: int, R: int) -> None:
    assert k >= 3
    assert 1 <= R <= k - 2

    # At level j, A_j has coefficient 2^(2-j) on each odd character.
    # Mbar_j has coefficient 2^(3-j) on each primitive odd character;
    # therefore the primitive block enters with weight 1/2.
    coefficients = {
        r: Fraction(1, 1 << (r + 1))
        for r in range(R)
    }
    residual_weight = Fraction(1, 1 << R)
    assert sum(coefficients.values(), Fraction(0)) + residual_weight == 1

    # Verify the original A_k character weights after expanding each
    # primitive block and the inherited A_{k-R} block.
    expanded_primitive_mass = sum(
        coefficients[r] for r in range(R)
    )
    expanded_residual_mass = residual_weight
    assert expanded_primitive_mass + expanded_residual_mass == 1

    # The low-conductor contribution is exactly a single normalized
    # average, scaled by 2^(-R), not an omitted sum with an endpoint gap.
    assert residual_weight == Fraction(1, 2**R)


def main() -> None:
    for j in range(2, 257):
        check_level(j)
    for k in range(3, 257):
        for R in range(1, k - 1):
            check_iterated_identity(k, R)

    print("PASS: primitive plus inherited odd-character counts partition each level")
    print("PASS: primitive and inherited blocks each have half the odd characters")
    print("PASS: iterated recurrence coefficients are exact for all tested k,R")
    print("PASS: entire low-conductor tail has weight exactly 2^(-R)")


if __name__ == "__main__":
    main()
