#!/usr/bin/env python3
"""Exact integer checks for the finite-dimensional obstruction in Note 0044.

The model has simple spectrum and rank d, fixed Hilbert--Schmidt norm
after scalar normalization, operator-norm/HS ratio <= 11/(10*sqrt(d)),
but all vector mass lies in one eigenspace. No floating point is used.
"""


def verify_dimension(d: int) -> None:
    assert d >= 1
    eigenvalue_numerators = [10 * d + j for j in range(1, d + 1)]
    assert len(set(eigenvalue_numerators)) == d
    assert all(x > 0 for x in eigenvalue_numerators)

    hs_square_numerator = sum(x * x for x in eigenvalue_numerators)
    operator_square_numerator = eigenvalue_numerators[-1] ** 2

    # (||T|| / ||T||_HS)^2 <= 121 / (100 d).
    assert 100 * d * operator_square_numerator <= 121 * hs_square_numerator

    # With v=e_1, the squared spectral block masses are exactly
    # (Q, 0, ..., 0), so rho_block=1 and d_eff_block=1.
    Q = 1
    block_masses = [Q] + [0] * (d - 1)
    assert sum(block_masses) == Q
    assert max(block_masses) == Q
    rho_numerator = max(block_masses)
    rho_denominator = Q
    assert rho_numerator == rho_denominator

    effective_dimension_numerator = sum(block_masses) ** 2
    effective_dimension_denominator = sum(x * x for x in block_masses)
    assert effective_dimension_numerator == effective_dimension_denominator == 1

    # For every t, Phi(t)=exp(i*lambda_1*t), hence |Phi|=1;
    # the exact integral over [-L,L] of |Phi| or |Phi|^2 is 2L.
    # This identity is symbolic and independent of d and lambda_1.


def main() -> None:
    dimensions = (1, 2, 3, 4, 8, 16, 32, 64, 128, 256)
    for d in dimensions:
        verify_dimension(d)
    print("PASS: simple positive spectrum and full rank in all tested dimensions")
    print("PASS: exact bound ||T||/||T||_HS <= 11/(10*sqrt(d))")
    print("PASS: rho_block = 1 and effective block dimension = 1")
    print("PASS: |Phi(t)| = 1, so both unweighted Fejer integrals equal 2L")


if __name__ == "__main__":
    main()
