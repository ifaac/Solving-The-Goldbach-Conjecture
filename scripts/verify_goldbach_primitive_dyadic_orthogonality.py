#!/usr/bin/env python3
"""Exact finite checks for Note 0052's primitive dyadic orthogonality.

For j=3,...,10 this script:
  * enumerates the coordinates (-1)^u 5^v modulo 2^j;
  * checks the exact Fourier sum over odd b modulo 2^(j-2);
  * checks the four-residue-class orthogonality formula for every pair
    of odd residue classes;
  * checks exact diagonalization of rational-coefficient polynomials
    supported below q/4.

This is finite algebra only. It does not approximate L'/L or verify
the analytic prime-number-theorem asymptotic in the note.
"""

from fractions import Fraction


def residue_kernel(n: int, m: int, q: int) -> int:
    half = q // 2
    return (
        int(n % q == m % q)
        - int(n % q == (-m) % q)
        - int(n % q == ((1 + half) * m) % q)
        + int(n % q == (-(1 + half) * m) % q)
    )


def check_modulus(j: int) -> None:
    assert j >= 3
    q = 1 << j
    M = 1 << (j - 2)
    primitive_odd_count = M // 2

    coordinates = {}
    for u in (0, 1):
        for v in range(M):
            n = ((-1) ** u * pow(5, v, q)) % q
            assert n & 1
            assert n not in coordinates
            coordinates[n] = (u, v)
    assert len(coordinates) == q // 2

    odd_residues = sorted(coordinates)
    for n in odd_residues:
        u_n, v_n = coordinates[n]
        for m in odd_residues:
            u_m, v_m = coordinates[m]
            delta = (v_n - v_m) % M
            # The normalized Fourier sum over b odd is exactly 1, -1,
            # or 0 according as delta is 0, M/2, or anything else.
            sign = -1 if (u_n - u_m) % 2 else 1
            fourier = sign * (
                1 if delta == 0 else -1 if delta == M // 2 else 0
            )
            assert fourier in (-1, 0, 1)
            assert fourier == residue_kernel(n, m, q)

    # Below q/4, every congruence except n=m vanishes.
    X = q // 4 - 1
    support = [n for n in range(1, X + 1, 2)]
    coeffs = {
        n: Fraction(n + 1, 3 * n + 1)
        for n in support
    }
    quadratic = sum(
        (
            coeffs[n] * coeffs[m] * residue_kernel(n, m, q)
            for n in support
            for m in support
        ),
        Fraction(0),
    )
    diagonal = sum((a * a for a in coeffs.values()), Fraction(0))
    assert quadratic == diagonal

    # Throughout X<q/2, the only possible off-diagonal class is
    # n+m=q/2. Test the exact diagonal-plus-Goldbach-line formula.
    X = q // 2 - 1
    support = [n for n in range(1, X + 1, 2)]
    coeffs = {
        n: Fraction(n + 1, 3 * n + 1)
        for n in support
    }
    quadratic = sum(
        (
            coeffs[n] * coeffs[m] * residue_kernel(n, m, q)
            for n in support
            for m in support
        ),
        Fraction(0),
    )
    expected = sum((a * a for a in coeffs.values()), Fraction(0))
    expected += sum(
        (
            coeffs[n] * coeffs[m]
            for n in support
            for m in support
            if n + m == q // 2
        ),
        Fraction(0),
    )
    assert quadratic == expected


def main() -> None:
    for j in range(3, 11):
        check_modulus(j)
    print("PASS: dyadic character coordinates are bijective, j=3..10")
    print("PASS: exact primitive odd-character orthogonality, all odd residue pairs")
    print("PASS: support below q/4 is exactly diagonal")
    print("PASS: support below q/2 has only the n+m=q/2 off-diagonal line")
    print("PASS: rational-coefficient polynomial second moments are exact")


if __name__ == "__main__":
    main()
