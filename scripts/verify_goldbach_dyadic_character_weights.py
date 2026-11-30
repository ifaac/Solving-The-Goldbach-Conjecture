#!/usr/bin/env python3
"""Exact finite checks for the dyadic conductor weights in Note 0048.

For modulus 2^k, primitive odd characters of conductor 4 contribute
one character. For j >= 3, the primitive odd count is 2^(j-3).
After normalization by 2/phi(2^k)=2^(2-k), the conductor weights are
2^(2-k) at conductor 4 and 2^(j-k-1) at conductor 2^j.

This verifies the exact integer counts and rational normalization;
it does not verify the analytic L'/L moment asymptotic.
"""

from fractions import Fraction


def check_exponent(k: int) -> None:
    assert k >= 2
    primitive_odd_counts = {
        2: 1,
        **{j: 1 << (j - 3) for j in range(3, k + 1)},
    }
    total_odd_characters = 1 << (k - 2)
    assert sum(primitive_odd_counts.values()) == total_odd_characters

    normalized_weights = {
        j: Fraction(count, total_odd_characters)
        for j, count in primitive_odd_counts.items()
    }
    assert sum(normalized_weights.values(), Fraction(0)) == 1

    expected_weights = {
        2: Fraction(1, 1 << (k - 2)),
        **{
            j: Fraction(1, 1 << (k + 1 - j))
            for j in range(3, k + 1)
        },
    }
    assert normalized_weights == expected_weights

    # Reindexing j=k-r gives the geometric mixture
    # 1/2 + 1/4 + ... + 2^{-(k-2)}, plus the conductor-4 mass.
    geometric = Fraction(1, 1 << (k - 2))
    geometric += sum(
        (Fraction(1, 1 << (r + 1)) for r in range(k - 2)),
        Fraction(0),
    )
    assert geometric == 1


def main() -> None:
    for k in range(2, 257):
        check_exponent(k)
    print("PASS: primitive odd-conductor counts sum to 2^(k-2), k=2..256")
    print("PASS: normalized conductor weights are exact and sum to 1")
    print("PASS: top-conductor weights reindex as 1/2, 1/4, 1/8, ...")


if __name__ == "__main__":
    main()
