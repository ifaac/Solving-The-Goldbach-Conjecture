#!/usr/bin/env python3
"""Exhaustive exact-rational check of the cumulative-count Abel envelope.

The important point is that the difference-form bound is global: it follows
after summation by parts.  It is generally false that each individual
interval increment is bounded by the difference of adjacent suffix minima.
"""

from fractions import Fraction
from itertools import product


def suffix_minimum(caps: tuple[int, ...]) -> tuple[int, ...]:
    values = [0] * len(caps)
    running = None
    for j in range(len(caps) - 1, -1, -1):
        running = caps[j] if running is None else min(running, caps[j])
        values[j] = running
    return tuple(values)


def finite_weighted_count(
    counts: tuple[int, ...],
    weights: tuple[Fraction, ...],
) -> Fraction:
    total = weights[0] * counts[0]
    for j in range(1, len(counts)):
        total += weights[j - 1] * (counts[j] - counts[j - 1])
    return total


def envelope_bound(
    caps: tuple[int, ...],
    weights: tuple[Fraction, ...],
) -> Fraction:
    envelope = suffix_minimum(caps)
    total = weights[0] * envelope[0]
    for j in range(1, len(caps)):
        total += (envelope[j] - envelope[j - 1]) * weights[j - 1]
    return total


def all_admissible_counts(caps: tuple[int, ...]):
    max_cap = max(caps, default=0)
    for counts in product(range(max_cap + 1), repeat=len(caps)):
        if any(counts[j] > caps[j] for j in range(len(caps))):
            continue
        if any(counts[j] > counts[j + 1] for j in range(len(caps) - 1)):
            continue
        yield counts


def main() -> None:
    cases = 0
    for intervals in range(1, 4):
        length = intervals + 1
        weights = tuple(Fraction(1, 2**j) for j in range(intervals))
        for caps in product(range(4), repeat=length):
            bound = envelope_bound(caps, weights)
            values = [
                finite_weighted_count(counts, weights)
                for counts in all_admissible_counts(caps)
            ]
            assert values, "the zero count sequence must always be feasible"
            assert max(values) == bound, (caps, weights, max(values), bound)
            cases += 1

    # A concrete warning: the global difference formula is valid, but its
    # coefficient must not be interpreted as an intervalwise increment cap.
    caps = (2, 4, 3)
    envelope = suffix_minimum(caps)
    counts = (0, 3, 3)
    assert all(counts[j] <= caps[j] for j in range(3))
    assert counts[0] <= counts[1] <= counts[2]
    assert counts[1] - counts[0] > envelope[1] - envelope[0]

    print(f"PASS: {cases} cumulative-cap systems checked exactly")
    print("PASS: the summation-by-parts envelope is attained")
    print("PASS: interval increments are not incorrectly bounded by cap differences")


if __name__ == "__main__":
    main()
