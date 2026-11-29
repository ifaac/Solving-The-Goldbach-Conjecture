#!/usr/bin/env python3
"""Exact-rational low- and medium-first-zero class cap verifier.

This covers:
  * a first-zero interval [0, 0.702], with detector scale x=5/6;
  * a first-zero interval [0.702, 0.857], with detector scale x=2.

The script proves the corresponding cumulative count rows and weighted
T_i(733/500) upper bounds.  It does not certify the four prefix R_i caps;
those will use the separate global R budget U_R unless sharper classwise
data is supplied.  It also does not prove the final pair-energy bound.
"""

from fractions import Fraction
from math import factorial


F = Fraction
A = F(263, 80)
LAMBDA = F(733, 500)
TAIL_END = F(26, 5)
B_A = F(2609, 1200)
EPSILON = F(1, 10**8)
PHI = F(1, 3)

MESH = (
    LAMBDA,
    F(31, 20),
    F(33, 20),
    F(9, 5),
    F(2),
    F(23, 10),
    F(13, 5),
    F(3),
    F(7, 2),
    F(4),
    F(9, 2),
    F(26, 5),
)

CASES = (
    {
        "name": "low",
        "a": F(0),
        "b": F(351, 500),
        "x": F(5, 6),
        "expected_B": (8, 9, 10, 12, 16, 23, 33, 55, 108, 227, 554, 3756),
        "expected_T_upper": F(124609734221, 10**12),
    },
    {
        "name": "medium",
        "a": F(351, 500),
        "b": F(857, 1000),
        "x": F(2),
        "expected_B": (7, 7, 8, 9, 11, 15, 21, 32, 61, 132, 363, 6371),
        "expected_T_upper": F(89411173426, 10**12),
    },
)


def moment(n: int) -> Fraction:
    """Integral of t^n g(t) over [0,2], with exact rational arithmetic."""
    return F(1, 30) * (
        F(32 * 2 ** (n + 1), n + 1)
        - F(40 * 2 ** (n + 3), n + 3)
        + F(20 * 2 ** (n + 4), n + 4)
        - F(2 ** (n + 6), n + 6)
    )


MOMENTS = tuple(moment(n) for n in range(90))


def poly_mul(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    c = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    c[i + j] += x * y
    return c


def poly_pow(a: list[Fraction], n: int) -> list[Fraction]:
    out = [F(1)]
    for _ in range(n):
        out = poly_mul(out, a)
    return out


def exp_poly(degree: int, scale: Fraction) -> list[Fraction]:
    return [
        F((-1) ** n, factorial(n)) * scale**n
        for n in range(degree + 1)
    ]


def g_positive_split_bounds(s: Fraction) -> tuple[Fraction, Fraction]:
    """Bounds G(s) by P_21(st/4)^4 and P_22(st/4)^4."""
    assert s >= 0
    lower_poly = poly_pow(exp_poly(21, s / 4), 4)
    upper_poly = poly_pow(exp_poly(22, s / 4), 4)
    lower = sum(c * MOMENTS[i] for i, c in enumerate(lower_poly))
    upper = sum(c * MOMENTS[i] for i, c in enumerate(upper_poly))
    assert 0 < lower <= upper
    return lower, upper


def g_negative_bounds(u: Fraction) -> tuple[Fraction, Fraction]:
    """Bounds G(-u) using a positive Taylor series and geometric tail."""
    assert u >= 0
    degree = 20
    lower = sum(
        u**n * MOMENTS[n] / factorial(n)
        for n in range(degree + 1)
    )
    ratio = 2 * u / (degree + 2)
    assert ratio < 1
    remainder = (
        u ** (degree + 1)
        * MOMENTS[degree + 1]
        / factorial(degree + 1)
        / (1 - ratio)
    )
    return lower, lower + remainder


def exp_negative_polynomial(z: Fraction, degree: int) -> Fraction:
    return sum(
        F((-1) ** n, factorial(n)) * z**n
        for n in range(degree + 1)
    )


def exp_negative_upper(y: Fraction) -> Fraction:
    """Upper bound exp(-y) <= P_22(y/4)^4."""
    z = y / 4
    lower_poly = exp_negative_polynomial(z, 21)
    upper_poly = exp_negative_polynomial(z, 22)
    assert 0 < lower_poly <= upper_poly
    return upper_poly**4


def detector_row(a: Fraction, b: Fraction, x: Fraction, node: Fraction) -> int:
    den_lower, den_upper = g_negative_bounds(a / x)
    g_node_lower, _ = g_positive_split_bounds((node - a) / x)
    xi_upper = (8 * PHI * x / 15) / den_lower
    delta_lower = g_node_lower / den_upper - xi_upper

    if node >= b:
        g_b_lower, _ = g_positive_split_bounds((b - a) / x)
        _, g_node_upper = g_positive_split_bounds((node - a) / x)
        d_lower = max(F(0), (g_b_lower - g_node_upper) / den_upper)
    else:
        d_lower = F(0)

    coefficient = delta_lower**2 - EPSILON
    if delta_lower <= 0 or coefficient <= 0:
        raise ArithmeticError(
            f"detector not positive for a={a}, b={b}, x={x}, node={node}"
        )

    threshold = (1 - 2 * delta_lower * d_lower) / coefficient
    cap = max(0, threshold.numerator // threshold.denominator)
    assert (cap + 1) * coefficient + 2 * delta_lower * d_lower > 1
    return cap


def suffix_minimum(caps: tuple[int, ...]) -> tuple[int, ...]:
    out = [0] * len(caps)
    running = None
    for i in range(len(caps) - 1, -1, -1):
        running = caps[i] if running is None else min(running, caps[i])
        out[i] = running
    return tuple(out)


def tail_remainder_upper() -> Fraction:
    return 100 * exp_negative_upper(TAIL_END * B_A)


def t_envelope(caps: tuple[int, ...]) -> tuple[Fraction, tuple[int, ...]]:
    B = suffix_minimum(caps)
    total = B[0] * exp_negative_upper(A * LAMBDA)
    for i in range(1, len(MESH)):
        difference = B[i] - B[i - 1]
        assert difference >= 0
        total += difference * exp_negative_upper(A * MESH[i - 1])
    total += tail_remainder_upper()
    return total, B


def main() -> None:
    assert MOMENTS[0] == F(8, 9)
    assert F(5, 6) > 2 / A
    assert F(2) > 2 / A
    all_upper = []

    for case in CASES:
        a, b, x = case["a"], case["b"], case["x"]
        assert x >= 4 * a / 5
        caps = tuple(detector_row(a, b, x, node) for node in MESH)
        assert caps == case["expected_B"]
        assert all(caps[i] <= caps[i + 1] for i in range(len(caps) - 1))

        upper, envelope = t_envelope(caps)
        assert upper <= case["expected_T_upper"]
        assert envelope == suffix_minimum(caps)
        all_upper.append(case["expected_T_upper"])

        print(f'{case["name"]} interval [{a}, {b}]')
        print("  B rows =", list(caps))
        print("  suffix minima =", list(envelope))
        print("  T upper <=", case["expected_T_upper"])

    print("common low-class T cap <=", max(all_upper))
    print("tail remainder <=", tail_remainder_upper())
    print("PASS: low and medium detector rows replay exactly")


if __name__ == "__main__":
    main()
