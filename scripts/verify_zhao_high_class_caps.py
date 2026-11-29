#!/usr/bin/env python3
"""Exact-rational verifier for Zhao's high-class positional R/T caps.

This file verifies only the suffix of ordered character classes with first
zero >= 0.857.  It does not certify the first four prefix classes or the
final packet-energy inequality.

Detector rows use x=2, epsilon_z=10^-8 and the exact rational mesh listed
below.  Every G-value is enclosed by rational Taylor bounds after integrating
the polynomial kernel term-by-term.  The exponential weights in the Abel
envelopes are enclosed by the alternating Taylor polynomials P_21 <= exp(-z)
<= P_22 on 0 <= z <= 5.4, with exp(-y) = exp(-y/4)^4.
"""

from fractions import Fraction
from math import factorial


F = Fraction
A = F(263, 80)
A0 = F(10, 3)
PHI = F(1, 3)
LAMBDA = F(733, 500)
EPSILON = F(1, 10**8)
X = F(2)
TAIL_END = F(26, 5)
B_A = F(2609, 1200)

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

PARTITION = (
    (F(857, 1000), F(1)),
    (F(1), F(105, 100)),
    (F(105, 100), F(110, 100)),
    (F(110, 100), F(115, 100)),
    (F(115, 100), F(120, 100)),
    (F(120, 100), F(125, 100)),
    (F(125, 100), F(130, 100)),
    (F(130, 100), F(140, 100)),
    (F(140, 100), LAMBDA),
)

EXPECTED_ROWS = (
    (7, 7, 8, 9, 11, 14, 19, 30, 55, 112, 280, 2568),
    (6, 7, 7, 8, 10, 13, 18, 28, 50, 98, 228, 1469),
    (6, 7, 7, 8, 10, 13, 18, 27, 48, 94, 214, 1253),
    (6, 7, 7, 8, 10, 13, 17, 26, 47, 91, 202, 1085),
    (6, 7, 7, 8, 10, 13, 17, 26, 46, 87, 190, 950),
    (6, 7, 7, 8, 10, 13, 17, 25, 44, 84, 180, 841),
    (6, 7, 7, 8, 10, 13, 17, 25, 43, 81, 171, 751),
    (6, 7, 7, 8, 10, 12, 16, 25, 42, 78, 163, 676),
    (6, 6, 7, 8, 9, 12, 16, 24, 40, 73, 148, 559),
)
EXPECTED_UNIFORM = (6, 6, 7, 8, 10, 13, 17, 25, 42, 75, 147, 515)
A_INF_UPPER = F(361836, 10**6)
B_INF_UPPER = F(85626, 10**6)


def moment(n: int) -> Fraction:
    """Exact integral of t^n times g(t) over [0,2]."""
    return F(1, 30) * (
        F(32 * 2 ** (n + 1), n + 1)
        - F(40 * 2 ** (n + 3), n + 3)
        + F(20 * 2 ** (n + 4), n + 4)
        - F(2 ** (n + 6), n + 6)
    )


MOMENTS = tuple(moment(n) for n in range(24))


def g_transform_positive_lower(s: Fraction) -> Fraction:
    """Lower bound for G(s), s>=0, using P_21(st)."""
    assert s >= 0 and 2 * s <= F(54, 10)
    return sum(
        ((-s) ** n) * MOMENTS[n] / factorial(n)
        for n in range(22)
    )


def g_transform_positive_upper(s: Fraction) -> Fraction:
    """Upper bound for G(s), s>=0, using P_22(st)."""
    assert s >= 0 and 2 * s <= F(54, 10)
    return sum(
        ((-s) ** n) * MOMENTS[n] / factorial(n)
        for n in range(23)
    )


def g_transform_negative_bounds(u: Fraction) -> tuple[Fraction, Fraction]:
    """Bounds for G(-u), u>=0, using a positive Taylor series."""
    assert u >= 0
    degree = 20
    lower = sum(
        (u ** n) * MOMENTS[n] / factorial(n)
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


def detector_lower(
    first_zero_lower: Fraction,
    first_zero_upper: Fraction,
    node: Fraction,
) -> tuple[Fraction, Fraction]:
    """Certified lower bounds for Delta(node) and the D increment.

    The class first zero is assumed to belong to [a,b].  For node < b,
    no positive D contribution is forced, so the safe lower bound is zero.
    For node >= b, the first zero contributes at least psi(b)-psi(node).
    """
    a = first_zero_lower
    b = first_zero_upper
    den_lower, den_upper = g_transform_negative_bounds(a / X)

    node_argument = (node - a) / X
    g_node_lower = g_transform_positive_lower(node_argument)
    xi_upper = (8 * PHI * X / 15) / den_lower
    delta_lower = g_node_lower / den_upper - xi_upper

    if node >= b:
        g_b_lower = g_transform_positive_lower((b - a) / X)
        g_node_upper = g_transform_positive_upper(node_argument)
        d_lower = max(F(0), (g_b_lower - g_node_upper) / den_upper)
    else:
        d_lower = F(0)

    return delta_lower, d_lower


def detector_count_cap(
    first_zero_lower: Fraction,
    first_zero_upper: Fraction,
    node: Fraction,
) -> int:
    delta_lower, d_lower = detector_lower(
        first_zero_lower, first_zero_upper, node
    )
    coefficient = delta_lower ** 2 - EPSILON
    if delta_lower <= 0 or coefficient <= 0:
        raise ArithmeticError(
            f"detector gap not certified for [{first_zero_lower},"
            f"{first_zero_upper}] at node {node}"
        )

    threshold = (1 - 2 * delta_lower * d_lower) / coefficient
    cap = max(0, threshold.numerator // threshold.denominator)

    # If N(node) >= cap+1, the detector left side is strictly > 1.
    assert (
        (cap + 1) * coefficient + 2 * delta_lower * d_lower > 1
    )
    return cap


def uniform_count_cap(node: Fraction) -> int:
    """Count cap for every class with first zero >= Lambda.

    We deliberately use D_-=0; this is weaker but valid without knowing
    whether the class first zero lies below the mesh node.
    """
    delta_lower, _ = detector_lower(LAMBDA, LAMBDA, node)
    coefficient = delta_lower ** 2 - EPSILON
    if delta_lower <= 0 or coefficient <= 0:
        raise ArithmeticError(f"uniform detector gap fails at node {node}")
    threshold = 1 / coefficient
    cap = max(0, threshold.numerator // threshold.denominator)
    assert (cap + 1) * coefficient > 1
    return cap


def suffix_minimum(caps: tuple[int, ...]) -> tuple[int, ...]:
    out = [0] * len(caps)
    running = None
    for i in range(len(caps) - 1, -1, -1):
        running = caps[i] if running is None else min(running, caps[i])
        out[i] = running
    return tuple(out)


def exp_negative_polynomial(z: Fraction, degree: int) -> Fraction:
    return sum(
        ((-z) ** n) / factorial(n)
        for n in range(degree + 1)
    )


def exp_negative_bounds(y: Fraction) -> tuple[Fraction, Fraction]:
    """Exact bounds from P_21(y/4)^4 <= exp(-y) <= P_22(y/4)^4."""
    z = y / 4
    if not F(0) <= z <= F(54, 10):
        raise ValueError(f"Taylor argument outside certified interval: {z}")
    lower = exp_negative_polynomial(z, 21)
    upper = exp_negative_polynomial(z, 22)
    if lower <= 0 or upper <= 0:
        raise ArithmeticError("exponential enclosure is not positive")
    return lower ** 4, upper ** 4


def exp_negative_upper(y: Fraction) -> Fraction:
    return exp_negative_bounds(y)[1]


def exp_negative_lower(y: Fraction) -> Fraction:
    return exp_negative_bounds(y)[0]


def branch_envelope(
    caps: tuple[int, ...],
    first_zero_lower: Fraction,
) -> tuple[Fraction, Fraction, tuple[int, ...]]:
    """Return rigorous upper bounds for T_i and R_i in one branch."""
    envelope = suffix_minimum(caps)
    tail = 100 * exp_negative_upper(TAIL_END * B_A)

    t_upper = envelope[0] * exp_negative_upper(A * LAMBDA)
    for i in range(1, len(MESH)):
        difference = envelope[i] - envelope[i - 1]
        assert difference >= 0
        t_upper += difference * exp_negative_upper(A * MESH[i - 1])
    t_upper += tail

    # e^(-Aa) - e^(-A Lambda) is enclosed from above.
    r_upper = envelope[0] * (
        exp_negative_upper(A * first_zero_lower)
        - exp_negative_lower(A * LAMBDA)
    )
    return r_upper, t_upper, envelope


def ceiling_scaled(value: Fraction, scale: int) -> int:
    product = value * scale
    return (product.numerator + product.denominator - 1) // product.denominator


def main() -> None:
    assert MOMENTS[0] == F(8, 9)
    assert 2 * (TAIL_END - PARTITION[0][0]) / X < F(54, 10)
    assert X >= F(3, 5)
    assert all(X >= 4 * a / 5 for a, _ in PARTITION)
    assert X > 2 / A

    all_branch_r = []
    all_branch_t = []

    for index, (a, b) in enumerate(PARTITION):
        caps = tuple(detector_count_cap(a, b, node) for node in MESH)
        assert caps == EXPECTED_ROWS[index]
        assert all(caps[i] <= caps[i + 1] for i in range(len(caps) - 1))
        r_upper, t_upper, envelope = branch_envelope(caps, a)
        all_branch_r.append(r_upper)
        all_branch_t.append(t_upper)

        print(
            f"interval [{a},{b}]: B={list(caps)}; "
            f"R<={float(r_upper):.12f}; T<={float(t_upper):.12f}"
        )

    uniform = tuple(uniform_count_cap(node) for node in MESH)
    assert uniform == EXPECTED_UNIFORM
    _, uniform_t_upper, uniform_envelope = branch_envelope(
        uniform, LAMBDA
    )
    assert uniform_t_upper <= max(all_branch_t)

    a_infinity = max(all_branch_r)
    b_infinity = max(max(all_branch_t), uniform_t_upper)
    assert a_infinity <= A_INF_UPPER
    assert b_infinity <= B_INF_UPPER

    print("uniform suffix B =", list(uniform))
    print(f"uniform suffix T <= {float(uniform_t_upper):.12f}")
    print("mesh =", [str(w) for w in MESH])
    print("epsilon_z =", EPSILON, "; detector scale x =", X)
    print("a_infinity <=", A_INF_UPPER)
    print("b_infinity <=", B_INF_UPPER)
    print("PASS: all high-class detector rows and Abel caps replay exactly")


if __name__ == "__main__":
    main()
