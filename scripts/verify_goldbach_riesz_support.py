#!/usr/bin/env python3
"""Exact finite checks for the Goldbach Riesz-vector support reduction.

Checks:
  * V(u)/u^2 = -(Phi(u)/u)' for a rational compactly supported toy Phi;
  * integral_t^b V(u)/u^2 du = Phi(t)/t exactly on the support;
  * for sample even N, indices in [N/3,2N/3] have no nonzero
    difference multiple of N and their only positive sum multiple
    of N is N itself.

This does not prove the uniform prime-pair estimate or Goldbach.
"""

from fractions import Fraction


def trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def add(p, q):
    out = [Fraction(0)] * max(len(p), len(q))
    for i, a in enumerate(p):
        out[i] += a
    for i, b in enumerate(q):
        out[i] += b
    return trim(out)


def scale(p, c):
    return trim([Fraction(c) * a for a in p])


def mul(p, q):
    out = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return trim(out)


def derivative(p):
    if len(p) <= 1:
        return [Fraction(0)]
    return trim([Fraction(i) * p[i] for i in range(1, len(p))])


def evaluate(p, x):
    acc = Fraction(0)
    for a in reversed(p):
        acc = acc * x + a
    return acc


def integral_v_over_u2(p_v, left, right):
    """Integrate V(u)/u^2 exactly; coefficient of u^1 must vanish."""
    total = Fraction(0)
    for k, coefficient in enumerate(p_v):
        if coefficient == 0:
            continue
        exponent = k - 2
        if exponent == -1:
            raise AssertionError("unexpected logarithmic term: V_1 != 0")
        power = exponent + 1
        total += coefficient * (
            right**power - left**power
        ) / power
    return total


def check_tail_identity():
    a = Fraction(1, 3)
    b = Fraction(2, 3)

    # Phi(u)=(u-a)^3(b-u)^3 on [a,b], zero outside.
    # This rational toy is sufficiently regular for the exact
    # integration identity; smoothness at the endpoints is not
    # needed for this algebraic check.
    left_factor = [ -a, Fraction(1) ]
    right_factor = [ b, Fraction(-1) ]
    phi = mul(mul(mul(left_factor, left_factor), left_factor),
              mul(mul(right_factor, right_factor), right_factor))
    u_phi_prime = [Fraction(0)] + derivative(phi)
    v = add(phi, scale(u_phi_prime, -1))

    # V(u)=Phi(u)-u*Phi'(u) has no u^1 term.
    if len(v) > 1 and v[1] != 0:
        raise AssertionError("coefficient of u in V should vanish")

    samples = [
        Fraction(1, 3),
        Fraction(3, 8),
        Fraction(2, 5),
        Fraction(1, 2),
        Fraction(3, 5),
        Fraction(5, 8),
        Fraction(2, 3),
    ]
    for t in samples:
        lhs = integral_v_over_u2(v, t, b)
        rhs = evaluate(phi, t) / t
        if lhs != rhs:
            raise AssertionError(f"tail identity failed at {t}: {lhs} != {rhs}")

    # Below the support, the full integral is zero because Phi(a)=0.
    if integral_v_over_u2(v, a, b) != 0:
        raise AssertionError("tail below support should vanish")


def check_congruence_support():
    checked_pairs = 0
    for N in (6, 8, 10, 12, 18, 30, 42, 60, 120, 300):
        lo = (N + 2) // 3
        hi = (2 * N) // 3
        indices = range(lo, hi + 1)
        for n in indices:
            for m in indices:
                difference = n - m
                if difference != 0 and difference % N == 0:
                    raise AssertionError(
                        f"nonzero difference resonance at N={N}, n={n}, m={m}"
                    )
                total = n + m
                if total % N == 0 and total != N:
                    raise AssertionError(
                        f"unexpected sum resonance at N={N}, n={n}, m={m}"
                    )
                checked_pairs += 1
    return checked_pairs


def main():
    check_tail_identity()
    pairs = check_congruence_support()
    print("PASS: exact rational tail identity for the toy compact profile")
    print(f"PASS: support eliminates difference and higher sum lines ({pairs} pairs)")


if __name__ == "__main__":
    main()
