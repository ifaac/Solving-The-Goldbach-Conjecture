#!/usr/bin/env python3
"""Exact-rational common-order R/T greedy majorant for the high-class suffix.

This verifier combines:
  * the aggregate R budget from verify_zhao_high_suffix_pair_energy.py;
  * the aggregate T budget from verify_zhao_high_suffix_T_budget.py,
    transferred from Lambda=733/500 to u=36/25;
  * the nine positional R/T caps in certificates/zhao_high_class_caps.json;
  * the common-order countable aligned-cap lemma in Note 0023.

The R caps are nonincreasing. For T, the suffix supremum is taken before
applying the lemma, because the uniform-tail cap is slightly larger than
the ninth finite-interval cap. All values are exact fractions.
"""
from fractions import Fraction as F

FACTOR = F(217847, 200000)  # outward bound for exp(A*(733/500 - 36/25))
U_R = F(500363, 10**6)
U_T_OLD = F(1718679, 250000)

R_CAPS = (
    F(361835904551, 10**12),
    F(175656463325, 10**12),
    F(141690874582, 10**12),
    F(112873660600, 10**12),
    F(88424450313, 10**12),
    F(67681158333, 10**12),
    F(50082055659, 10**12),
    F(35150558034, 10**12),
    F(11734285362, 10**12),
)
T_CAPS_AT_LAMBDA = (
    F(85625654411, 10**12),
    F(78593696365, 10**12),
    F(78232039612, 10**12),
    F(77615520043, 10**12),
    F(77471418671, 10**12),
    F(77164390510, 10**12),
    F(77050037927, 10**12),
    F(75742118091, 10**12),
    F(72163330899, 10**12),
)
T_INFINITY_AT_LAMBDA = F(74885341165, 10**12)


def suffix_majorant(values: tuple[F, ...], tail: F) -> tuple[F, ...]:
    """Smallest nonincreasing majorant respecting all later caps and tail."""
    out = [F(0)] * len(values)
    running = tail
    for i in range(len(values) - 1, -1, -1):
        running = max(values[i], running)
        out[i] = running
    return tuple(out)


def greedy_fill(caps: tuple[F, ...], budget: F) -> tuple[tuple[F, ...], F]:
    """Fill ordered nonincreasing caps from the left; return fill and remainder."""
    remaining = budget
    fill = []
    for cap in caps:
        amount = min(cap, remaining)
        fill.append(amount)
        remaining -= amount
    return tuple(fill), remaining


def ceil_scaled(value: F, scale: int) -> F:
    product = value * scale
    integer = (product.numerator + product.denominator - 1) // product.denominator
    return F(integer, scale)


def main() -> None:
    assert all(R_CAPS[i] >= R_CAPS[i + 1] for i in range(len(R_CAPS) - 1))
    assert R_CAPS[-1] > 0
    # For classes strictly beyond Lambda, R_i(Lambda)=0, so a_infinity=0.
    r_tail = F(0)

    t_tail = T_INFINITY_AT_LAMBDA * FACTOR
    t_caps_scaled = tuple(v * FACTOR for v in T_CAPS_AT_LAMBDA)
    t_majorant = suffix_majorant(t_caps_scaled, t_tail)
    assert all(t_majorant[i] >= t_majorant[i + 1] for i in range(len(t_majorant) - 1))
    assert all(t_majorant[i] >= t_caps_scaled[i] for i in range(len(t_majorant)))
    assert t_majorant[-1] == t_tail

    U_T = U_T_OLD * FACTOR
    g_r, r_remainder = greedy_fill(R_CAPS, U_R)
    g_t, t_remainder = greedy_fill(t_majorant, U_T)

    assert r_remainder == 0  # R budget is exhausted within the finite prefix.
    q_t = t_remainder // t_tail
    q_t = int(q_t)
    r_t = t_remainder - q_t * t_tail
    assert 0 <= r_t < t_tail
    assert q_t == 82

    energy = sum(
        (g_r[i] + g_t[i]) ** 2 for i in range(len(R_CAPS))
    )
    energy += q_t * t_tail**2 + r_t**2

    # Decimal output is an outward-rounded rational upper bound.
    energy_upper = ceil_scaled(energy, 10**6)
    assert energy_upper == F(853217, 10**6)
    assert energy < 1

    print("R aggregate budget <=", U_R)
    print("T aggregate budget <=", U_T, "=", float(U_T))
    print("R greedy fill =", [str(x) for x in g_r])
    print("T finite-prefix greedy fill =", [str(x) for x in g_t])
    print("T uniform tail cap <=", t_tail, "=", float(t_tail))
    print("T tail greedy fill: q =", q_t, "; remainder <=", r_t, "=", float(r_t))
    print("aligned energy <=", energy)
    print("aligned energy <=", energy_upper, "=", float(energy_upper))
    print("PASS: common-order aligned high-suffix R/T energy certificate")


if __name__ == "__main__":
    main()
