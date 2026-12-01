import Mathlib

/-!
# Research Note 0074: diagonal-only support cutoff

This module formalizes the elementary support-vanishing implication
used in Section 5 of Note 0074. It does not formalize the RH moment
bound, the pair-dependent pole estimate, or the weighted prime-pair
summation in Sections 2--4.
-/

namespace Goldbach.Notes.Note0074

/--
Below the reciprocal-support threshold, the equation a*p + b*q = n
has no solution with a,b at most B when p < q and 2*B*q <= n.
This is the exact strict inequality used to show F_{p,q}=0 in
the diagonal-only range.
-/
theorem no_representation_below_reciprocal_threshold
    {n B p q a b : ℕ}
    (hB : 0 < B)
    (hpq : p < q)
    (ha : a ≤ B)
    (hb : b ≤ B)
    (hthreshold : 2 * B * q ≤ n) :
    a * p + b * q ≠ n := by
  intro hrep
  have hap : a * p ≤ B * p := Nat.mul_le_mul_right p ha
  have hbq : b * q ≤ B * q := Nat.mul_le_mul_right q hb
  have hBp : B * p < B * q :=
    Nat.mul_lt_mul_of_pos_left hpq hB
  have hsum : a * p + b * q < B * q + B * q := by
    calc
      a * p + b * q ≤ B * p + B * q :=
        Nat.add_le_add hap hbq
      _ < B * q + B * q := Nat.add_lt_add_right hBp _
  have hlt : a * p + b * q < n := by
    have hdouble : B * q + B * q = 2 * B * q := by omega
    rw [hdouble] at hsum
    exact lt_of_lt_of_le hsum hthreshold
  omega

end Goldbach.Notes.Note0074
