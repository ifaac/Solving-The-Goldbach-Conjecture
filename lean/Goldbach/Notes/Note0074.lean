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
theorem cofactor_sum_strict_lt_twice_bound
    {B p q a b : ℕ}
    (hB : 0 < B)
    (hpq : p < q)
    (ha : a ≤ B)
    (hb : b ≤ B) :
    a * p + b * q < 2 * B * q := by
  have hap : a * p ≤ B * p := Nat.mul_le_mul_right p ha
  have hbq : b * q ≤ B * q := Nat.mul_le_mul_right q hb
  have hBp : B * p < B * q :=
    Nat.mul_lt_mul_of_pos_left hpq hB
  calc
    a * p + b * q ≤ B * p + B * q :=
      Nat.add_le_add hap hbq
    _ < B * q + B * q := Nat.add_lt_add_right hBp _
    _ = 2 * B * q := by ring

/--
Below the reciprocal-support threshold, the equation a*p + b*q = n
has no solution with a,b at most B when p < q and 2*B*q <= n.
-/
theorem no_representation_below_reciprocal_threshold
    {n B p q a b : ℕ}
    (hB : 0 < B)
    (hpq : p < q)
    (ha : a ≤ B)
    (hb : b ≤ B)
    (hthreshold : 2 * B * q ≤ n) :
    a * p + b * q ≠ n := by
  have hlt : a * p + b * q < n :=
    lt_of_lt_of_le
      (cofactor_sum_strict_lt_twice_bound hB hpq ha hb)
      hthreshold
  exact ne_of_lt hlt

end Goldbach.Notes.Note0074
