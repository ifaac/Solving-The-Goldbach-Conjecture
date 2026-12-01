import Mathlib
import Goldbach.UpperTail.Arithmetic

/-!
# Research Note 0075: upper-tail denominator geometry

This module formalizes the elementary positivity and separation
statements used in Section 1 of Note 0075. The RH Mertens estimate,
the one-variable resolvent bound, and the remaining additive-twist
average are not asserted here.
-/

namespace Goldbach.Notes.Note0075

/--
If q is at least n/(B+1), the cofactor a is at least B+1,
and q is positive, then aq-n is nonnegative.
-/
theorem upper_tail_outer_denominator_nonnegative
    (a B n q : ℝ)
    (hBplus : 0 < B + 1)
    (ha : B + 1 ≤ a)
    (hq : n / (B + 1) ≤ q)
    (hqpos : 0 < q) :
    0 ≤ a * q - n := by
  have hnq : n ≤ (B + 1) * q := by
    calc
      n = (n / (B + 1)) * (B + 1) := by
        field_simp [ne_of_gt hBplus]
      _ ≤ q * (B + 1) :=
        mul_le_mul_of_nonneg_right hq (le_of_lt hBplus)
      _ = (B + 1) * q := by ring
  have hBq : (B + 1) * q ≤ a * q :=
    mul_le_mul_of_nonneg_right ha (le_of_lt hqpos)
  linarith

/--
The endpoint condition x≤B and the support condition a≥B+1
separate the resolvent denominator by at least one.
-/
theorem supported_cofactor_distance
    (a B x : ℝ) (ha : B + 1 ≤ a) (hx : x ≤ B) :
    1 ≤ a - x := by
  linarith

/--
The full Laplace denominator is strictly positive once its
outer part is nonnegative and both b and p are positive.
-/
theorem upper_tail_full_denominator_positive
    (a b p q n B : ℝ)
    (hBplus : 0 < B + 1)
    (ha : B + 1 ≤ a)
    (hq : n / (B + 1) ≤ q)
    (hqpos : 0 < q)
    (hb : 0 < b)
    (hp : 0 < p) :
    0 < a * q - n + b * p := by
  have houter := upper_tail_outer_denominator_nonnegative
    a B n q hBplus ha hq hqpos
  have hbp : 0 < b * p := mul_pos hb hp
  linarith

end Goldbach.Notes.Note0075
