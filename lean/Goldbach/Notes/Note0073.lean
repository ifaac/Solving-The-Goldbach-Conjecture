import Mathlib
import Goldbach.UpperTail.KernelAlgebra

/-!
# Research Note 0073: exact low-range phase and support identities

This module formalizes the integer-period invariance of the additive
character, the positivity of the low-range numerator, and the exact
sign conversion for the pole denominator. The RH Mertens estimate,
uniform signed cofactor moments, holomorphic remainder estimates, and
the aggregate prime-pair sum remain separate obligations.
-/

namespace Goldbach.Notes.Note0073

open Goldbach.UpperTail

/-- The additive character is one at the unit integer frequency. -/
theorem e_one : e 1 = 1 := by
  unfold e
  have harg : (2 * Real.pi * (1 : ℝ)) * Complex.I =
      (2 * Real.pi) * Complex.I := by norm_num
  rw [harg, Complex.exp_two_pi_mul_I]

/-- The additive character is one at every nonnegative integer. -/
theorem e_nat (m : ℕ) : e (m : ℝ) = 1 := by
  have h := e_nat_mul (1 : ℝ) m
  simpa [e_one] using h

/-- The additive character is also one at the negative of an integer. -/
theorem e_neg_nat (m : ℕ) : e (-(m : ℝ)) = 1 := by
  have h := e_add (m : ℝ) (-(m : ℝ))
  have hzero : (m : ℝ) + (-(m : ℝ)) = 0 := by ring
  rw [hzero, e_nat] at h
  simpa [e] using h.symm

/--
Shifting the phase by an integer does not change it. This is the
exact arithmetic behind the numerator-independence in Note 0073.
-/
theorem e_sub_nat (x : ℝ) (m : ℕ) :
    e (x - (m : ℝ)) = e x := by
  have harg : x - (m : ℝ) = x + (-(m : ℝ)) := by ring
  rw [harg, e_add, e_neg_nat]
  simp

/--
For the low-range cutoffs, every geometric numerator n-aq-bp
is strictly positive whenever a,b are at most B and
B(p+q)<n.
-/
theorem low_range_geometric_numerator_positive
    {n B p q a b : ℕ}
    (ha : a ≤ B)
    (hb : b ≤ B)
    (hcutoff : B * (p + q) < n) :
    0 < n - (a * q + b * p) := by
  have haq : a * q ≤ B * q := Nat.mul_le_mul_right q ha
  have hbp : b * p ≤ B * p := Nat.mul_le_mul_right p hb
  have hsum : a * q + b * p ≤ B * q + B * p :=
    Nat.add_le_add haq hbp
  have hbound : B * q + B * p = B * (p + q) := by ring
  have hlt : a * q + b * p < n := by
    calc
      a * q + b * p ≤ B * q + B * p := hsum
      _ = B * (p + q) := hbound
      _ < n := hcutoff
  omega

/--
The phase in the geometric-kernel numerator is independent of the
cofactor a: subtracting aq/q is an integer shift.
-/
theorem geometric_numerator_phase_independent_of_a
    (n b p q : ℝ) (a : ℕ) (hq : q ≠ 0) :
    e ((n - (a : ℝ) * q - b * p) / q) =
      e ((n - b * p) / q) := by
  have harg :
      (n - (a : ℝ) * q - b * p) / q =
        (n - b * p) / q - (a : ℝ) := by
    field_simp [hq]
    ring
  rw [harg, e_sub_nat]

/--
The signed denominator in the pole is the negative of the
geometric numerator. Keeping this sign conversion explicit is
essential for signed identities.
-/
theorem pole_denominator_is_negative_geometric_numerator
    (a b p q n : ℕ) :
    (a * q : ℤ) - n + b * p =
      -((n : ℤ) - (a * q : ℤ) - b * p) := by
  ring

end Goldbach.Notes.Note0073
