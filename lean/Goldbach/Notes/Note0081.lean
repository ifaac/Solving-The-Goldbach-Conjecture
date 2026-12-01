import Mathlib

/-!
# Research Note 0081: exact integer-shift identities

This module formalizes the exact algebraic change of variables in
Section 1 of Note 0081. It does not formalize the RH cofactor-sum
bound, the derivative estimates for the smooth kernel, or the two
discrete summations by parts; those remain separate obligations.
-/

namespace Goldbach.Notes.Note0081

/--
The sine phase is unchanged when its argument is shifted by an
integer. This is the exact periodicity used by the substitution
v = b + u in Note 0081, Section 1.
-/
theorem sine_integer_shift (v : ℝ) (b : ℕ) :
    Real.sin (2 * Real.pi * (v - (b : ℝ))) =
      Real.sin (2 * Real.pi * v) := by
  have harg :
      2 * Real.pi * (v - (b : ℝ)) =
        2 * Real.pi * v - (b : ℝ) * (2 * Real.pi) := by
    ring
  rw [harg, Real.sin_sub_nat_mul_two_pi]

/-- The denominator transforms exactly under u = v - b. -/
theorem first_region_denominator_shift (a v : ℝ) (b : ℕ) :
    a - (v - (b : ℝ)) = a + (b : ℝ) - v := by
  ring

/-- The shifted cofactor variable satisfies b + u = v. -/
theorem first_region_cofactor_shift (v : ℝ) (b : ℕ) :
    (b : ℝ) + (v - (b : ℝ)) = v := by
  ring

/--
Exact integrand identity behind equation (1.2) of Note 0081.
No analytic estimate or interchange of integrals is used here.
-/
theorem first_region_integrand_shift
    (a n v : ℝ) (b : ℕ) :
    (Real.sin (2 * Real.pi * (v - (b : ℝ))) /
        (a - (v - (b : ℝ)))) *
      (n - n / ((b : ℝ) + (v - (b : ℝ)))) =
    (Real.sin (2 * Real.pi * v) /
        (a + (b : ℝ) - v)) *
      (n - n / v) := by
  rw [sine_integer_shift, first_region_denominator_shift,
    first_region_cofactor_shift]

/--
The same exact identity with the outer factor 1 / b appearing
in the continuous real-pole kernel. The statement is algebraic;
the range condition b > 0 is needed only when interpreting
this as the original weighted integral.
-/
theorem first_region_weighted_integrand_shift
    (a n v : ℝ) (b : ℕ) :
    (1 / (b : ℝ)) *
        ((Real.sin (2 * Real.pi * (v - (b : ℝ))) /
          (a - (v - (b : ℝ)))) *
          (n - n / ((b : ℝ) + (v - (b : ℝ))))) =
      (1 / (b : ℝ)) *
        ((Real.sin (2 * Real.pi * v) /
          (a + (b : ℝ) - v)) *
          (n - n / v)) := by
  rw [first_region_integrand_shift]

end Goldbach.Notes.Note0081
