import Mathlib
import Goldbach.UpperTail.KernelAlgebra

/-!
# Research Note 0080: exact real projection of the upper-tail pole

This module records the exact projection identities used in
Sections 1--2 of Note 0080. It proves the purely imaginary
zero-frequency cancellation and the real sine contribution.
It does not formalize the major-arc symmetry integral or the
analytic prime-sum replacement estimates.
-/

namespace Goldbach.Notes.Note0080

open Goldbach.UpperTail

/--
The oscillatory factor has real part equal to the sine divided by
2π. This is the exact scalar identity behind equation (2.2).
-/
theorem oscillatory_factor_real_part (x : ℝ) :
    ((e x - 1) / ((2 * Real.pi : ℝ) * Complex.I)).re =
      Real.sin (2 * Real.pi * x) / (2 * Real.pi) :=
  real_part_phase_term x

/--
Scaling the oscillatory pole by a nonzero real denominator scales
its real part by the same reciprocal denominator.
-/
theorem scaled_oscillatory_factor_real_part
    (x d : ℝ) (hd : d ≠ 0) :
    (1 / d) *
      (((e x - 1) / ((2 * Real.pi : ℝ) * Complex.I)).re) =
        Real.sin (2 * Real.pi * x) / (2 * Real.pi * d) := by
  rw [oscillatory_factor_real_part]
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hpi, hd]
  <;> ring

/--
The constant (zero-frequency) numerator contributes no real part
after division by a purely imaginary denominator.
-/
theorem zero_frequency_term_real_part
    (d : ℝ) :
    ((((-1 : ℂ) / (((2 * Real.pi * d : ℝ) : ℂ) * Complex.I))).re) = 0 := by
  have h := real_part_real_over_imaginary 0 (2 * Real.pi * d)
  simpa using h

/--
Real projection commutes with a finite sum. This permits the
real-part operation to be applied term by term to the finite
cofactor expansion, before any estimates are made.
-/
theorem real_part_finset_sum
    {α : Type*} (s : Finset α) (f : α → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert a s ha ih =>
      simp [ha, ih]

end Goldbach.Notes.Note0080
