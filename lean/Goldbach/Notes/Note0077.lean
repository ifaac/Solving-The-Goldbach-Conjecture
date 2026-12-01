import Mathlib
import Goldbach.UpperTail.KernelAlgebra

/-!
# Research Note 0077: exact Laplace and phase factorizations

This module formalizes the pointwise exponential separation,
reciprocal-phase identity, finite cofactor-sum factorization, and
algebraic split used in Sections 2--3 of Note 0077. The improper
Laplace integral representation and all RH bounds remain separate
analytic obligations.
-/

namespace Goldbach.Notes.Note0077

open Goldbach.UpperTail

/-- The Laplace exponential separates into its two cofactor factors. -/
theorem laplace_exponential_factorization
    (a b p q n t : ℝ) :
    Real.exp (-t * (a * q - n + b * p)) =
      Real.exp (-t * (a * q - n)) * Real.exp (-t * (b * p)) := by
  have h := laplace_exponent_separation a b p q n t
  rw [h, Real.exp_add]

/--
The two additive phases combine into the reciprocal phase with
numerator n-bp, exactly as in equation (3.5) of Note 0077.
-/
theorem reciprocal_phase_factorization
    (n b p q : ℝ) (hq : q ≠ 0) :
    e (n / q) * e (-(b * p) / q) =
      e ((n - b * p) / q) := by
  have harg : n / q + (-(b * p) / q) = (n - b * p) / q := by
    field_simp [hq]
    ring
  calc
    e (n / q) * e (-(b * p) / q) =
        e (n / q + (-(b * p) / q)) := by
          rw [← e_add]
    _ = e ((n - b * p) / q) := by rw [harg]

/--
The bracket in equation (2.4) of Note 0077 splits exactly into
the radial part and the modular phase-difference part.
-/
theorem pole_bracket_split (z x y : ℂ) :
    z * x - y = (z - 1) * y + z * (x - y) := by
  ring

/--
A finite double sum with separated factors is the product of the
two finite sums. This is the finite algebraic step used when the
two cofactor variables separate in the Laplace representation.
-/
theorem finite_double_sum_factorization
    (A B : Finset ℕ) (f g : ℕ → ℂ) :
    (∑ a ∈ A, ∑ b ∈ B, f a * g b) =
      (∑ a ∈ A, f a) * (∑ b ∈ B, g b) := by
  classical
  calc
    (∑ a ∈ A, ∑ b ∈ B, f a * g b) =
        ∑ a ∈ A, f a * (∑ b ∈ B, g b) := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [Finset.mul_sum]
    _ = (∑ a ∈ A, f a) * (∑ b ∈ B, g b) := by
          rw [Finset.sum_mul]

end Goldbach.Notes.Note0077
