import Mathlib

/-!
# Exact algebra for the upper-tail pole

These identities formalize the phase and denominator manipulations
used in Research Notes 0077--0080. Prime-distribution and RH
estimates are deliberately not inserted as axioms.
-/

namespace Goldbach.UpperTail

/-- The additive character e(x) = exp(2π i x). -/
noncomputable def e (x : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * x) * Complex.I)

/-- Additivity of the additive character. -/
theorem e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The reciprocal phase splits exactly into its two factors. -/
theorem reciprocal_phase_factorization
    (n b p q : ℝ) (hq : q ≠ 0) :
    e ((n - b * p) / q) = e (n / q) * e (-(b * p) / q) := by
  have hquot : (n - b * p) / q = n / q + (-(b * p)) / q := by
    field_simp
    <;> ring
  rw [hquot, e_add]

/--
Laplace separation of the positive denominator. This is the exact
algebraic factorization behind Note 0077; positivity is needed later
for the integral representation, not for this identity.
-/
theorem laplace_exponent_separation
    (a b p q n t : ℝ) :
    -t * (a * q - n + b * p) =
      (-t * (a * q - n)) + (-t * (b * p)) := by
  ring

/--
Denominator substitution: if q*u = n-b*p, then
a*q-n+b*p = q*(a-u). This is the algebraic core of the
change of variables u = (n-b*p)/q.
-/
theorem denominator_substitution
    (a n b p q u : ℝ)
    (hu : q * u = n - b * p) :
    a * q - n + b * p = q * (a - u) := by
  calc
    a * q - n + b * p = a * q - (n - b * p) := by ring
    _ = a * q - q * u := by rw [← hu]
    _ = q * (a - u) := by ring

/--
The inverse substitution identity, written without division:
the equation u=(n-bp)/q is equivalent to q*u=n-b*p when q
is nonzero.
-/
theorem reciprocal_substitution_iff
    (n b p q u : ℝ) (hq : q ≠ 0) :
    u = (n - b * p) / q ↔ q * u = n - b * p := by
  constructor
  · intro hu
    rw [hu]
    field_simp
  · intro hu
    apply (eq_div_iff hq).2
    simpa [mul_comm] using hu

/--
The real part of a real number divided by a purely imaginary
nonzero denominator is zero. This is the exact algebraic fact
behind the disappearance of the -1 zero-frequency pole under
real projection.
-/
theorem real_part_real_over_imaginary
    (r c : ℝ) :
    (((r : ℂ) - 1) / ((c : ℂ) * Complex.I)).re = 0 := by
  simp [Complex.div_re]

/--
The imaginary component of the additive character is the real sine.
-/
theorem e_im (x : ℝ) :
    (e x).im = Real.sin (2 * Real.pi * x) := by
  simpa [e] using
    (Complex.exp_ofReal_mul_I_im (2 * Real.pi * x))

/--
Exact real projection of the oscillatory pole factor:
Re((e(x)-1)/(2πi)) = sin(2πx)/(2π).
-/
theorem real_part_phase_term (x : ℝ) :
    ((e x - 1) / ((2 * Real.pi : ℝ) * Complex.I)).re =
      Real.sin (2 * Real.pi * x) / (2 * Real.pi) := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have him := e_im x
  rw [Complex.div_re]
  simp [him, Complex.mul_re, Complex.mul_im, hpi]
  <;> field_simp
  <;> ring

end Goldbach.UpperTail
