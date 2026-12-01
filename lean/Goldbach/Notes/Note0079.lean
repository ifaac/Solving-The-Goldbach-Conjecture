import Mathlib
import Goldbach.UpperTail.KernelAlgebra

/-!
# Research Note 0079: exact reciprocal-kernel substitution

This module formalizes the exact algebraic identities behind the
substitution u = N/x in Sections 1--2 of Note 0079. The integral
change-of-variables theorem, the uniform kernel bound, and the RH
prime-sum replacement error remain separate analytic obligations.
-/

namespace Goldbach.Notes.Note0079

open Goldbach.UpperTail

/-- Under u = N/x, the denominator ax - N becomes N(a-u)/u. -/
theorem denominator_substitution
    (a N u : ℝ) (hu : u ≠ 0) :
    a * (N / u) - N = N * (a - u) / u := by
  field_simp [hu]
  ring

/--
The Jacobian factor and transformed denominator cancel exactly:
(-N/u²)/(N(a-u)/u) = -1/(u(a-u)).
-/
theorem jacobian_over_denominator
    (N u a : ℝ) (hN : N ≠ 0) (hu : u ≠ 0)
    (hau : a - u ≠ 0) :
    (-N / u ^ 2) / (N * (a - u) / u) =
      -1 / (u * (a - u)) := by
  field_simp [hN, hu, hau]
  ring

/-- The phase in the reciprocal kernel is exactly e(u) after u=N/x. -/
theorem phase_after_substitution
    (N x u : ℝ) (hux : u = N / x) :
    e (N / x) = e u := by
  rw [hux]

/--
At the resonant value N=0, the subtracted phase has zero numerator.
This is why the combined phase difference has a continuous zero
rather than a spurious singularity.
-/
theorem phase_difference_at_resonance :
    e 0 - (1 : ℂ) = 0 := by
  simp [e]

/--
Pointwise algebraic form of the substitution in Note 0079:
the product of the original reciprocal denominator and the
Jacobian is the negative transformed reciprocal denominator.
The reversal of integration endpoints removes this minus sign
in the definite-integral identity.
-/
theorem reciprocal_kernel_jacobian
    (a N u : ℝ) (hN : N ≠ 0) (hu : u ≠ 0)
    (hau : a - u ≠ 0) :
    (1 / (a * (N / u) - N)) * (-N / u ^ 2) =
      -1 / (u * (a - u)) := by
  rw [denominator_substitution a N u hu]
  field_simp [hN, hu, hau]
  ring

end Goldbach.Notes.Note0079
