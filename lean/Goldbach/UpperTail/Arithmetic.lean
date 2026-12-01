import Mathlib

/-!
# Exact arithmetic behind the upper-tail diagonal

This file formalizes the rigid-diagonal argument used in Research
Notes 0078 and 0080. No analytic hypothesis is used here.
-/

namespace Goldbach.UpperTail

/-- A positive integer strictly smaller than p cannot be divisible by p. -/
theorem not_dvd_of_pos_lt {a p : ℕ} (ha : 0 < a) (hap : a < p) :
    ¬ p ∣ a := by
  intro hdiv
  have hle : p ≤ a := Nat.le_of_dvd ha hdiv
  omega

/--
A product collision with a prime large factor forces divisibility of
the other large factor. The strict cofactor inequality rules out the
alternative that the prime divides the small cofactor.
-/
theorem product_collision_forces_left_divides_right
    {b₁ b₂ p₁ p₂ : ℕ}
    (hp₁ : Nat.Prime p₁)
    (hb₂ : 0 < b₂)
    (hb₂_lt : b₂ < p₁)
    (hcollision : b₁ * p₁ = b₂ * p₂) :
    p₁ ∣ p₂ := by
  have hdiv : p₁ ∣ b₂ * p₂ := by
    refine ⟨b₁, ?_⟩
    calc
      b₂ * p₂ = b₁ * p₁ := hcollision.symm
      _ = p₁ * b₁ := by ac_rfl
  rcases hp₁.dvd_mul.mp hdiv with hsmall | hlarge
  · exact False.elim ((not_dvd_of_pos_lt hb₂ hb₂_lt) hsmall)
  · exact hlarge

/-- The symmetric divisibility statement for the other prime factor. -/
theorem product_collision_forces_right_divides_left
    {b₁ b₂ p₁ p₂ : ℕ}
    (hp₂ : Nat.Prime p₂)
    (hb₁ : 0 < b₁)
    (hb₁_lt : b₁ < p₂)
    (hcollision : b₁ * p₁ = b₂ * p₂) :
    p₂ ∣ p₁ := by
  have hdiv : p₂ ∣ b₁ * p₁ := by
    refine ⟨b₂, ?_⟩
    calc
      b₁ * p₁ = b₂ * p₂ := hcollision
      _ = p₂ * b₂ := by ac_rfl
  rcases hp₂.dvd_mul.mp hdiv with hsmall | hlarge
  · exact False.elim ((not_dvd_of_pos_lt hb₁ hb₁_lt) hsmall)
  · exact hlarge

/--
Rigid diagonal: if both large factors are prime and both cofactors
are strictly smaller than the opposite prime, equality of products
forces equality in both coordinates.
-/
theorem product_collision_is_diagonal
    {b₁ b₂ p₁ p₂ : ℕ}
    (hp₁ : Nat.Prime p₁)
    (hp₂ : Nat.Prime p₂)
    (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂)
    (hb₁_lt : b₁ < p₂)
    (hb₂_lt : b₂ < p₁)
    (hcollision : b₁ * p₁ = b₂ * p₂) :
    b₁ = b₂ ∧ p₁ = p₂ := by
  have h₁₂ :=
    product_collision_forces_left_divides_right hp₁ hb₂ hb₂_lt hcollision
  have h₂₁ :=
    product_collision_forces_right_divides_left hp₂ hb₁ hb₁_lt hcollision
  have hp : p₁ = p₂ := Nat.dvd_antisymm h₁₂ h₂₁
  have hb : b₁ * p₁ = b₂ * p₁ := by
    simpa [hp] using hcollision
  exact ⟨Nat.mul_right_cancel hp₁.pos hb, hp⟩

/--
Positivity of the pole denominator in the upper-tail range.
The hypotheses encode A = B₁+1, n ≤ A*q, and a ≥ A; positive
b and p then give a*q - n + b*p > 0.
-/
theorem upper_tail_denominator_positive
    {n A a b p q : ℕ}
    (hn : n ≤ A * q)
    (ha : A ≤ a)
    (hb : 0 < b)
    (hp : 0 < p) :
    0 < a * q - n + b * p := by
  have hAq : A * q ≤ a * q := Nat.mul_le_mul_right q ha
  have hbp : 0 < b * p := Nat.mul_pos hb hp
  omega

end Goldbach.UpperTail
