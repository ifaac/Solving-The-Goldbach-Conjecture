import Mathlib
import Goldbach.UpperTail.Arithmetic

/-!
# Research Note 0078: the rigid product diagonal

This module formalizes the exact collision-rigidity statement used
in Section 3 of Note 0078. It does not formalize the second-moment
expansion's analytic kernel, the RH reciprocal-prime estimate, or
the averaged off-diagonal bound.
-/

namespace Goldbach.Notes.Note0078

open Goldbach.UpperTail

/--
If b₁,b₂ are bounded by B and p₁,p₂ are primes larger than B,
then equality b₁p₁=b₂p₂ forces equality of both coordinates.
This is the zero-frequency diagonal statement in Note 0078.
-/
theorem rigid_product_diagonal
    {B b₁ b₂ p₁ p₂ : ℕ}
    (hp₁ : Nat.Prime p₁)
    (hp₂ : Nat.Prime p₂)
    (hb₁pos : 0 < b₁)
    (hb₂pos : 0 < b₂)
    (hb₁ : b₁ ≤ B)
    (hb₂ : b₂ ≤ B)
    (hB₁ : B < p₁)
    (hB₂ : B < p₂)
    (hcollision : b₁ * p₁ = b₂ * p₂) :
    b₁ = b₂ ∧ p₁ = p₂ := by
  exact product_collision_is_diagonal
    hp₁ hp₂ hb₁pos hb₂pos
    (lt_of_le_of_lt hb₁ hB₂)
    (lt_of_le_of_lt hb₂ hB₁)
    hcollision

end Goldbach.Notes.Note0078
