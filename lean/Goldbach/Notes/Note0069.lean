import Mathlib
import Goldbach.UpperTail.KernelAlgebra
import Goldbach.Notes.Note0067
import Goldbach.Notes.Note0073

/-!
# Research Note 0069: exact reciprocity transfer and resonance

This module formalizes the exact inverse-phase transfer inherited
from Note 0067, the prime-divisibility split for resonant
frequencies, and the complete additive-character sum in the
resonant case. The nonresonant Ramanujan-sum estimate and the
averaged progression-error bound remain open.
-/

namespace Goldbach.Notes.Note0069

open Goldbach.UpperTail
open Goldbach.Notes.Note0073
open Goldbach.Notes.Note0067

/--
The inverse phase at modulus p transfers to a smooth reciprocal
phase and the inverse phase at modulus q. The integer-frequency
term is removed exactly.
-/
theorem inverse_phase_modulus_switch
    {p q x y : ℕ}
    (hp : p ≠ 0)
    (hq : q ≠ 0)
    (hrecip : p * x + q * y = p * q + 1)
    (n : ℕ) (d : ℤ) :
    e ((n : ℝ) * (d : ℝ) * (y : ℝ) / (p : ℝ)) =
      e ((n : ℝ) * (d : ℝ) / ((p : ℝ) * (q : ℝ))) *
        e (-((n : ℝ) * (d : ℝ) * (x : ℝ) / (q : ℝ))) :=
  Goldbach.Notes.Note0067.reciprocal_phase_transfer hp hq hrecip n d

/--
For prime q, a resonant product frequency q | n*d must arise
from q dividing n or q dividing the frequency difference d.
-/
theorem prime_resonance_divisibility_split
    {q n d : ℕ}
    (hq : Nat.Prime q)
    (hres : q ∣ n * d) :
    q ∣ n ∨ q ∣ d :=
  hq.dvd_mul.mp hres

/--
If q divides the numerator, the corresponding additive character
is exactly one. This is the elementary resonant case.
-/
theorem resonant_additive_character_is_one
    {q n d : ℕ}
    (hq : 0 < q)
    (hres : q ∣ n * d) :
    e ((n : ℝ) * (d : ℝ) / (q : ℝ)) = 1 := by
  rcases hres with ⟨m, hm⟩
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  have harg :
      (n : ℝ) * (d : ℝ) / (q : ℝ) = (m : ℝ) := by
    have hcast : (n : ℝ) * (d : ℝ) =
        ((n * d : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hcast, hm]
    push_cast
    field_simp [hqR]
  rw [harg, e_nat]

/--
When q divides B, every term in the complete additive residue sum
is one, so the sum over all q residues is q. This is the resonant
complete-modulus case, prior to removing the zero residue.
-/
theorem resonant_complete_residue_sum
    {q B : ℕ}
    (hq : 0 < q)
    (hres : q ∣ B) :
    (∑ a ∈ Finset.range q,
      e ((B : ℝ) * (a : ℝ) / (q : ℝ))) = (q : ℂ) := by
  classical
  rcases hres with ⟨m, hm⟩
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  have hterm (a : ℕ) :
      e ((B : ℝ) * (a : ℝ) / (q : ℝ)) = 1 := by
    have harg :
        (B : ℝ) * (a : ℝ) / (q : ℝ) = (m * a : ℕ) := by
      rw [hm]
      field_simp [hqR]
      push_cast
      ring
    rw [harg, e_nat]
  calc
    (∑ a ∈ Finset.range q,
        e ((B : ℝ) * (a : ℝ) / (q : ℝ))) =
      ∑ a ∈ Finset.range q, (1 : ℂ) := by
        apply Finset.sum_congr rfl
        intro a ha
        exact hterm a
    _ = (q : ℂ) := by simp

end Goldbach.Notes.Note0069
