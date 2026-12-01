import Mathlib
import Goldbach.UpperTail.KernelAlgebra
import Goldbach.Notes.Note0066
import Goldbach.Notes.Note0067

/-!
# Research Note 0071: exact Farey-neighbour and Kloosterman phases

This module formalizes the exact Farey-neighbour determinant,
the reciprocal-fraction gap, and the two-sided phase identity
in Section 1.1 of Note 0071. It does not formalize any of the
external bilinear or trilinear Kloosterman estimates, nor the
frequency-coupled amplitude estimate in Sections 3--4.
-/

namespace Goldbach.Notes.Note0071

open Goldbach.UpperTail

/--
The least-positive inverse relation gives the determinant-one
Farey-neighbour identity after replacing x by q-r.
-/
theorem farey_neighbour_determinant
    {p q x y r s : ℕ}
    (hqx : x ≤ q)
    (hrecip : p * x + q * y = p * q + 1)
    (hr : r = q - x)
    (hs : s = y) :
    (q : ℤ) * (s : ℤ) - (p : ℤ) * (r : ℤ) = 1 := by
  subst r
  subst s
  rw [Nat.cast_sub hqx]
  exact Goldbach.Notes.Note0066.farey_neighbour_determinant hrecip

/--
The two adjacent rational fractions differ by exactly 1/(pq).
This is the real-valued form of the Farey-neighbour relation
in equation (1.4) of Note 0071.
-/
theorem farey_neighbour_fraction_gap
    {p q x y r s : ℕ}
    (hp : p ≠ 0)
    (hq : q ≠ 0)
    (hqx : x ≤ q)
    (hrecip : p * x + q * y = p * q + 1)
    (hr : r = q - x)
    (hs : s = y) :
    (s : ℝ) / (p : ℝ) - (r : ℝ) / (q : ℝ) =
      1 / ((p : ℝ) * (q : ℝ)) := by
  have hdet := farey_neighbour_determinant hqx hrecip hr hs
  have hdetR :
      (q : ℝ) * (s : ℝ) - (p : ℝ) * (r : ℝ) = 1 := by
    exact_mod_cast hdet
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have hfrac :
      (s : ℝ) / (p : ℝ) - (r : ℝ) / (q : ℝ) =
        ((q : ℝ) * (s : ℝ) - (p : ℝ) * (r : ℝ)) /
          ((p : ℝ) * (q : ℝ)) := by
    field_simp [hpR, hqR]
  rw [hdetR] at hfrac
  exact hfrac

set_option maxHeartbeats 1000000 in
/--
The two-sided reciprocal Fourier phase in Note 0071 is exactly
the transferred phase from Note 0067, after replacing the inverse
of p modulo q by q-r. This is equation (1.5).
-/
theorem farey_neighbour_phase_identity
    {p q x y r s : ℕ}
    (hp : p ≠ 0)
    (hq : q ≠ 0)
    (hqx : x ≤ q)
    (hrecip : p * x + q * y = p * q + 1)
    (hr : r = q - x)
    (hs : s = y)
    (n : ℕ) (h k : ℤ) :
    e (-((n : ℝ) * (h : ℝ) * (r : ℝ) / (q : ℝ)) +
        (n : ℝ) * (k : ℝ) * (s : ℝ) / (p : ℝ)) =
      e ((n : ℝ) * (h : ℝ) / ((p : ℝ) * (q : ℝ)) +
        (n : ℝ) * ((k - h : ℤ) : ℝ) * (s : ℝ) / (p : ℝ)) := by
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have hrR : (r : ℝ) = (q : ℝ) - (x : ℝ) := by
    rw [hr, Nat.cast_sub hqx]
  have hsR : (s : ℝ) = (y : ℝ) := by exact_mod_cast hs
  have hshift :
      -((n : ℝ) * (h : ℝ) * (r : ℝ) / (q : ℝ)) +
          (n : ℝ) * (k : ℝ) * (s : ℝ) / (p : ℝ) =
        -((n : ℝ) * (h : ℝ)) +
          ((n : ℝ) * (h : ℝ) * (x : ℝ) / (q : ℝ) +
            (n : ℝ) * (k : ℝ) * (y : ℝ) / (p : ℝ)) := by
    rw [hrR, hsR]
    field_simp [hpR, hqR] <;> ring
  have htwo := Goldbach.Notes.Note0067.two_inverse_phase_transfer
    hp hq hrecip n h k
  have hinteger :
      e (-((n : ℝ) * (h : ℝ))) = 1 := by
    have hcast :
        ((-((n : ℤ) * h) : ℤ) : ℝ) =
          -((n : ℝ) * (h : ℝ)) := by
      push_cast
      ring
    rw [← hcast]
    exact Goldbach.Notes.Note0067.e_int _
  calc
    e (-((n : ℝ) * (h : ℝ) * (r : ℝ) / (q : ℝ)) +
        (n : ℝ) * (k : ℝ) * (s : ℝ) / (p : ℝ))
        = e (-((n : ℝ) * (h : ℝ)) +
            ((n : ℝ) * (h : ℝ) * (x : ℝ) / (q : ℝ) +
              (n : ℝ) * (k : ℝ) * (y : ℝ) / (p : ℝ))) := by
                rw [hshift]
    _ = e (-((n : ℝ) * (h : ℝ))) *
          e ((n : ℝ) * (h : ℝ) * (x : ℝ) / (q : ℝ) +
            (n : ℝ) * (k : ℝ) * (y : ℝ) / (p : ℝ)) := by
              rw [e_add]
    _ = e ((n : ℝ) * (h : ℝ) / ((p : ℝ) * (q : ℝ)) +
          (n : ℝ) * ((k - h : ℤ) : ℝ) * (y : ℝ) / (p : ℝ)) := by
            rw [hinteger]
            rw [hsR]
            exact htwo

end Goldbach.Notes.Note0071
