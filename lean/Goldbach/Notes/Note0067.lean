import Mathlib
import Goldbach.UpperTail.KernelAlgebra
import Goldbach.Notes.Note0066
import Goldbach.Notes.Note0073

/-!
# Research Note 0067: reciprocal-modulus Fourier phase transfer

This module formalizes the exact phase transfer in Section 3 of
Note 0067, derived from the reciprocal-modulus identity in Note 0066.
It does not formalize finite Fourier inversion/Parseval for the
supported cofactor function or the final averaged off-diagonal bound.
-/

namespace Goldbach.Notes.Note0067

open Goldbach.UpperTail
open Goldbach.Notes.Note0073

/-- The additive character is one at every integer frequency. -/
theorem e_int (m : ℤ) : e (m : ℝ) = 1 := by
  cases m with
  | ofNat n =>
      exact e_nat n
  | negSucc n =>
      simpa using e_neg_nat (n + 1)

/-- Additive-character subtraction, written as an additive phase split. -/
theorem e_sub (x y : ℝ) : e (x - y) = e x * e (-y) := by
  calc
    e (x - y) = e (x + -y) := by congr 1 <;> ring
    _ = e x * e (-y) := e_add x (-y)

/--
The two reciprocal phases transform exactly under
p*x + q*y = p*q + 1. The integer-frequency contribution disappears
because the additive character is one at every integer.
-/
theorem reciprocal_phase_transfer
    {p q x y : ℕ}
    (hp : p ≠ 0)
    (hq : q ≠ 0)
    (hrecip : p * x + q * y = p * q + 1)
    (n : ℕ) (d : ℤ) :
    e ((n : ℝ) * (d : ℝ) * (y : ℝ) / (p : ℝ)) =
      e ((n : ℝ) * (d : ℝ) / ((p : ℝ) * (q : ℝ))) *
        e (-((n : ℝ) * (d : ℝ) * (x : ℝ) / (q : ℝ))) := by
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have hrecipR :
      (p : ℝ) * (x : ℝ) + (q : ℝ) * (y : ℝ) =
        (p : ℝ) * (q : ℝ) + 1 := by
    exact_mod_cast hrecip
  have hfrac :
      (x : ℝ) / (q : ℝ) + (y : ℝ) / (p : ℝ) =
        1 + 1 / ((p : ℝ) * (q : ℝ)) := by
    field_simp [hpR, hqR]
    nlinarith [hrecipR]
  have hy :
      (y : ℝ) / (p : ℝ) =
        1 + 1 / ((p : ℝ) * (q : ℝ)) - (x : ℝ) / (q : ℝ) := by
    linarith [hfrac]
  have harg :
      (n : ℝ) * (d : ℝ) * (y : ℝ) / (p : ℝ) =
        (n : ℝ) * (d : ℝ) +
          ((n : ℝ) * (d : ℝ) / ((p : ℝ) * (q : ℝ)) -
            (n : ℝ) * (d : ℝ) * (x : ℝ) / (q : ℝ)) := by
    calc
      (n : ℝ) * (d : ℝ) * (y : ℝ) / (p : ℝ)
          = (n : ℝ) * (d : ℝ) * ((y : ℝ) / (p : ℝ)) := by ring
      _ = (n : ℝ) * (d : ℝ) *
          (1 + 1 / ((p : ℝ) * (q : ℝ)) - (x : ℝ) / (q : ℝ)) := by
            rw [hy]
      _ = _ := by ring
  have hnd :
      e ((n : ℝ) * (d : ℝ)) = 1 := by
    have hcast :
        (((n : ℤ) * d : ℤ) : ℝ) = (n : ℝ) * (d : ℝ) := by
      push_cast
      ring
    rw [← hcast, e_int]
  calc
    e ((n : ℝ) * (d : ℝ) * (y : ℝ) / (p : ℝ))
        = e ((n : ℝ) * (d : ℝ) +
            ((n : ℝ) * (d : ℝ) / ((p : ℝ) * (q : ℝ)) -
              (n : ℝ) * (d : ℝ) * (x : ℝ) / (q : ℝ))) := by
                rw [harg]
    _ = e ((n : ℝ) * (d : ℝ)) *
          e (((n : ℝ) * (d : ℝ) / ((p : ℝ) * (q : ℝ))) -
            (n : ℝ) * (d : ℝ) * (x : ℝ) / (q : ℝ)) := by
              rw [e_add]
    _ = e ((n : ℝ) * (d : ℝ)) *
          (e ((n : ℝ) * (d : ℝ) / ((p : ℝ) * (q : ℝ))) *
            e (-((n : ℝ) * (d : ℝ) * (x : ℝ) / (q : ℝ)))) := by
              rw [e_sub]
    _ = e ((n : ℝ) * (d : ℝ) / ((p : ℝ) * (q : ℝ))) *
          e (-((n : ℝ) * (d : ℝ) * (x : ℝ) / (q : ℝ))) := by
              rw [hnd]
              simp

/--
The special case d=k-h is the exact transferred phase in
equation (3.2) of Note 0067. It is stated using an integer frequency
difference so that both signs are included.
-/
theorem two_inverse_phase_transfer
    {p q x y : ℕ}
    (hp : p ≠ 0)
    (hq : q ≠ 0)
    (hrecip : p * x + q * y = p * q + 1)
    (n : ℕ) (h k : ℤ) :
    e ((n : ℝ) * (h : ℝ) * (x : ℝ) / (q : ℝ) +
        (n : ℝ) * (k : ℝ) * (y : ℝ) / (p : ℝ)) =
      e ((n : ℝ) * (h : ℝ) / ((p : ℝ) * (q : ℝ)) +
        (n : ℝ) * ((k - h : ℤ) : ℝ) * (y : ℝ) / (p : ℝ)) := by
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have hrecipR :
      (p : ℝ) * (x : ℝ) + (q : ℝ) * (y : ℝ) =
        (p : ℝ) * (q : ℝ) + 1 := by
    exact_mod_cast hrecip
  have hfrac :
      (x : ℝ) / (q : ℝ) + (y : ℝ) / (p : ℝ) =
        1 + 1 / ((p : ℝ) * (q : ℝ)) := by
    field_simp [hpR, hqR]
    nlinarith [hrecipR]
  have hphase :
      (n : ℝ) * (h : ℝ) * (x : ℝ) / (q : ℝ) +
        (n : ℝ) * (k : ℝ) * (y : ℝ) / (p : ℝ) =
      (n : ℝ) * (h : ℝ) +
        ((n : ℝ) * (h : ℝ) / ((p : ℝ) * (q : ℝ)) +
          (n : ℝ) * ((k - h : ℤ) : ℝ) * (y : ℝ) / (p : ℝ)) := by
    have hcast : ((k - h : ℤ) : ℝ) = (k : ℝ) - (h : ℝ) := by
      push_cast
      ring
    rw [hcast]
    have hx :
        (x : ℝ) / (q : ℝ) =
          1 + 1 / ((p : ℝ) * (q : ℝ)) - (y : ℝ) / (p : ℝ) := by
      linarith [hfrac]
    calc
      _ = (n : ℝ) * (h : ℝ) * ((x : ℝ) / (q : ℝ)) +
          (n : ℝ) * (k : ℝ) * ((y : ℝ) / (p : ℝ)) := by ring
      _ = (n : ℝ) * (h : ℝ) *
          (1 + 1 / ((p : ℝ) * (q : ℝ)) - (y : ℝ) / (p : ℝ)) +
          (n : ℝ) * (k : ℝ) * ((y : ℝ) / (p : ℝ)) := by rw [hx]
      _ = _ := by ring_nf
  have hinteger :
      e ((n : ℝ) * (h : ℝ)) = 1 := by
    have hcast : (((n : ℤ) * h : ℤ) : ℝ) =
        (n : ℝ) * (h : ℝ) := by
      push_cast
      ring
    rw [← hcast, e_int]
  calc
    e ((n : ℝ) * (h : ℝ) * (x : ℝ) / (q : ℝ) +
        (n : ℝ) * (k : ℝ) * (y : ℝ) / (p : ℝ)) =
      e ((n : ℝ) * (h : ℝ) +
        ((n : ℝ) * (h : ℝ) / ((p : ℝ) * (q : ℝ)) +
          (n : ℝ) * ((k - h : ℤ) : ℝ) * (y : ℝ) / (p : ℝ))) := by
            rw [hphase]
    _ = e ((n : ℝ) * (h : ℝ)) *
        e ((n : ℝ) * (h : ℝ) / ((p : ℝ) * (q : ℝ)) +
          (n : ℝ) * ((k - h : ℤ) : ℝ) * (y : ℝ) / (p : ℝ)) := by
            rw [e_add]
    _ = e ((n : ℝ) * (h : ℝ) / ((p : ℝ) * (q : ℝ)) +
          (n : ℝ) * ((k - h : ℤ) : ℝ) * (y : ℝ) / (p : ℝ)) := by
            rw [hinteger]
            simp

end Goldbach.Notes.Note0067
