import Mathlib

/-!
# Research Note 0066: exact reciprocal-residue arithmetic

This module formalizes the elementary modular-inverse identity and
the resulting Farey-neighbour determinant identity. The existence
and least-positive normalization of the inverse representatives
are explicit hypotheses; the finite Fourier-row integral and the
external analytic Type-II reduction remain separate obligations.
-/

namespace Goldbach.Notes.Note0066

/--
A positive multiple of P that is strictly below 2P must equal P.
This isolates the elementary interval argument in the proof of
reciprocal-modulus reciprocity.
-/
theorem positive_multiple_below_twice
    {P A : ℕ}
    (hA : 0 < A)
    (hdiv : P ∣ A)
    (hlt : A < 2 * P) :
    A = P :=
  Nat.eq_of_dvd_of_lt_two_mul (Nat.ne_of_gt hA) hdiv hlt

/--
Reciprocity for least positive inverse representatives.
The hypotheses state explicitly that px≡1 (mod q) and
qy≡1 (mod p), with 0<x<q and 0<y<p.
-/
theorem reciprocal_modulus_identity
    {p q x y : ℕ}
    (hp : 0 < p)
    (hq : 0 < q)
    (hcop : Nat.Coprime p q)
    (hxpos : 0 < x)
    (hxlt : x < q)
    (hypos : 0 < y)
    (hylt : y < p)
    (hx : ∃ k : ℕ, p * x = 1 + q * k)
    (hy : ∃ k : ℕ, q * y = 1 + p * k) :
    p * x + q * y = p * q + 1 := by
  let A : ℕ := p * x + q * y - 1
  have hqdiv : q ∣ A := by
    rcases hx with ⟨k, hk⟩
    refine ⟨k + y, ?_⟩
    dsimp [A]
    rw [hk, Nat.mul_add]
    omega
  have hpdiv : p ∣ A := by
    rcases hy with ⟨k, hk⟩
    refine ⟨x + k, ?_⟩
    dsimp [A]
    rw [hk, Nat.mul_add]
    omega
  have hpqdiv : p * q ∣ A :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hpdiv hqdiv
  have hApos : 0 < A := by
    dsimp [A]
    have hpx : 0 < p * x := Nat.mul_pos hp hxpos
    have hqy : 0 < q * y := Nat.mul_pos hq hypos
    omega
  have hpxlt : p * x < p * q :=
    Nat.mul_lt_mul_of_pos_left hxlt hp
  have hqylt : q * y < q * p :=
    Nat.mul_lt_mul_of_pos_left hylt hq
  have hsumlt : p * x + q * y < p * q + q * p :=
    Nat.add_lt_add hpxlt hqylt
  have hfactor : p * q + q * p = 2 * (p * q) := by
    rw [Nat.mul_comm q p]
    omega
  have hAlt : A < 2 * (p * q) := by
    dsimp [A]
    rw [← hfactor]
    omega
  have hAeq : A = p * q :=
    positive_multiple_below_twice hApos hpqdiv hAlt
  dsimp [A] at hAeq
  omega

/--
The reciprocal identity is equivalent to the determinant-one
Farey-neighbour relation after setting r=q-x and s=y.
-/
theorem farey_neighbour_determinant
    {p q x y : ℕ}
    (hrecip : p * x + q * y = p * q + 1) :
    (q : ℤ) * (y : ℤ) -
      (p : ℤ) * ((q : ℤ) - (x : ℤ)) = 1 := by
  have hcast :
      (p : ℤ) * (x : ℤ) + (q : ℤ) * (y : ℤ) =
        (p : ℤ) * (q : ℤ) + 1 := by
    exact_mod_cast hrecip
  linear_combination hcast

end Goldbach.Notes.Note0066
