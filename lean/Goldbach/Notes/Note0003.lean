import Mathlib

/-!
# Research Note 0003: exact support and cutoff exponents

This module formalizes the two-variable bump support implication
and the elementary cutoff exponent used in the high-order
Archimedean expansion. It does not formalize differentiation
under the integral, the uniform derivative bounds for the
Archimedean factor, Taylor's integral remainder, the moment
scaling change of variables, or the final smoothed asymptotic.
-/

namespace Goldbach.Notes.Note0003

/--
If both bump factors are nonzero and the one-variable bump is
supported in (1/5,4/5), then the sum variable v lies in
(2N/5,8N/5). This is the exact support implication for J_v.
-/
theorem two_variable_bump_support
    (φ : ℝ → ℝ) (N v σ : ℝ)
    (hN : 0 < N)
    (hsupp : ∀ x : ℝ, φ x ≠ 0 → (1 / 5 : ℝ) < x ∧ x < 4 / 5)
    (hprod :
      φ (v * σ / N) * φ (v * (1 - σ) / N) ≠ 0) :
    (2 / 5 : ℝ) * N < v ∧ v < (8 / 5 : ℝ) * N := by
  have hφ₁ : φ (v * σ / N) ≠ 0 := by
    intro hzero
    apply hprod
    simp [hzero]
  have hφ₂ : φ (v * (1 - σ) / N) ≠ 0 := by
    intro hzero
    apply hprod
    simp [hzero]
  rcases hsupp (v * σ / N) hφ₁ with ⟨h₁lo, h₁hi⟩
  rcases hsupp (v * (1 - σ) / N) hφ₂ with ⟨h₂lo, h₂hi⟩
  have hsum :
      v * σ / N + v * (1 - σ) / N = v / N := by
    field_simp [ne_of_gt hN]
    ring
  have hlow : (2 / 5 : ℝ) < v / N := by
    rw [← hsum]
    linarith
  have hhigh : v / N < (8 / 5 : ℝ) := by
    rw [← hsum]
    linarith
  constructor
  · exact (lt_div_iff₀ hN).mp hlow
  · exact (div_lt_iff₀ hN).mp hhigh

/--
For the cutoff scale T = eta*N*q/R with 0≤q≤R, the normalized
scale T/N is at most eta. This is the elementary q≤R step in
the final error estimate of Note 0003.
-/
theorem normalized_cutoff_le_eta
    (N q R eta : ℝ)
    (hN : 0 < N)
    (hR : 0 < R)
    (heta : 0 ≤ eta)
    (hq : q ≤ R) :
    (eta * N * q / R) / N ≤ eta := by
  have hqR : q / R ≤ 1 := (div_le_one hR).2 hq
  have hscaled : eta * (q / R) ≤ eta := by
    calc
      eta * (q / R) ≤ eta * 1 :=
        mul_le_mul_of_nonneg_left hqR heta
      _ = eta := by ring
  calc
    (eta * N * q / R) / N = eta * (q / R) := by
      field_simp [ne_of_gt hN]
    _ ≤ eta := hscaled

/--
The fourth-moment cutoff condition eta^(4m)≤1/R implies the
desired half-power saving eta^(2m)≤sqrt(1/R). This is the exact
power conversion behind R^(-1/(4m)) in Note 0003.
-/
theorem cutoff_power_halving
    (m : ℕ) (hm : 2 ≤ m) (R eta : ℝ)
    (hR : 0 < R)
    (heta : 0 ≤ eta)
    (hcut : eta ^ (4 * m) ≤ 1 / R) :
    eta ^ (2 * m) ≤ Real.sqrt (1 / R) := by
  have hpow : (eta ^ (2 * m)) ^ 2 = eta ^ (4 * m) := by
    calc
      (eta ^ (2 * m)) ^ 2 = eta ^ ((2 * m) * 2) := by rw [pow_mul]
      _ = eta ^ (4 * m) := by congr 1 <;> omega
  have hrecip : 0 < 1 / R := by positivity
  have hroot : 0 ≤ Real.sqrt (1 / R) := Real.sqrt_nonneg _
  have hroot_sq :
      (Real.sqrt (1 / R)) ^ 2 = 1 / R :=
    Real.sq_sqrt (le_of_lt hrecip)
  have heta_pow : 0 ≤ eta ^ (2 * m) := pow_nonneg heta _
  have hsq :
      (eta ^ (2 * m)) ^ 2 ≤ (Real.sqrt (1 / R)) ^ 2 := by
    rw [hpow, hroot_sq]
    exact hcut
  nlinarith

/--
Combining the scale inequality with the exponent-halving
inequality gives the normalized kernel cutoff bound.
-/
theorem normalized_cutoff_power_bound
    (m : ℕ) (hm : 2 ≤ m) (N q R eta : ℝ)
    (hN : 0 < N)
    (hR : 0 < R)
    (heta : 0 ≤ eta)
    (hq0 : 0 ≤ q)
    (hq : q ≤ R)
    (hcut : eta ^ (4 * m) ≤ 1 / R) :
    ((eta * N * q / R) / N) ^ (2 * m) ≤ Real.sqrt (1 / R) := by
  have hscale :=
    normalized_cutoff_le_eta N q R eta hN hR heta hq
  have hscaled_nonneg :
      0 ≤ (eta * N * q / R) / N := by
    positivity
  have hpow :
      ((eta * N * q / R) / N) ^ (2 * m) ≤ eta ^ (2 * m) :=
    pow_le_pow_left₀ hscaled_nonneg hscale (by omega)
  exact le_trans hpow (cutoff_power_halving m R eta hR heta hcut)

end Goldbach.Notes.Note0003
