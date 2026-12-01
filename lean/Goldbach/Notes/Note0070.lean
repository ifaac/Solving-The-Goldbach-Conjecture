import Mathlib

/-!
# Research Note 0070: exact residue-variance and resonance identities

This module formalizes three elementary pieces of Note 0070:
the centered real residue-class variance identity, the prime
divisibility alternatives for a resonant frequency, and uniqueness
of representatives in an interval shorter than the modulus.
The complex-weight collision identity and the prime-pair/analytic
aggregation remain separate formalization obligations.
-/

namespace Goldbach.Notes.Note0070

/--
For a finite family of real class sums, the sum of squared deviations
from the average equals the sum of squares minus the square of the
total divided by the number of classes. This is the real-valued
centered variance identity behind equation (2.1) of Note 0070.
-/
theorem centered_real_variance_identity
    {α : Type*} [DecidableEq α]
    (s : Finset α) (S : α → ℝ) :
    (∑ a ∈ s,
      (S a - (∑ b ∈ s, S b) / (s.card : ℝ)) ^ 2) =
      (∑ a ∈ s, (S a) ^ 2) -
        ((∑ b ∈ s, S b) ^ 2) / (s.card : ℝ) := by
  classical
  by_cases hs : s = ∅
  · simp [hs]
  · have hcard : 0 < s.card :=
      Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
    have hN : (s.card : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hcard)
    let M : ℝ := ∑ b ∈ s, S b
    let N : ℝ := s.card
    let c : ℝ := M / N
    have hM : (∑ b ∈ s, S b) = M := rfl
    have hConst :
        (∑ a ∈ s, c ^ 2) = N * c ^ 2 := by
      simp [N, nsmul_eq_mul]
    have hLinear :
        (∑ a ∈ s, (2 * c) * S a) =
          (2 * c) * (∑ a ∈ s, S a) := by
      rw [← Finset.mul_sum]
    have hExpand :
        (∑ a ∈ s, (S a - c) ^ 2) =
          (∑ a ∈ s, (S a) ^ 2) - 2 * c * M + N * c ^ 2 := by
      calc
        (∑ a ∈ s, (S a - c) ^ 2) =
            ∑ a ∈ s, ((S a) ^ 2 - (2 * c) * S a + c ^ 2) := by
              apply Finset.sum_congr rfl
              intro a ha
              ring
        _ = (∑ a ∈ s, (S a) ^ 2) -
              (∑ a ∈ s, (2 * c) * S a) +
              (∑ a ∈ s, c ^ 2) := by
                rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (∑ a ∈ s, (S a) ^ 2) -
              (2 * c) * (∑ a ∈ s, S a) + N * c ^ 2 := by
                rw [hLinear, hConst]
        _ = (∑ a ∈ s, (S a) ^ 2) - 2 * c * M + N * c ^ 2 := by
                rw [hM]
    rw [show (∑ a ∈ s,
        (S a - (∑ b ∈ s, S b) / (s.card : ℝ)) ^ 2) =
          (∑ a ∈ s, (S a - c) ^ 2) by
            simp [M, N, c]]
    rw [hExpand]
    dsimp [M, N, c]
    field_simp [hN]
    ring

/--
For a prime modulus, resonance of a product frequency forces the
modulus to divide at least one factor.
-/
theorem prime_resonance_divisibility_split
    {q n d : ℕ}
    (hq : Nat.Prime q)
    (hres : q ∣ n * d) :
    q ∣ n ∨ q ∣ d :=
  hq.dvd_mul.mp hres

/--
If q is prime, q does not divide n, and a frequency difference
is nonzero but smaller than q, then the product frequency is
nonresonant modulo q.
-/
theorem no_nonzero_small_resonance
    {q n d : ℕ}
    (hq : Nat.Prime q)
    (hn : ¬ q ∣ n)
    (hdpos : 0 < d)
    (hdlt : d < q) :
    ¬ q ∣ n * d := by
  intro hres
  rcases hq.dvd_mul.mp hres with hqn | hqd
  · exact hn hqn
  · have hqle : q ≤ d := Nat.le_of_dvd hdpos hqd
    omega

/--
Two natural representatives below q that are congruent modulo q
and ordered increasingly must be equal. This is the short-interval
uniqueness used for the diagonalization in Note 0070.
-/
theorem congruent_below_modulus_unique
    {q p₁ p₂ : ℕ}
    (hp₁ : p₁ < q)
    (hp₂ : p₂ < q)
    (hp₁₂ : p₁ ≤ p₂)
    (hcong : q ∣ p₂ - p₁) :
    p₁ = p₂ := by
  by_contra hne
  have hpos : 0 < p₂ - p₁ := by omega
  have hqle : q ≤ p₂ - p₁ := Nat.le_of_dvd hpos hcong
  omega

end Goldbach.Notes.Note0070
