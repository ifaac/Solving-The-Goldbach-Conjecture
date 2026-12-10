import Mathlib
import Goldbach.UpperTail.KernelAlgebra

/-!
# Research Note 0072: supporting Lean formalization

This module formalizes exact support and geometric-kernel identities,
finite geometric-kernel norm bounds, and finite Chebyshev prime-sum
majorants used in the low-prime-pair argument. The analytic divisor
sum and the final asymptotic aggregation remain separate obligations.
These declarations do not yet prove the prime-pair asymptotic.
-/

namespace Goldbach.Notes.Note0072

/--
If both cofactors are at most B, then the linear form a*p + b*q
cannot reach n when the entire upper bound B*(p+q) is below n.

This is the exact elementary contradiction underlying the vanishing
of the reciprocal term in the low-prime-pair range (Note 0072,
Section 2), once the reciprocal-residue converse has been supplied.
-/
theorem no_short_cofactor_representation
    {n B p q a b : ℕ}
    (hbound : B * (p + q) < n)
    (ha : a ≤ B)
    (hb : b ≤ B) :
    a * p + b * q ≠ n := by
  intro hrep
  have hap : a * p ≤ B * p := Nat.mul_le_mul_right p ha
  have hbq : b * q ≤ B * q := Nat.mul_le_mul_right q hb
  have hsum : a * p + b * q ≤ B * (p + q) := by
    calc
      a * p + b * q ≤ B * p + B * q :=
        Nat.add_le_add hap hbq
      _ = B * (p + q) := by rw [Nat.mul_add]
  omega


/--
In the low-prime-pair cutoff, the crossed geometric numerator
n-aq-bp remains positive. This is the support inequality used
before estimating the finite geometric kernel.
-/
theorem low_range_geometric_numerator_bounds
    {n B p q a b : ℕ}
    (ha : a ≤ B)
    (hb : b ≤ B)
    (hapos : 0 < a)
    (hqpos : 0 < q)
    (hcutoff : B * (p + q) < n) :
    0 < n - (a * q + b * p) ∧ n - (a * q + b * p) < n := by
  have haq : a * q ≤ B * q := Nat.mul_le_mul_right q ha
  have hbp : b * p ≤ B * p := Nat.mul_le_mul_right p hb
  have hsum : a * q + b * p ≤ B * q + B * p :=
    Nat.add_le_add haq hbp
  have hfactor : B * q + B * p = B * (p + q) := by
    rw [Nat.mul_add]
    omega
  have hlt : a * q + b * p < n := by
    calc
      a * q + b * p ≤ B * q + B * p := hsum
      _ = B * (p + q) := hfactor
      _ < n := hcutoff
  have hpositive : 0 < a * q + b * p := by
    have hmul : 0 < a * q := Nat.mul_pos hapos hqpos
    omega
  omega

/--
The complementary gap pq-(n-aq-bp) is at least B₁q whenever
the cofactor a is strictly larger than B₁ and n≤pq.
-/
theorem low_range_complementary_gap
    {n B₁ p q a b : ℕ}
    (ha : B₁ < a)
    (hn : n ≤ p * q)
    (hcutoff : a * q + b * p < n) :
    B₁ * q ≤ p * q - (n - (a * q + b * p)) := by
  have hdecomp :
      n - (a * q + b * p) + (a * q + b * p) = n :=
    Nat.sub_add_cancel (Nat.le_of_lt hcutoff)
  have hB₁a : B₁ * q ≤ a * q :=
    Nat.mul_le_mul_right q (Nat.le_of_lt ha)
  calc
    B₁ * q ≤ a * q := hB₁a
    _ ≤ a * q + b * p := Nat.le_add_right _ _
    _ ≤ p * q - (n - (a * q + b * p)) := by omega

/--
When pq≥2n and the geometric numerator lies below n, the
complementary distance pq-L is larger than n. This is the
separated-product alternative in Section 3.2 of Note 0072.
-/
theorem separated_product_gap
    {n p q L : ℕ}
    (hn : 2 * n ≤ p * q)
    (hL : L < n) :
    n < p * q - L := by
  omega

/--
The exact finite geometric-kernel identity used for the diagonal
in Note 0072. This is the algebraic formula before any absolute-value
estimate or prime-pair summation.
-/
theorem exact_diagonal_geometric_kernel
    (L : ℝ) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    (∑ h ∈ Finset.range p,
      Goldbach.UpperTail.e (((h : ℝ) * L) / ((p : ℝ) * (q : ℝ)))) *
      (1 - Goldbach.UpperTail.e (L / ((p : ℝ) * (q : ℝ)))) =
      1 - Goldbach.UpperTail.e (L / (q : ℝ)) :=
  Goldbach.UpperTail.upper_tail_geometric_sum hp hq

/--
If the reciprocal contribution F vanishes and O=F-D is the exact
pairwise decomposition, then the off-diagonal is exactly -D.
-/
theorem off_diagonal_is_negative_diagonal
    (F D O : ℂ) (hdecomp : O = F - D) (hvanish : F = 0) :
    O = -D := by
  rw [hdecomp, hvanish]
  ring


/--
The additive character has unit modulus. This is the norm identity
needed to estimate a finite geometric kernel by the triangle
inequality, without making any assumption about cancellation.
-/
theorem additive_character_norm_eq_one (x : ℝ) :
    ‖Goldbach.UpperTail.e x‖ = 1 := by
  unfold Goldbach.UpperTail.e
  rw [show
      (2 : ℂ) * (Real.pi : ℂ) * (x : ℂ) =
        ((2 * Real.pi * x : ℝ) : ℂ) by
          push_cast
          ring]
  exact Complex.norm_exp_ofReal_mul_I _

/--
The geometric kernel has the unconditional length bound. The sharper
inverse-distance estimate in equation (3.4) still requires a lower
bound for the phase denominator.
-/
theorem geometric_kernel_norm_le_length
    (L : ℝ) {p q : ℕ} :
    ‖∑ h ∈ Finset.range p,
      Goldbach.UpperTail.e (((h : ℝ) * L) /
        ((p : ℝ) * (q : ℝ)))‖ ≤ (p : ℝ) := by
  calc
    ‖∑ h ∈ Finset.range p,
        Goldbach.UpperTail.e (((h : ℝ) * L) /
          ((p : ℝ) * (q : ℝ)))‖
        ≤ ∑ h ∈ Finset.range p,
          ‖Goldbach.UpperTail.e (((h : ℝ) * L) /
            ((p : ℝ) * (q : ℝ)))‖ :=
          norm_sum_le _ _
    _ = ∑ h ∈ Finset.range p, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro h hh
          exact additive_character_norm_eq_one _
    _ = (p : ℝ) := by simp

/--
The exact geometric identity also gives a denominator-sensitive
bound. It is stated with the nonvanishing of the phase denominator
explicit, so no unproved assertion about rational nonresonance is
hidden in the theorem.
-/
theorem geometric_kernel_norm_le_two_div_phase_gap
    (L : ℝ) {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hden : 1 - Goldbach.UpperTail.e
      (L / ((p : ℝ) * (q : ℝ))) ≠ 0) :
    ‖∑ h ∈ Finset.range p,
      Goldbach.UpperTail.e (((h : ℝ) * L) /
        ((p : ℝ) * (q : ℝ)))‖ ≤
      2 / ‖1 - Goldbach.UpperTail.e
        (L / ((p : ℝ) * (q : ℝ)))‖ := by
  let K : ℂ := ∑ h ∈ Finset.range p,
    Goldbach.UpperTail.e (((h : ℝ) * L) /
      ((p : ℝ) * (q : ℝ)))
  let δ : ℂ := 1 - Goldbach.UpperTail.e
    (L / ((p : ℝ) * (q : ℝ)))
  have hgeom :
      K * δ = 1 - Goldbach.UpperTail.e (L / (q : ℝ)) := by
    simpa [K, δ] using
      exact_diagonal_geometric_kernel L hp hq
  have hnumerator :
      ‖1 - Goldbach.UpperTail.e (L / (q : ℝ))‖ ≤ 2 := by
    calc
      ‖1 - Goldbach.UpperTail.e (L / (q : ℝ))‖
          ≤ ‖(1 : ℂ)‖ +
            ‖Goldbach.UpperTail.e (L / (q : ℝ))‖ :=
              norm_sub_le _ _
      _ = 2 := by
            rw [norm_one, additive_character_norm_eq_one]
            norm_num
  have hproduct :
      ‖K‖ * ‖δ‖ =
        ‖1 - Goldbach.UpperTail.e (L / (q : ℝ))‖ := by
    calc
      ‖K‖ * ‖δ‖ = ‖K * δ‖ := by rw [norm_mul]
      _ = ‖1 - Goldbach.UpperTail.e (L / (q : ℝ))‖ := by
            rw [hgeom]
  have hδne : δ ≠ 0 := by
    simpa [δ] using hden
  have hδpos : 0 < ‖δ‖ := norm_pos_iff.mpr hδne
  have hbound : ‖K‖ * ‖δ‖ ≤ 2 := by
    rw [hproduct]
    exact hnumerator
  have hquotient : ‖K‖ ≤ 2 / ‖δ‖ :=
    (le_div_iff₀ hδpos).2 hbound
  simpa [K, δ] using hquotient

/--
If a nonzero reciprocal contribution supplies cofactors bounded by
B and the cutoff satisfies B(p+q)<n, the contribution must vanish.
The support-converse is an explicit hypothesis: connecting the
actual reciprocal-residue expression to such witnesses remains a
separate obligation from Note 0066.
-/
theorem supported_reciprocal_term_vanishes
    {n B p q : ℕ} (F : ℂ)
    (hcutoff : B * (p + q) < n)
    (hsupport : F ≠ 0 →
      ∃ a b : ℕ, a ≤ B ∧ b ≤ B ∧ a * p + b * q = n) :
    F = 0 := by
  by_contra hF
  rcases hsupport hF with ⟨a, b, ha, hb, hrep⟩
  exact no_short_cofactor_representation hcutoff ha hb hrep

/--
The exact support band from Section 5. If the reciprocal term has a
cofactor representation with B₁<a,b≤B₂ and p<q, then
(B₁+1)q<n<2B₂q. No asymptotic estimate is used.
-/
theorem reciprocal_support_band
    {n B₁ B₂ p q a b : ℕ}
    (hp : 0 < p) (hpq : p < q)
    (ha₁ : B₁ < a) (hb₁ : B₁ < b)
    (ha₂ : a ≤ B₂) (hb₂ : b ≤ B₂)
    (hrep : a * p + b * q = n) :
    (B₁ + 1) * q < n ∧ n < 2 * B₂ * q := by
  have hB₂pos : 0 < B₂ := by omega
  have haLower : B₁ + 1 ≤ a := by omega
  have hbLower : B₁ + 1 ≤ b := by omega
  have haUpper : a * p ≤ B₂ * p :=
    Nat.mul_le_mul_right p ha₂
  have hbUpper : b * q ≤ B₂ * q :=
    Nat.mul_le_mul_right q hb₂
  have haLowerMul : (B₁ + 1) * p ≤ a * p :=
    Nat.mul_le_mul_right p haLower
  have hbLowerMul : (B₁ + 1) * q ≤ b * q :=
    Nat.mul_le_mul_right q hbLower
  have hLowerSum :
      (B₁ + 1) * (p + q) ≤ a * p + b * q := by
    calc
      (B₁ + 1) * (p + q)
          = (B₁ + 1) * p + (B₁ + 1) * q := by rw [Nat.mul_add]
      _ ≤ a * p + b * q :=
        Nat.add_le_add haLowerMul hbLowerMul
  have hUpperSum :
      a * p + b * q ≤ B₂ * (p + q) := by
    calc
      a * p + b * q ≤ B₂ * p + B₂ * q :=
        Nat.add_le_add haUpper hbUpper
      _ = B₂ * (p + q) := by rw [Nat.mul_add]
  have hqBelowSum : q < p + q := by omega
  have hLowerStrict :
      (B₁ + 1) * q < (B₁ + 1) * (p + q) :=
    Nat.mul_lt_mul_of_pos_left hqBelowSum (Nat.succ_pos B₁)
  have hUpperArgument : p + q < 2 * q := by omega
  have hUpperStrict :
      B₂ * (p + q) < B₂ * (2 * q) :=
    Nat.mul_lt_mul_of_pos_left hUpperArgument hB₂pos
  constructor
  · calc
      (B₁ + 1) * q < (B₁ + 1) * (p + q) := hLowerStrict
      _ ≤ a * p + b * q := hLowerSum
      _ = n := hrep
  · calc
      n = a * p + b * q := hrep.symm
      _ ≤ B₂ * (p + q) := hUpperSum
      _ < B₂ * (2 * q) := hUpperStrict
      _ = 2 * B₂ * q := by ring


/--
Chebyshev's explicit upper bound for the logarithmically weighted
prime sum, specialized to a natural-number cutoff.
-/
theorem chebyshev_prime_log_sum_bound (N : ℕ) :
    (∑ p ∈ Nat.primesLE N, Real.log (p : ℝ)) ≤
      Real.log 4 * (N : ℝ) := by
  rw [← Chebyshev.theta_eq_sum_primesLE_log N]
  exact Chebyshev.theta_le_log4_mul_x (by positivity)

/--
The same Chebyshev estimate with an additional factor of the prime.
This is the outer sum majorant needed in the separated-product range.
-/
theorem chebyshev_weighted_prime_log_sum_bound (N : ℕ) :
    (∑ p ∈ Nat.primesLE N,
      (p : ℝ) * Real.log (p : ℝ)) ≤
      Real.log 4 * (N : ℝ) ^ 2 := by
  have hprime := chebyshev_prime_log_sum_bound N
  have hN : 0 ≤ (N : ℝ) := by positivity
  calc
    (∑ p ∈ Nat.primesLE N,
        (p : ℝ) * Real.log (p : ℝ))
        ≤ ∑ p ∈ Nat.primesLE N,
          (N : ℝ) * Real.log (p : ℝ) := by
            apply Finset.sum_le_sum
            intro p hp
            have hpN : p ≤ N := Nat.le_of_mem_primesLE hp
            have hlog : 0 ≤ Real.log (p : ℝ) :=
              Real.log_nonneg (by
                exact_mod_cast
                  (Nat.one_le_of_lt (Nat.one_lt_of_mem_primesLE hp)))
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hpN) hlog
    _ = (N : ℝ) *
        (∑ p ∈ Nat.primesLE N, Real.log (p : ℝ)) := by
          rw [← Finset.mul_sum]
    _ ≤ (N : ℝ) * (Real.log 4 * (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hprime hN
    _ = Real.log 4 * (N : ℝ) ^ 2 := by ring

/--
A two-prime logarithmic sum with the inner prime restricted to p≤q
is bounded by the square of the cutoff. The p<q sum in Note 0072
is a subset of this nonnegative majorant.
-/
theorem chebyshev_prime_pair_log_sum_bound (N : ℕ) :
    (∑ q ∈ Nat.primesLE N,
      Real.log (q : ℝ) *
        (∑ p ∈ Nat.primesLE q, Real.log (p : ℝ))) ≤
      (Real.log 4) ^ 2 * (N : ℝ) ^ 2 := by
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  calc
    (∑ q ∈ Nat.primesLE N,
        Real.log (q : ℝ) *
          (∑ p ∈ Nat.primesLE q, Real.log (p : ℝ)))
        ≤ ∑ q ∈ Nat.primesLE N,
          Real.log (q : ℝ) * (Real.log 4 * (q : ℝ)) := by
            apply Finset.sum_le_sum
            intro q hq
            have hqlog : 0 ≤ Real.log (q : ℝ) :=
              Real.log_nonneg (by
                exact_mod_cast
                  (Nat.one_le_of_lt (Nat.one_lt_of_mem_primesLE hq)))
            exact mul_le_mul_of_nonneg_left
              (chebyshev_prime_log_sum_bound q) hqlog
    _ = ∑ q ∈ Nat.primesLE N,
          (Real.log 4) * ((q : ℝ) * Real.log (q : ℝ)) := by
          apply Finset.sum_congr rfl
          intro q hq
          ring
    _ = (Real.log 4) *
          (∑ q ∈ Nat.primesLE N,
            (q : ℝ) * Real.log (q : ℝ)) := by
          rw [← Finset.mul_sum]
    _ ≤ (Real.log 4) *
          (Real.log 4 * (N : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left
        (chebyshev_weighted_prime_log_sum_bound N) hlog4
    _ = (Real.log 4) ^ 2 * (N : ℝ) ^ 2 := by ring

/--
The near-square double prime sum with a reciprocal q-weight has a
linear cutoff bound. This is the finite summation inequality used
after applying the geometric-kernel estimate in Section 4.1.
-/
theorem chebyshev_reciprocal_prime_pair_log_sum_bound (N : ℕ) :
    (∑ q ∈ Nat.primesLE N,
      (Real.log (q : ℝ) / (q : ℝ)) *
        (∑ p ∈ Nat.primesLE q, Real.log (p : ℝ))) ≤
      (Real.log 4) ^ 2 * (N : ℝ) := by
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  calc
    (∑ q ∈ Nat.primesLE N,
        (Real.log (q : ℝ) / (q : ℝ)) *
          (∑ p ∈ Nat.primesLE q, Real.log (p : ℝ)))
        ≤ ∑ q ∈ Nat.primesLE N,
          (Real.log (q : ℝ) / (q : ℝ)) *
            (Real.log 4 * (q : ℝ)) := by
            apply Finset.sum_le_sum
            intro q hq
            have hqposNat : 0 < q := by
              have hqgt : 1 < q := Nat.one_lt_of_mem_primesLE hq
              omega
            have hqpos : 0 < (q : ℝ) := by
              exact_mod_cast hqposNat
            have hqlog : 0 ≤ Real.log (q : ℝ) :=
              Real.log_nonneg (by
                exact_mod_cast
                  (Nat.one_le_of_lt (Nat.one_lt_of_mem_primesLE hq)))
            exact mul_le_mul_of_nonneg_left
              (chebyshev_prime_log_sum_bound q)
              (div_nonneg hqlog hqpos.le)
    _ = ∑ q ∈ Nat.primesLE N,
          (Real.log 4) * Real.log (q : ℝ) := by
          apply Finset.sum_congr rfl
          intro q hq
          have hqposNat : 0 < q := by
            have hqgt : 1 < q := Nat.one_lt_of_mem_primesLE hq
            omega
          have hqpos : (q : ℝ) ≠ 0 := by
            exact_mod_cast (Nat.ne_of_gt hqposNat)
          field_simp [hqpos]
          ring
    _ = (Real.log 4) *
          (∑ q ∈ Nat.primesLE N, Real.log (q : ℝ)) := by
          rw [← Finset.mul_sum]
    _ ≤ (Real.log 4) * (Real.log 4 * (N : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (chebyshev_prime_log_sum_bound N) hlog4
    _ = (Real.log 4) ^ 2 * (N : ℝ) := by ring

end Goldbach.Notes.Note0072
