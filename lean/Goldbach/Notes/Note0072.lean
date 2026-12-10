import Mathlib
import Goldbach.UpperTail.KernelAlgebra

/-!
# Research Note 0072: initial Lean formalization

This module begins the proof chain for the low-prime-pair estimate.
The first declaration isolates the purely arithmetic support
contradiction used in Section 2 of the note. It is a supporting
lemma only; it does not yet prove the prime-pair asymptotic.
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



open Goldbach.UpperTail

/--
The additive character has unit modulus. This is the basic
normalization needed before applying the triangle inequality to
the finite geometric kernel in Section 3 of Note 0072.
-/
theorem additive_character_unit_norm (x : ℝ) :
    ‖e x‖ = 1 := by
  simpa [e] using Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

/--
The trivial finite-geometric-kernel estimate: a sum of p values
of the additive character has norm at most p. This is the first
branch of the min bound in equation (3.4) of Note 0072; it does
not yet prove the sharper reciprocal-distance branch.
-/
theorem geometric_kernel_norm_le_cardinality
    (L : ℝ) (p q : ℕ) :
    ‖∑ h ∈ Finset.range p,
      e (((h : ℝ) * L) / ((p : ℝ) * (q : ℝ)))‖ ≤ (p : ℝ) := by
  calc
    ‖∑ h ∈ Finset.range p,
        e (((h : ℝ) * L) / ((p : ℝ) * (q : ℝ)))‖
      ≤ ∑ h ∈ Finset.range p,
          ‖e (((h : ℝ) * L) / ((p : ℝ) * (q : ℝ)))‖ :=
            norm_sum_le _ _
    _ = (p : ℝ) := by
      simp [additive_character_unit_norm]



/--
Chebyshev's elementary upper bound for the logarithmically weighted
prime sum, imported from Mathlib's independently formalized
Chebyshev function. This is the finite form of equation (4.1)
in Note 0072.
-/
theorem prime_log_sum_bound (N : ℕ) :
    (∑ p ∈ Nat.primesLE N, Real.log (p : ℝ)) ≤
      Real.log 4 * (N : ℝ) := by
  calc
    (∑ p ∈ Nat.primesLE N, Real.log (p : ℝ)) =
        Chebyshev.theta (N : ℝ) := by
          symm
          simpa using Chebyshev.theta_eq_sum_primesLE_log N
    _ ≤ Real.log 4 * (N : ℝ) :=
      Chebyshev.theta_le_log4_mul_x (by positivity)

/--
The prime-weighted version of Chebyshev's bound. Multiplying each
logarithmic weight by its prime gives a quadratic upper bound.
This is the outer sum needed in the separated-product range of
Note 0072.
-/
theorem weighted_prime_log_sum_bound (N : ℕ) :
    (∑ p ∈ Nat.primesLE N,
      (p : ℝ) * Real.log (p : ℝ)) ≤
        Real.log 4 * (N : ℝ) ^ 2 := by
  calc
    (∑ p ∈ Nat.primesLE N,
        (p : ℝ) * Real.log (p : ℝ)) ≤
      ∑ p ∈ Nat.primesLE N,
        (N : ℝ) * Real.log (p : ℝ) := by
          apply Finset.sum_le_sum
          intro p hp
          have hpN : (p : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast Nat.le_of_mem_primesLE hp
          have hp1 : 1 ≤ p := by
            have := Nat.two_le_of_mem_primesLE hp
            omega
          have hlog : 0 ≤ Real.log (p : ℝ) :=
            Real.log_nonneg (by exact_mod_cast hp1)
          exact mul_le_mul_of_nonneg_right hpN hlog
    _ = (N : ℝ) *
        (∑ p ∈ Nat.primesLE N, Real.log (p : ℝ)) := by
          simp [Finset.mul_sum]
    _ ≤ (N : ℝ) * (Real.log 4 * (N : ℝ)) := by
          exact mul_le_mul_of_nonneg_left
            (prime_log_sum_bound N) (by positivity)
    _ = Real.log 4 * (N : ℝ) ^ 2 := by ring

/--
A double logarithmic prime sum is bounded by the square of the
outer cutoff. This is the finite nested-sum estimate used in
equation (4.3) of Note 0072 after enlarging each inner range to
all primes not exceeding the outer prime.
-/
theorem nested_prime_log_sum_bound (N : ℕ) :
    (∑ q ∈ Nat.primesLE N,
      Real.log (q : ℝ) *
        (∑ p ∈ Nat.primesLE q, Real.log (p : ℝ))) ≤
      (Real.log 4) ^ 2 * (N : ℝ) ^ 2 := by
  calc
    (∑ q ∈ Nat.primesLE N,
        Real.log (q : ℝ) *
          (∑ p ∈ Nat.primesLE q, Real.log (p : ℝ))) ≤
      ∑ q ∈ Nat.primesLE N,
        Real.log 4 *
          ((q : ℝ) * Real.log (q : ℝ)) := by
            apply Finset.sum_le_sum
            intro q hq
            have hinner := prime_log_sum_bound q
            have hq1 : 1 ≤ q := by
              have := Nat.two_le_of_mem_primesLE hq
              omega
            have hqlog : 0 ≤ Real.log (q : ℝ) :=
              Real.log_nonneg (by exact_mod_cast hq1)
            calc
              Real.log (q : ℝ) *
                  (∑ p ∈ Nat.primesLE q, Real.log (p : ℝ))
                ≤ Real.log (q : ℝ) * (Real.log 4 * (q : ℝ)) :=
                  mul_le_mul_of_nonneg_left hinner hqlog
              _ = Real.log 4 * ((q : ℝ) * Real.log (q : ℝ)) := by ring
    _ = Real.log 4 *
        (∑ q ∈ Nat.primesLE N,
          (q : ℝ) * Real.log (q : ℝ)) := by
            simp [Finset.mul_sum]
    _ ≤ Real.log 4 *
        (Real.log 4 * (N : ℝ) ^ 2) := by
          apply mul_le_mul_of_nonneg_left
            (weighted_prime_log_sum_bound N)
          exact Real.log_nonneg (by norm_num)
    _ = (Real.log 4) ^ 2 * (N : ℝ) ^ 2 := by ring



/-- The additive-character chord has the exact sine expression. -/
theorem additive_character_chord_norm (t : ℝ) :
    ‖e t - (1 : ℂ)‖ = 2 * |Real.sin (Real.pi * t)| := by
  unfold e
  have harg :
      (2 * Real.pi * t) * Complex.I =
        Complex.I * ((2 * Real.pi * t : ℝ) : ℂ) := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show (2 * Real.pi * t) / 2 = Real.pi * t by ring]
  norm_num [Complex.norm_real, Real.norm_eq_abs, abs_mul]

/-- The same chord estimate with the factors in the order used by the kernel identity. -/
theorem additive_character_one_minus_chord_norm (t : ℝ) :
    ‖1 - e t‖ = 2 * |Real.sin (Real.pi * t)| := by
  calc
    ‖1 - e t‖ = ‖-(1 - e t)‖ := by rw [norm_neg]
    _ = ‖e t - 1‖ := by congr 1 <;> ring
    _ = 2 * |Real.sin (Real.pi * t)| := additive_character_chord_norm t

/--
Jordan's inequality gives a lower bound for the chord in terms of
the distance of t from the nearest integer. The interval hypotheses
exclude the zeroes at the endpoints.
-/
theorem additive_character_chord_lower_bound
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    4 * min t (1 - t) ≤ ‖1 - e t‖ := by
  rw [additive_character_one_minus_chord_norm]
  by_cases hhalf : t ≤ 1 / 2
  · rw [min_eq_left (by linarith : t ≤ 1 - t)]
    have harg0 : 0 ≤ Real.pi * t :=
      mul_nonneg Real.pi_pos.le ht0.le
    have hargle : Real.pi * t ≤ Real.pi / 2 := by
      calc
        Real.pi * t ≤ Real.pi * (1 / 2) :=
          mul_le_mul_of_nonneg_left hhalf Real.pi_pos.le
        _ = Real.pi / 2 := by ring
    have harg : |Real.pi * t| ≤ Real.pi / 2 := by
      rw [abs_of_nonneg harg0]
      exact hargle
    have hj := Real.mul_abs_le_abs_sin harg
    have hscale :
        (2 / Real.pi) * (Real.pi * t) = 2 * t := by
      field_simp [ne_of_gt Real.pi_pos]
      <;> ring
    rw [abs_of_nonneg harg0, hscale] at hj
    nlinarith
  · have hhalf' : 1 / 2 < t := by linarith
    rw [min_eq_right (by linarith : 1 - t ≤ t)]
    have harg0 : 0 ≤ Real.pi * (1 - t) :=
      mul_nonneg Real.pi_pos.le (sub_nonneg.mpr ht1.le)
    have hsmall : 1 - t ≤ 1 / 2 := by linarith
    have hargle : Real.pi * (1 - t) ≤ Real.pi / 2 := by
      calc
        Real.pi * (1 - t) ≤ Real.pi * (1 / 2) :=
          mul_le_mul_of_nonneg_left hsmall Real.pi_pos.le
        _ = Real.pi / 2 := by ring
    have harg : |Real.pi * (1 - t)| ≤ Real.pi / 2 := by
      rw [abs_of_nonneg harg0]
      exact hargle
    have hj := Real.mul_abs_le_abs_sin harg
    have hscale :
        (2 / Real.pi) * (Real.pi * (1 - t)) = 2 * (1 - t) := by
      field_simp [ne_of_gt Real.pi_pos]
      <;> ring
    have hsin :
        Real.sin (Real.pi * (1 - t)) = Real.sin (Real.pi * t) := by
      rw [show Real.pi * (1 - t) = Real.pi - Real.pi * t by ring,
        Real.sin_pi_sub]
    rw [abs_of_nonneg harg0, hscale, hsin] at hj
    nlinarith

/--
The sharp reciprocal-distance estimate for the finite geometric
kernel. Together with t = L/(p*q), the denominator is comparable
to min(L, p*q-L)/(p*q), giving the kernel bound used in Section 3.
-/
theorem geometric_kernel_norm_le_reciprocal_distance
    (L : ℝ) (p q : ℕ)
    (hp : 0 < p) (hq : 0 < q)
    (hL : 0 < L)
    (hLpq : L < (p : ℝ) * (q : ℝ)) :
    ‖∑ h ∈ Finset.range p,
      e (((h : ℝ) * L) / ((p : ℝ) * (q : ℝ)))‖ ≤
        1 / (2 * min (L / ((p : ℝ) * (q : ℝ)))
          (1 - L / ((p : ℝ) * (q : ℝ)))) := by
  let t : ℝ := L / ((p : ℝ) * (q : ℝ))
  let K : ℂ := ∑ h ∈ Finset.range p,
    e (((h : ℝ) * L) / ((p : ℝ) * (q : ℝ)))
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hpqR : 0 < (p : ℝ) * (q : ℝ) := mul_pos hpR hqR
  have ht0 : 0 < t := by
    dsimp [t]
    exact div_pos hL hpqR
  have ht1 : t < 1 := by
    dsimp [t]
    rw [div_lt_iff₀ hpqR]
    simpa using hLpq
  have hminpos : 0 < min t (1 - t) :=
    lt_min ht0 (by linarith)
  have hfourpos : 0 < (4 : ℝ) * min t (1 - t) :=
    mul_pos (by norm_num) hminpos
  have hchord := additive_character_chord_lower_bound t ht0 ht1
  have hnum : ‖1 - e (L / (q : ℝ))‖ ≤ 2 := by
    calc
      ‖1 - e (L / (q : ℝ))‖ ≤
          ‖(1 : ℂ)‖ + ‖e (L / (q : ℝ))‖ :=
            norm_sub_le _ _
      _ = 2 := by norm_num [additive_character_unit_norm]
  have hgeom :
      K * (1 - e t) = 1 - e (L / (q : ℝ)) := by
    dsimp [K, t]
    exact upper_tail_geometric_sum hp hq
  have hnorm := congrArg (fun z : ℂ => ‖z‖) hgeom
  rw [norm_mul] at hnorm
  have hnorm' :
      ‖K‖ * ‖1 - e t‖ = ‖1 - e (L / (q : ℝ))‖ := by
    simpa using hnorm
  have hmul :
      ‖K‖ * (4 * min t (1 - t)) ≤ ‖K‖ * ‖1 - e t‖ :=
    mul_le_mul_of_nonneg_left hchord (norm_nonneg K)
  change ‖K‖ ≤ 1 / (2 * min t (1 - t))
  calc
    ‖K‖ = (‖K‖ * (4 * min t (1 - t))) /
        (4 * min t (1 - t)) := by
          field_simp [ne_of_gt hfourpos]
    _ ≤ (‖K‖ * ‖1 - e t‖) /
        (4 * min t (1 - t)) :=
          div_le_div_of_nonneg_right hmul hfourpos.le
    _ = ‖1 - e (L / (q : ℝ))‖ /
        (4 * min t (1 - t)) := by rw [hnorm']
    _ ≤ 2 / (4 * min t (1 - t)) :=
          div_le_div_of_nonneg_right hnum hfourpos.le
    _ = 1 / (2 * min t (1 - t)) := by
          field_simp [ne_of_gt hminpos]
          <;> ring



/--
The geometric-kernel estimate in the unnormalised form used in
equation (3.4): the denominator is the distance of L from the
nearest endpoint of (0,pq), up to the factor pq.
-/
theorem geometric_kernel_norm_le_product_div_distance
    (L : ℝ) (p q : ℕ)
    (hp : 0 < p) (hq : 0 < q)
    (hL : 0 < L)
    (hLpq : L < (p : ℝ) * (q : ℝ)) :
    ‖∑ h ∈ Finset.range p,
      e (((h : ℝ) * L) / ((p : ℝ) * (q : ℝ)))‖ ≤
        ((p : ℝ) * (q : ℝ)) /
          (2 * min L ((p : ℝ) * (q : ℝ) - L)) := by
  let D : ℝ := (p : ℝ) * (q : ℝ)
  have hDpos : 0 < D := by
    dsimp [D]
    exact mul_pos (by exact_mod_cast hp) (by exact_mod_cast hq)
  have hgap : 0 < D - L := by
    dsimp [D]
    linarith
  have hminpos : 0 < min L (D - L) := lt_min hL hgap
  have hmin :
      min (L / D) (1 - L / D) = min L (D - L) / D := by
    rw [show 1 - L / D = (D - L) / D by
      field_simp [ne_of_gt hDpos]
      <;> ring,
      min_div_div_right hDpos.le]
  have hkernel :
      ‖∑ h ∈ Finset.range p,
        e (((h : ℝ) * L) / ((p : ℝ) * (q : ℝ)))‖ ≤
          1 / (2 * min (L / D) (1 - L / D)) := by
    simpa [D] using
      geometric_kernel_norm_le_reciprocal_distance L p q hp hq hL hLpq
  calc
    ‖∑ h ∈ Finset.range p,
        e (((h : ℝ) * L) / ((p : ℝ) * (q : ℝ)))‖
      ≤ 1 / (2 * (min L (D - L) / D)) := by
          simpa [hmin] using hkernel
    _ = D / (2 * min L (D - L)) := by
          field_simp [ne_of_gt hDpos, ne_of_gt hminpos]
          <;> ring
    _ = ((p : ℝ) * (q : ℝ)) /
          (2 * min L ((p : ℝ) * (q : ℝ) - L)) := by
          simp [D]

/--
The first prime-pair majorant needed in equation (4.2). The inner
prime sum is enlarged to all primes p ≤ q; the reciprocal q weight
then cancels the outer q from Chebyshev's bound, leaving a linear
outer cutoff.
-/
theorem near_square_prime_pair_log_sum_bound (N : ℕ) :
    (∑ q ∈ Nat.primesLE N,
      (Real.log (q : ℝ) / (q : ℝ)) *
        (∑ p ∈ Nat.primesLE q, Real.log (p : ℝ))) ≤
      (Real.log 4) ^ 2 * (N : ℝ) := by
  calc
    (∑ q ∈ Nat.primesLE N,
        (Real.log (q : ℝ) / (q : ℝ)) *
          (∑ p ∈ Nat.primesLE q, Real.log (p : ℝ)))
      ≤
      ∑ q ∈ Nat.primesLE N,
        (Real.log (q : ℝ) / (q : ℝ)) *
          (Real.log 4 * (q : ℝ)) := by
            apply Finset.sum_le_sum
            intro q hq
            have hinner := prime_log_sum_bound q
            have hq1 : 1 ≤ q := by
              have := Nat.two_le_of_mem_primesLE hq
              omega
            have hqlog : 0 ≤ Real.log (q : ℝ) :=
              Real.log_nonneg (by exact_mod_cast hq1)
            have hratio :
                0 ≤ Real.log (q : ℝ) / (q : ℝ) :=
              div_nonneg hqlog (by positivity)
            exact mul_le_mul_of_nonneg_left hinner hratio
    _ =
      ∑ q ∈ Nat.primesLE N,
        Real.log 4 * Real.log (q : ℝ) := by
          apply Finset.sum_congr rfl
          intro q hq
          have hqpos : 0 < q := by
            have := Nat.two_le_of_mem_primesLE hq
            omega
          have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hqpos)
          field_simp [hqne]
          <;> ring
    _ = Real.log 4 *
        (∑ q ∈ Nat.primesLE N, Real.log (q : ℝ)) := by
          rw [← Finset.mul_sum]
    _ ≤ Real.log 4 * (Real.log 4 * (N : ℝ)) := by
          exact mul_le_mul_of_nonneg_left
            (prime_log_sum_bound N) (Real.log_nonneg (by norm_num))
    _ = (Real.log 4) ^ 2 * (N : ℝ) := by ring



/--
The elementary divisor-sum estimate used in equation (3.5) of
Note 0072. Double counting pairs (d,m) with d*m ≤ N gives
  sum_{n ≤ N} τ(n) = sum_{d ≤ N} floor(N/d).
Bounding each floor by N/d and the harmonic sum by 1 + log N
gives the stated O(N log(2N)) majorant, here in the explicit
form N * (1 + log N).
-/
theorem divisor_card_sum_le (N : ℕ) :
    (∑ n ∈ Finset.Ioc 0 N, ((Nat.divisors n).card : ℝ)) ≤
      (N : ℝ) * (1 + Real.log (N : ℝ)) := by
  have hcount :
      (∑ n ∈ Finset.Ioc 0 N, (Nat.divisors n).card) =
        ∑ n ∈ Finset.Ioc 0 N, N / n := by
    calc
      (∑ n ∈ Finset.Ioc 0 N, (Nat.divisors n).card) =
          ∑ n ∈ Finset.Ioc 0 N, ArithmeticFunction.sigma 0 n := by
            apply Finset.sum_congr rfl
            intro n hn
            rw [ArithmeticFunction.sigma_zero_apply]
      _ = ∑ n ∈ Finset.Ioc 0 N, N / n :=
        ArithmeticFunction.sum_Ioc_sigma0_eq_sum_div N
  have hcountR :
      (∑ n ∈ Finset.Ioc 0 N, ((Nat.divisors n).card : ℝ)) =
        ∑ n ∈ Finset.Ioc 0 N, ((N / n : ℕ) : ℝ) := by
    exact_mod_cast hcount
  have hquot :
      (∑ n ∈ Finset.Ioc 0 N, ((N / n : ℕ) : ℝ)) ≤
        ∑ n ∈ Finset.Ioc 0 N, (N : ℝ) / (n : ℝ) := by
    apply Finset.sum_le_sum
    intro n hn
    have hnpos : 0 < n := (Finset.mem_Ioc.mp hn).1
    have hmul : (N / n) * n ≤ N := Nat.div_mul_le_self N n
    have hmulR : ((N / n : ℕ) : ℝ) * (n : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast hmul
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hnpos
    exact (le_div_iff₀ hnR).2 (by simpa [mul_comm] using hmulR)
  have hsets : Finset.Ioc 0 N = Finset.Icc 1 N := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  have hharm :
      (harmonic N : ℝ) =
        ∑ n ∈ Finset.Ioc 0 N, (n : ℝ)⁻¹ := by
    rw [hsets, harmonic_eq_sum_Icc]
    simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  have hfactor :
      (∑ n ∈ Finset.Ioc 0 N, (N : ℝ) / (n : ℝ)) =
        (N : ℝ) * (harmonic N : ℝ) := by
    calc
      (∑ n ∈ Finset.Ioc 0 N, (N : ℝ) / (n : ℝ)) =
          (N : ℝ) * (∑ n ∈ Finset.Ioc 0 N, (n : ℝ)⁻¹) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro n hn
            have hnR : (n : ℝ) ≠ 0 := by
              exact ne_of_gt (by exact_mod_cast (Finset.mem_Ioc.mp hn).1)
            simp [div_eq_mul_inv]
      _ = (N : ℝ) * (harmonic N : ℝ) := by rw [← hharm]
  have hharmonic := harmonic_le_one_add_log N
  calc
    (∑ n ∈ Finset.Ioc 0 N, ((Nat.divisors n).card : ℝ))
      = ∑ n ∈ Finset.Ioc 0 N, ((N / n : ℕ) : ℝ) := hcountR
    _ ≤ ∑ n ∈ Finset.Ioc 0 N, (N : ℝ) / (n : ℝ) := hquot
    _ = (N : ℝ) * (harmonic N : ℝ) := hfactor
    _ ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hharmonic (by positivity)

end Goldbach.Notes.Note0072
