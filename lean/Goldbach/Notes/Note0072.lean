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

end Goldbach.Notes.Note0072
