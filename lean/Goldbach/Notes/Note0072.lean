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


/--
Chebyshev's explicit upper bound for the logarithmically weighted primes,
specialized to an integer cutoff.  This is the prime-sum input used in both
weighted aggregations in Section 4 of Note 0072.
-/
theorem low_prime_log_weight_sum_bound (X : ℕ) :
    (∑ p ∈ Nat.primesLE X, Real.log (p : ℝ)) ≤
      Real.log 4 * (X : ℝ) := by
  rw [← Chebyshev.theta_eq_sum_primesLE_log X]
  exact Chebyshev.theta_le_log4_mul_x (x := (X : ℝ)) (by positivity)

/--
The corresponding first-moment bound with an extra prime factor.  It follows
from the same Chebyshev estimate and the support condition p ≤ X.
-/
theorem low_prime_index_log_weight_sum_bound (X : ℕ) :
    (∑ p ∈ Nat.primesLE X, (p : ℝ) * Real.log (p : ℝ)) ≤
      Real.log 4 * (X : ℝ) ^ 2 := by
  calc
    (∑ p ∈ Nat.primesLE X, (p : ℝ) * Real.log (p : ℝ))
        ≤ ∑ p ∈ Nat.primesLE X, (X : ℝ) * Real.log (p : ℝ) := by
          apply Finset.sum_le_sum
          intro p hp
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast Nat.le_of_mem_primesLE hp)
            (Real.log_nonneg (by exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) (Nat.two_le_of_mem_primesLE hp))))
    _ = (X : ℝ) * (∑ p ∈ Nat.primesLE X, Real.log (p : ℝ)) := by
          rw [← Finset.mul_sum]
    _ ≤ (X : ℝ) * (Real.log 4 * (X : ℝ)) :=
          mul_le_mul_of_nonneg_left (low_prime_log_weight_sum_bound X) (by positivity)
    _ = Real.log 4 * (X : ℝ) ^ 2 := by ring


/--
The prime-pair logarithmic first moment is bounded by the square of the
Chebyshev scale.  The inner sum is enlarged to all primes up to q.
-/
theorem low_prime_pair_log_weight_sum_bound (X : ℕ) :
    (∑ q ∈ Nat.primesLE X,
      Real.log (q : ℝ) *
        (∑ p ∈ Nat.primesLE q, Real.log (p : ℝ))) ≤
      (Real.log 4) ^ 2 * (X : ℝ) ^ 2 := by
  calc
    (∑ q ∈ Nat.primesLE X,
      Real.log (q : ℝ) *
        (∑ p ∈ Nat.primesLE q, Real.log (p : ℝ)))
        ≤ ∑ q ∈ Nat.primesLE X,
            Real.log (q : ℝ) * (Real.log 4 * (q : ℝ)) := by
          apply Finset.sum_le_sum
          intro q hq
          exact mul_le_mul_of_nonneg_left
            (low_prime_log_weight_sum_bound q)
            (Real.log_nonneg (by exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) (Nat.two_le_of_mem_primesLE hq))))
    _ = Real.log 4 *
        (∑ q ∈ Nat.primesLE X, (q : ℝ) * Real.log (q : ℝ)) := by
          congr 1
          apply Finset.sum_congr rfl
          intro q hq
          ring
    _ ≤ Real.log 4 * (Real.log 4 * (X : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (low_prime_index_log_weight_sum_bound X)
            (Real.log_nonneg (by norm_num))
    _ = (Real.log 4) ^ 2 * (X : ℝ) ^ 2 := by ring

/--
The reciprocal-weighted prime-pair logarithmic sum has one Chebyshev
saving in the outer prime variable.
-/
theorem low_prime_pair_reciprocal_log_weight_sum_bound (X : ℕ) :
    (∑ q ∈ Nat.primesLE X,
      (Real.log (q : ℝ) / (q : ℝ)) *
        (∑ p ∈ Nat.primesLE q, Real.log (p : ℝ))) ≤
      (Real.log 4) ^ 2 * (X : ℝ) := by
  calc
    (∑ q ∈ Nat.primesLE X,
      (Real.log (q : ℝ) / (q : ℝ)) *
        (∑ p ∈ Nat.primesLE q, Real.log (p : ℝ)))
        ≤ ∑ q ∈ Nat.primesLE X,
            (Real.log (q : ℝ) / (q : ℝ)) *
              (Real.log 4 * (q : ℝ)) := by
          apply Finset.sum_le_sum
          intro q hq
          apply mul_le_mul_of_nonneg_left
            (low_prime_log_weight_sum_bound q)
          exact div_nonneg
            (Real.log_nonneg (by exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) (Nat.two_le_of_mem_primesLE hq))))
            (by positivity)
    _ = Real.log 4 * (∑ q ∈ Nat.primesLE X, Real.log (q : ℝ)) := by
          congr 1
          apply Finset.sum_congr rfl
          intro q hq
          have hqpos : (q : ℝ) ≠ 0 := by
            exact_mod_cast (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_two
              (Nat.two_le_of_mem_primesLE hq)))
          field_simp [hqpos]
          ring
    _ ≤ Real.log 4 * (Real.log 4 * (X : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (low_prime_log_weight_sum_bound X)
            (Real.log_nonneg (by norm_num))
    _ = (Real.log 4) ^ 2 * (X : ℝ) := by ring

end Goldbach.Notes.Note0072
