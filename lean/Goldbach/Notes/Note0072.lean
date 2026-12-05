import Mathlib
import Goldbach.UpperTail.KernelAlgebra

set_option maxHeartbeats 1000000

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



/-!
## Weighted prime-pair aggregation

The prime sums in Section 4 are controlled by Mathlib's formal
Chebyshev bound. These lemmas isolate the finite prime-summation
estimates needed in the final aggregation.
-/

/-- Chebyshev's explicit upper bound for the logarithmically weighted
prime sum up to a natural-number cutoff. -/
theorem prime_log_weight_sum_le (N : ℕ) :
    (∑ p ∈ Nat.primesLE N, Real.log (p : ℝ)) ≤
      Real.log 4 * (N : ℝ) := by
  rw [← Chebyshev.theta_eq_sum_primesLE_log]
  exact Chebyshev.theta_le_log4_mul_x (x := (N : ℝ)) (by positivity)

/-- The weighted sum over pairs of primes p < q up to N is bounded
by the square of the Chebyshev upper bound. -/
theorem weighted_prime_pair_sum_le_square (N : ℕ) :
    (∑ q ∈ Nat.primesLE N,
      Real.log (q : ℝ) *
        (∑ p ∈ (Nat.primesLE N).filter (fun p => p < q),
          Real.log (p : ℝ))) ≤
      (Real.log 4 * (N : ℝ)) ^ 2 := by
  let P : Finset ℕ := Nat.primesLE N
  let T : ℝ := ∑ p ∈ P, Real.log (p : ℝ)
  have hlog (p : ℕ) (hp : p ∈ P) : 0 ≤ Real.log (p : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast (Nat.one_lt_of_mem_primesLE hp).le
  have hT : T ≤ Real.log 4 * (N : ℝ) := by
    dsimp [T, P]
    exact prime_log_weight_sum_le N
  have hT0 : 0 ≤ T := by
    dsimp [T]
    exact Finset.sum_nonneg (fun p hp => hlog p hp)
  have hbound0 : 0 ≤ Real.log 4 * (N : ℝ) :=
    mul_nonneg (Real.log_nonneg (by norm_num)) (by positivity)
  calc
    (∑ q ∈ P,
      Real.log (q : ℝ) *
        (∑ p ∈ P.filter (fun p => p < q), Real.log (p : ℝ)))
        ≤ ∑ q ∈ P, Real.log (q : ℝ) * T := by
          apply Finset.sum_le_sum
          intro q hq
          apply mul_le_mul_of_nonneg_left
          · exact Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _)
              (by
                intro p hp hnot
                exact hlog p hp)
          · exact hlog q hq
    _ = T * T := by
          rw [← Finset.sum_mul]
    _ ≤ (Real.log 4 * (N : ℝ)) ^ 2 := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hT)
            (add_nonneg hT0 hbound0)]



/-- The reciprocal-weighted prime-pair sum needed for the near-square
range in Section 4 is O(N), with an explicit Chebyshev constant. -/
theorem weighted_prime_pair_reciprocal_sum_le (N : ℕ) :
    (∑ q ∈ Nat.primesLE N,
      Real.log (q : ℝ) *
        ((∑ p ∈ (Nat.primesLE N).filter (fun p => p < q),
          Real.log (p : ℝ)) / (q : ℝ))) ≤
      (Real.log 4) ^ 2 * (N : ℝ) := by
  let P : Finset ℕ := Nat.primesLE N
  calc
    (∑ q ∈ P,
      Real.log (q : ℝ) *
        ((∑ p ∈ P.filter (fun p => p < q),
          Real.log (p : ℝ)) / (q : ℝ)))
        ≤ ∑ q ∈ P, Real.log (q : ℝ) * Real.log 4 := by
          apply Finset.sum_le_sum
          intro q hq
          have hqpos : (0 : ℝ) < (q : ℝ) := by
            exact_mod_cast (Nat.prime_of_mem_primesLE hq).pos
          have hlogq : 0 ≤ Real.log (q : ℝ) := by
            apply Real.log_nonneg
            exact_mod_cast (Nat.one_lt_of_mem_primesLE hq).le
          have hinner :
              (∑ p ∈ P.filter (fun p => p < q), Real.log (p : ℝ)) ≤
                Real.log 4 * (q : ℝ) := by
            calc
              (∑ p ∈ P.filter (fun p => p < q), Real.log (p : ℝ))
                  ≤ ∑ p ∈ Nat.primesLE q, Real.log (p : ℝ) := by
                    apply Finset.sum_le_sum_of_subset_of_nonneg
                    · intro p hp
                      rcases Finset.mem_filter.mp hp with ⟨hpP, hpq⟩
                      exact Nat.mem_primesLE.mpr
                        ⟨Nat.le_of_lt hpq, Nat.prime_of_mem_primesLE hpP⟩
                    · intro p hp hnot
                      apply Real.log_nonneg
                      exact_mod_cast (Nat.one_lt_of_mem_primesLE hp).le
              _ ≤ Real.log 4 * (q : ℝ) := prime_log_weight_sum_le q
          have hinner_div :
              (∑ p ∈ P.filter (fun p => p < q), Real.log (p : ℝ)) /
                  (q : ℝ) ≤ Real.log 4 :=
            (div_le_iff₀ hqpos).2 hinner
          exact mul_le_mul_of_nonneg_left hinner_div hlogq
    _ = (∑ q ∈ P, Real.log (q : ℝ)) * Real.log 4 := by
          rw [← Finset.sum_mul]
    _ ≤ (Real.log 4 * (N : ℝ)) * Real.log 4 := by
          apply mul_le_mul_of_nonneg_right
          · simpa [P] using prime_log_weight_sum_le N
          · exact Real.log_nonneg (by norm_num)
    _ = (Real.log 4) ^ 2 * (N : ℝ) := by ring



/-!
## Average divisor-count estimate

The coefficient bound in Note 0072 reduces to the classical first
moment of the divisor function. We formalize the double count of
positive divisor pairs and then apply Mathlib's harmonic-number
bound.
-/

/-- Every divisor of a positive integer at most B is a positive
integer at most B, and conversely every such divisor is included. -/
theorem divisors_eq_filter_Ioc
    {B a : ℕ} (ha : a ∈ Finset.Ioc 0 B) :
    Nat.divisors a =
      (Finset.Ioc 0 B).filter (fun d => d ∣ a) := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨hdvd, ha0⟩
    have hapos : 0 < a := (Finset.mem_Ioc.mp ha).1
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hapos
    have hdle : d ≤ a := Nat.le_of_dvd hapos hdvd
    exact ⟨⟨hdpos, hdle.trans (Finset.mem_Ioc.mp ha).2⟩, hdvd⟩
  · rintro ⟨⟨hdpos, hdB⟩, hdvd⟩
    exact ⟨hdvd, (Finset.mem_Ioc.mp ha).1.ne'⟩

/-- Double-counting pairs (a,d) with 1 ≤ d ≤ a ≤ B gives
sum_{a≤B} tau(a) = sum_{d≤B} floor(B/d). -/
theorem sum_divisor_counts_eq_floor_sum (B : ℕ) :
    (∑ a ∈ Finset.Ioc 0 B, (Nat.divisors a).card) =
      ∑ d ∈ Finset.Ioc 0 B, B / d := by
  classical
  calc
    (∑ a ∈ Finset.Ioc 0 B, (Nat.divisors a).card)
        = ∑ a ∈ Finset.Ioc 0 B,
            ((Finset.Ioc 0 B).filter (fun d => d ∣ a)).card := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [divisors_eq_filter_Ioc ha]
    _ = ∑ a ∈ Finset.Ioc 0 B,
          ∑ d ∈ Finset.Ioc 0 B, if d ∣ a then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [Finset.card_filter]
    _ = ∑ d ∈ Finset.Ioc 0 B,
          ∑ a ∈ Finset.Ioc 0 B, if d ∣ a then 1 else 0 := by
          rw [Finset.sum_comm]
    _ = ∑ d ∈ Finset.Ioc 0 B,
          ((Finset.Ioc 0 B).filter (fun a => d ∣ a)).card := by
          apply Finset.sum_congr rfl
          intro d hd
          rw [Finset.card_filter]
    _ = ∑ d ∈ Finset.Ioc 0 B, B / d := by
          apply Finset.sum_congr rfl
          intro d hd
          exact Nat.Ioc_filter_dvd_card_eq_div B d

/-- The first moment of the divisor function is at most
B(1 + log B), with the logarithm taken in the real numbers. -/
theorem sum_divisor_counts_le_log (B : ℕ) :
    (∑ a ∈ Finset.Ioc 0 B, ((Nat.divisors a).card : ℝ)) ≤
      (B : ℝ) * (1 + Real.log (B : ℝ)) := by
  have hcount :
      (∑ a ∈ Finset.Ioc 0 B, ((Nat.divisors a).card : ℝ)) =
        ∑ d ∈ Finset.Ioc 0 B, ((B / d : ℕ) : ℝ) := by
    exact_mod_cast sum_divisor_counts_eq_floor_sum B
  have hinterval : Finset.Ioc 0 B = Finset.Icc 1 B := by
    ext d
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  have hharmonic :
      (∑ d ∈ Finset.Ioc 0 B, (1 : ℝ) / (d : ℝ)) ≤
        1 + Real.log (B : ℝ) := by
    simpa [hinterval, harmonic_eq_sum_Icc, Rat.cast_sum,
      Rat.cast_inv, Rat.cast_natCast] using (harmonic_le_one_add_log B)
  calc
    (∑ a ∈ Finset.Ioc 0 B, ((Nat.divisors a).card : ℝ))
        = ∑ d ∈ Finset.Ioc 0 B, ((B / d : ℕ) : ℝ) := hcount
    _ ≤ ∑ d ∈ Finset.Ioc 0 B, (B : ℝ) / (d : ℝ) := by
          apply Finset.sum_le_sum
          intro d hd
          exact Nat.cast_div_le
    _ = (B : ℝ) *
          (∑ d ∈ Finset.Ioc 0 B, (1 : ℝ) / (d : ℝ)) := by
          calc
            (∑ d ∈ Finset.Ioc 0 B, (B : ℝ) / (d : ℝ))
                = ∑ d ∈ Finset.Ioc 0 B,
                    (B : ℝ) * ((1 : ℝ) / (d : ℝ)) := by
                      apply Finset.sum_congr rfl
                      intro d hd
                      field_simp [ne_of_gt (Finset.mem_Ioc.mp hd).1]
                      <;> ring
            _ = (B : ℝ) *
                  (∑ d ∈ Finset.Ioc 0 B, (1 : ℝ) / (d : ℝ)) := by
                    rw [← Finset.mul_sum]
    _ ≤ (B : ℝ) * (1 + Real.log (B : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hharmonic (by positivity)



open scoped ArithmeticFunction.Moebius

/-- The truncated Möbius divisor coefficient from Notes 0066--0072. -/
def cU (U a : ℕ) : ℤ :=
  ∑ d ∈ (Nat.divisors a).filter (fun d => U < d), μ d

/-- The absolute value of the truncated Möbius coefficient is at
most the ordinary divisor count. -/
theorem abs_cU_le_divisor_count (U a : ℕ) :
    |cU U a| ≤ (Nat.divisors a).card := by
  unfold cU
  let S := (Nat.divisors a).filter (fun d => U < d)
  calc
    |∑ d ∈ S, μ d| ≤ ∑ d ∈ S, |μ d| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ S, (1 : ℤ) := by
      apply Finset.sum_le_sum
      intro d hd
      exact ArithmeticFunction.abs_moebius_le_one
    _ = (S.card : ℤ) := by simp [S]
    _ ≤ (Nat.divisors a).card := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)

/-- The truncated Möbius coefficients have the same first-moment
bound as the divisor function. -/
theorem sum_abs_cU_le_log (U B : ℕ) :
    (∑ a ∈ Finset.Ioc 0 B, ((|cU U a| : ℤ) : ℝ)) ≤
      (B : ℝ) * (1 + Real.log (B : ℝ)) := by
  calc
    (∑ a ∈ Finset.Ioc 0 B, ((|cU U a| : ℤ) : ℝ))
        ≤ ∑ a ∈ Finset.Ioc 0 B, ((Nat.divisors a).card : ℝ) := by
          apply Finset.sum_le_sum
          intro a ha
          exact_mod_cast abs_cU_le_divisor_count U a
    _ ≤ (B : ℝ) * (1 + Real.log (B : ℝ)) :=
      sum_divisor_counts_le_log B



/-- Real part of the additive character. -/
theorem e_re (x : ℝ) :
    (Goldbach.UpperTail.e x).re = Real.cos (2 * Real.pi * x) := by
  simpa [Goldbach.UpperTail.e] using
    (Complex.exp_ofReal_mul_I_re (2 * Real.pi * x))

/-- Exact chord length on the unit circle for the additive character. -/
theorem norm_one_sub_e (x : ℝ) :
    ‖(1 : ℂ) - Goldbach.UpperTail.e x‖ =
      2 * |Real.sin (Real.pi * x)| := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    e_re, Goldbach.UpperTail.e_im]
  have harg : 2 * Real.pi * x = 2 * (Real.pi * x) := by ring
  rw [harg]
  have hrad :
      (1 - Real.cos (2 * (Real.pi * x))) ^ 2 +
        (0 - Real.sin (2 * (Real.pi * x))) ^ 2 =
        (2 * Real.sin (Real.pi * x)) ^ 2 := by
    rw [Real.cos_two_mul, Real.sin_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * x)]
  rw [hrad, Real.sqrt_sq_eq_abs]
  simp



/-!
## Finite geometric-kernel magnitude bound

The unit-circle chord is bounded below by the distance of its
frequency from the nearest integer. Combined with the exact finite
geometric identity above, this gives the magnitude estimate used
in both ranges of Section 3 of Research Note 0072.
-/

/-- On one period, the sine of pi times x controls the distance
to the nearest endpoint of the unit interval. -/
theorem twice_min_le_abs_sin_pi_mul
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    2 * min x (1 - x) ≤ |Real.sin (Real.pi * x)| := by
  have hsin_nonneg : 0 ≤ Real.sin (Real.pi * x) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · exact mul_nonneg (le_of_lt Real.pi_pos) (le_of_lt hx0)
    · calc
        Real.pi * x ≤ Real.pi * 1 :=
          mul_le_mul_of_nonneg_left hx1.le (le_of_lt Real.pi_pos)
        _ = Real.pi := by ring
  by_cases hhalf : x ≤ 1 / 2
  · have harg : Real.pi * x ≤ Real.pi / 2 := by
      calc
        Real.pi * x ≤ Real.pi * (1 / 2) :=
          mul_le_mul_of_nonneg_left hhalf (le_of_lt Real.pi_pos)
        _ = Real.pi / 2 := by ring
    have hsin := Real.mul_le_sin
      (mul_nonneg (le_of_lt Real.pi_pos) (le_of_lt hx0)) harg
    have hmin : min x (1 - x) = x := min_eq_left (by linarith)
    rw [hmin, abs_of_nonneg hsin_nonneg]
    have hscale : (2 / Real.pi) * (Real.pi * x) = 2 * x := by
      field_simp [ne_of_gt Real.pi_pos]
    rw [hscale] at hsin
    exact hsin
  · have hhalf' : 1 / 2 < x := lt_of_not_ge hhalf
    let y : ℝ := 1 - x
    have hy0 : 0 < y := by dsimp [y]; linarith
    have hyhalf : y ≤ 1 / 2 := by dsimp [y]; linarith
    have harg : Real.pi * y ≤ Real.pi / 2 := by
      calc
        Real.pi * y ≤ Real.pi * (1 / 2) :=
          mul_le_mul_of_nonneg_left hyhalf (le_of_lt Real.pi_pos)
        _ = Real.pi / 2 := by ring
    have hsinY := Real.mul_le_sin
      (mul_nonneg (le_of_lt Real.pi_pos) (le_of_lt hy0)) harg
    have hsinEq : Real.sin (Real.pi * x) = Real.sin (Real.pi * y) := by
      have hargEq : Real.pi * x = Real.pi - Real.pi * y := by
        dsimp [y]
        ring
      rw [hargEq, Real.sin_pi_sub]
    have hmin : min x (1 - x) = y := by
      dsimp [y]
      exact min_eq_right (by linarith)
    rw [hmin, abs_of_nonneg hsin_nonneg, hsinEq]
    have hscale : (2 / Real.pi) * (Real.pi * y) = 2 * y := by
      field_simp [ne_of_gt Real.pi_pos]
      <;> ring
    rw [hscale] at hsinY
    exact hsinY

/-- The chord from 1 to the additive character is at least four
times the distance of x from the nearest endpoint of [0,1]. -/
theorem norm_one_sub_e_lower
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    4 * min x (1 - x) ≤ ‖(1 : ℂ) - Goldbach.UpperTail.e x‖ := by
  rw [norm_one_sub_e]
  have hsin := twice_min_le_abs_sin_pi_mul hx0 hx1
  nlinarith

/-- The finite geometric character sum is bounded by the reciprocal
of twice the distance of its normalized frequency from the nearest
integer. This is the exact constant form of (3.4) in Note 0072. -/
theorem finite_geometric_character_sum_bound
    {L p q : ℕ}
    (hLpos : 0 < L) (hLlt : L < p * q)
    (hp : 0 < p) (hq : 0 < q) :
    ‖∑ h ∈ Finset.range p,
      Goldbach.UpperTail.e
        (((h : ℝ) * (L : ℝ)) / ((p : ℝ) * (q : ℝ)))‖ ≤
      1 / (2 * min ((L : ℝ) / ((p : ℝ) * (q : ℝ)))
        (1 - (L : ℝ) / ((p : ℝ) * (q : ℝ)))) := by
  let x : ℝ := (L : ℝ) / ((p : ℝ) * (q : ℝ))
  let S : ℂ := ∑ h ∈ Finset.range p,
    Goldbach.UpperTail.e
      (((h : ℝ) * (L : ℝ)) / ((p : ℝ) * (q : ℝ)))
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hden : 0 < (p : ℝ) * (q : ℝ) := mul_pos hpR hqR
  have hLR : 0 < (L : ℝ) := by exact_mod_cast hLpos
  have hLltR : (L : ℝ) < (p : ℝ) * (q : ℝ) := by exact_mod_cast hLlt
  have hx0 : 0 < x := by
    dsimp [x]
    exact div_pos hLR hden
  have hx1 : x < 1 := by
    dsimp [x]
    exact (div_lt_iff₀ hden).2 (by simpa using hLltR)
  have hmin : 0 < min x (1 - x) := lt_min hx0 (sub_pos.mpr hx1)
  have hchord : 4 * min x (1 - x) ≤
      ‖(1 : ℂ) - Goldbach.UpperTail.e x‖ :=
    norm_one_sub_e_lower hx0 hx1
  have hgeom :
      (∑ h ∈ Finset.range p,
        Goldbach.UpperTail.e
          (((h : ℝ) * (L : ℝ)) / ((p : ℝ) * (q : ℝ)))) *
        (1 - Goldbach.UpperTail.e
          ((L : ℝ) / ((p : ℝ) * (q : ℝ)))) =
      1 - Goldbach.UpperTail.e ((L : ℝ) / (q : ℝ)) :=
    Goldbach.UpperTail.upper_tail_geometric_sum hp hq
  have hprod :
      ‖S‖ * ‖(1 : ℂ) - Goldbach.UpperTail.e x‖ =
        ‖(1 : ℂ) -
          Goldbach.UpperTail.e ((L : ℝ) / (q : ℝ))‖ := by
    have h := congrArg (fun z : ℂ => ‖z‖) hgeom
    simpa [S, x, norm_mul] using h
  have hunit :
      ‖Goldbach.UpperTail.e ((L : ℝ) / (q : ℝ))‖ = 1 :=
    Goldbach.UpperTail.e_norm _
  have htop :
      ‖(1 : ℂ) -
        Goldbach.UpperTail.e ((L : ℝ) / (q : ℝ))‖ ≤ 2 := by
    calc
      ‖(1 : ℂ) -
          Goldbach.UpperTail.e ((L : ℝ) / (q : ℝ))‖ ≤
          ‖(1 : ℂ)‖ +
            ‖Goldbach.UpperTail.e ((L : ℝ) / (q : ℝ))‖ :=
        norm_sub_le _ _
      _ = 2 := by norm_num [hunit]
  have hmain : ‖S‖ * (4 * min x (1 - x)) ≤ 2 := by
    calc
      ‖S‖ * (4 * min x (1 - x)) ≤
          ‖S‖ * ‖(1 : ℂ) - Goldbach.UpperTail.e x‖ :=
        mul_le_mul_of_nonneg_left hchord (norm_nonneg _)
      _ = ‖(1 : ℂ) -
          Goldbach.UpperTail.e ((L : ℝ) / (q : ℝ))‖ := hprod
      _ ≤ 2 := htop
  have hdenpos : 0 < 4 * min x (1 - x) := by positivity
  have hbound : ‖S‖ ≤ 2 / (4 * min x (1 - x)) :=
    (le_div_iff₀ hdenpos).2 hmain
  calc
    ‖∑ h ∈ Finset.range p,
      Goldbach.UpperTail.e
        (((h : ℝ) * (L : ℝ)) / ((p : ℝ) * (q : ℝ)))‖
        = ‖S‖ := by rfl
    _ ≤ 2 / (4 * min x (1 - x)) := hbound
    _ = 1 / (2 * min x (1 - x)) := by
      field_simp [ne_of_gt hmin]
      <;> ring



/-!
## Reciprocal-residue converse

The following CRT lemma isolates the exact arithmetic implication
used in Section 2: two modular cofactor conditions, together with
the short-product bound, force the integer equation.
-/

/-- If the two cofactor products have the prescribed residues modulo
the opposite primes, and their sum and the target lie below the
product modulus, then the cofactor equation is exact. -/
theorem reciprocal_residue_representation
    {n B p q a b : ℕ}
    (hcop : Nat.Coprime p q)
    (ha : a ≤ B) (hb : b ≤ B)
    (hshort : B * (p + q) < p * q)
    (hn : n < p * q)
    (ha_res : a * p % q = n % q)
    (hb_res : b * q % p = n % p) :
    a * p + b * q = n := by
  have hap : a * p ≤ B * p := Nat.mul_le_mul_right p ha
  have hbq : b * q ≤ B * q := Nat.mul_le_mul_right q hb
  have hsum : a * p + b * q ≤ B * (p + q) := by
    calc
      a * p + b * q ≤ B * p + B * q :=
        Nat.add_le_add hap hbq
      _ = B * (p + q) := by rw [Nat.mul_add]
  have hsumlt : a * p + b * q < p * q := lt_of_le_of_lt hsum hshort
  have hmodp : a * p + b * q ≡ n [MOD p] := by
    change (a * p + b * q) % p = n % p
    simp [Nat.add_mod, hb_res]
  have hmodq : a * p + b * q ≡ n [MOD q] := by
    change (a * p + b * q) % q = n % q
    simp [Nat.add_mod, ha_res]
  have hmodpq : a * p + b * q ≡ n [MOD p * q] := by
    simpa [Nat.Coprime.lcm_eq_mul hcop] using Nat.mod_lcm hmodp hmodq
  change (a * p + b * q) % (p * q) = n % (p * q) at hmodpq
  rw [Nat.mod_eq_of_lt hsumlt, Nat.mod_eq_of_lt hn] at hmodpq
  exact hmodpq


/-!
## Canonical reciprocal residues

The residues are now constructed as the least nonnegative representatives
of the modular inverses.  This removes the need to assume the two
congruences abstractly when applying the CRT converse.
-/

/-- The least nonnegative representative of n times the inverse of p
modulo q. -/
noncomputable def reciprocalResidue (n p q : ℕ) : ℕ :=
  ((n : ZMod q) * (p : ZMod q)⁻¹).val

/-- The canonical reciprocal residue is strictly below a positive
modulus, hence is the least nonnegative representative. -/
theorem reciprocal_residue_lt
    {n p q : ℕ} (hq : 0 < q) :
    reciprocalResidue n p q < q := by
  letI : NeZero q := ⟨Nat.ne_of_gt hq⟩
  exact ZMod.val_lt _

/-- Multiplication by p recovers n modulo q whenever p and q are
coprime. -/
theorem reciprocal_residue_mul_mod
    (n p q : ℕ) (hq : q ≠ 0) (hcop : Nat.Coprime p q) :
    reciprocalResidue n p q * p ≡ n [MOD q] := by
  letI : NeZero q := ⟨hq⟩
  have hpunit : IsUnit (p : ZMod q) :=
    (ZMod.isUnit_iff_coprime p q).2 hcop
  apply (ZMod.natCast_eq_natCast_iff
    (reciprocalResidue n p q * p) n q).1
  change ((reciprocalResidue n p q * p : ℕ) : ZMod q) = (n : ZMod q)
  rw [Nat.cast_mul]
  unfold reciprocalResidue
  rw [ZMod.natCast_zmod_val]
  calc
    (n : ZMod q) * (p : ZMod q)⁻¹ * (p : ZMod q)
        = (n : ZMod q) * ((p : ZMod q)⁻¹ * (p : ZMod q)) := by ring
    _ = n := by
      rw [ZMod.inv_mul_of_unit (p : ZMod q) hpunit]
      simp

/-- The two canonical reciprocal residues give the exact cofactor
representation whenever their cofactor sum is shorter than pq. -/
theorem reciprocal_residues_give_representation
    {n B p q : ℕ}
    (hcop : Nat.Coprime p q)
    (hp : p ≠ 0) (hq : q ≠ 0)
    (ha : reciprocalResidue n p q ≤ B)
    (hb : reciprocalResidue n q p ≤ B)
    (hshort : B * (p + q) < p * q)
    (hn : n < p * q) :
    reciprocalResidue n p q * p + reciprocalResidue n q p * q = n := by
  apply reciprocal_residue_representation hcop ha hb hshort hn
  · exact reciprocal_residue_mul_mod n p q hq hcop
  · exact reciprocal_residue_mul_mod n q p hp hcop.symm


/-!
## The reciprocal contribution in the low-prime range

We now define the supported cofactor weight and the actual reciprocal
pair contribution.  The short-cofactor contradiction proves its
vanishing directly from the canonical residues.
-/

/-- The supported cofactor function from Notes 0066--0072. -/
def supportedCofactorWeight (U B₁ B₂ a : ℕ) : ℤ :=
  if B₁ < a ∧ a ≤ B₂ then cU U a else 0

/-- The product of the two supported reciprocal cofactor weights. -/
noncomputable def reciprocalPairContribution
    (U B₁ B₂ n p q : ℕ) : ℂ :=
  (supportedCofactorWeight U B₁ B₂ (reciprocalResidue n p q) : ℂ) *
    (supportedCofactorWeight U B₁ B₂ (reciprocalResidue n q p) : ℂ)

/-- If the entire short-cofactor range lies below n, the reciprocal
pair contribution vanishes.  This is the formal low-range statement
F_{p,q}=0 from Section 2 of Note 0072. -/
theorem low_range_reciprocal_pair_vanishes
    (U B₁ B₂ n p q : ℕ)
    (hcop : Nat.Coprime p q)
    (hp : p ≠ 0) (hq : q ≠ 0)
    (hn : n < p * q)
    (hlow : B₂ * (p + q) < n) :
    reciprocalPairContribution U B₁ B₂ n p q = 0 := by
  by_cases ha : B₁ < reciprocalResidue n p q ∧
      reciprocalResidue n p q ≤ B₂
  · by_cases hb : B₁ < reciprocalResidue n q p ∧
        reciprocalResidue n q p ≤ B₂
    · have hrep : reciprocalResidue n p q * p +
          reciprocalResidue n q p * q = n :=
        reciprocal_residues_give_representation hcop hp hq
          ha.2 hb.2 (lt_trans hlow hn) hn
      have hcontra := no_short_cofactor_representation
        hlow ha.2 hb.2
      exact False.elim (hcontra hrep)
    · simp [reciprocalPairContribution, supportedCofactorWeight, ha, hb]
  · simp [reciprocalPairContribution, supportedCofactorWeight, ha]


/-!
## Fourier coefficients and the diagonal

The following definitions use the exact finite support from Note 0067.
The next lemma records the crossed phase which turns the equal-frequency
diagonal into the geometric kernel of Section 3.
-/

/-- The normalized finite Fourier coefficient of the supported
cofactor function at modulus r and frequency h. -/
noncomputable def lowPrimeFourierCoefficient
    (U B₁ B₂ r h : ℕ) : ℂ :=
  (1 / (r : ℂ)) *
    ∑ a ∈ Finset.Ioc B₁ B₂,
      (cU U a : ℂ) *
        Goldbach.UpperTail.e (-((h : ℝ) * (a : ℝ) / (r : ℝ)))

/-- The equal-frequency Fourier diagonal for p<q. -/
noncomputable def lowPrimeDiagonal
    (U B₁ B₂ n p q : ℕ) : ℂ :=
  ∑ h ∈ Finset.range p,
    lowPrimeFourierCoefficient U B₁ B₂ q h *
      lowPrimeFourierCoefficient U B₁ B₂ p h *
        Goldbach.UpperTail.e
          (((n : ℝ) * (h : ℝ)) / ((p : ℝ) * (q : ℝ)))

/-- The L1 mass of the truncated Möbius coefficient on the actual
cofactor support is bounded by the full divisor first moment. -/
theorem sum_abs_cU_on_support_le_log (U B₁ B₂ : ℕ) :
    (∑ a ∈ Finset.Ioc B₁ B₂,
      ((|cU U a| : ℤ) : ℝ)) ≤
        (B₂ : ℝ) * (1 + Real.log (B₂ : ℝ)) := by
  calc
    (∑ a ∈ Finset.Ioc B₁ B₂,
      ((|cU U a| : ℤ) : ℝ))
        ≤ ∑ a ∈ Finset.Ioc 0 B₂,
            ((|cU U a| : ℤ) : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro a ha
            rcases Finset.mem_Ioc.mp ha with ⟨ha₁, ha₂⟩
            exact Finset.mem_Ioc.mpr ⟨by omega, ha₂⟩
          · intro a ha hnot
            positivity
    _ ≤ (B₂ : ℝ) * (1 + Real.log (B₂ : ℝ)) :=
      sum_abs_cU_le_log U B₂

/-- Exact crossed phase identity: the two Fourier factors and the
reciprocal diagonal phase combine to the numerator n-aq-bp. -/
theorem low_prime_diagonal_phase_identity
    {n p q a b h : ℕ}
    (hp : p ≠ 0) (hq : q ≠ 0)
    (hcutoff : a * q + b * p ≤ n) :
    Goldbach.UpperTail.e (-((h : ℝ) * (a : ℝ) / (p : ℝ))) *
      Goldbach.UpperTail.e (-((h : ℝ) * (b : ℝ) / (q : ℝ))) *
      Goldbach.UpperTail.e
        (((n : ℝ) * (h : ℝ)) / ((p : ℝ) * (q : ℝ))) =
      Goldbach.UpperTail.e
        (((h : ℝ) * ((n - (a * q + b * p) : ℕ) : ℝ)) /
          ((p : ℝ) * (q : ℝ))) := by
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have hcast_sub :
      ((n - (a * q + b * p) : ℕ) : ℝ) =
        (n : ℝ) - (a : ℝ) * (q : ℝ) - (b : ℝ) * (p : ℝ) := by
    rw [Nat.cast_sub hcutoff]
    push_cast
    ring
  have harg :
      -((h : ℝ) * (a : ℝ) / (p : ℝ)) -
        ((h : ℝ) * (b : ℝ) / (q : ℝ)) +
        ((n : ℝ) * (h : ℝ)) / ((p : ℝ) * (q : ℝ)) =
      ((h : ℝ) * ((n - (a * q + b * p) : ℕ) : ℝ)) /
        ((p : ℝ) * (q : ℝ)) := by
    rw [hcast_sub]
    field_simp [hpR, hqR]
    <;> ring_nf
  calc
    Goldbach.UpperTail.e (-((h : ℝ) * (a : ℝ) / (p : ℝ))) *
        Goldbach.UpperTail.e (-((h : ℝ) * (b : ℝ) / (q : ℝ))) *
        Goldbach.UpperTail.e
          (((n : ℝ) * (h : ℝ)) / ((p : ℝ) * (q : ℝ)))
      = Goldbach.UpperTail.e
          (-((h : ℝ) * (a : ℝ) / (p : ℝ)) -
            ((h : ℝ) * (b : ℝ) / (q : ℝ)) +
            ((n : ℝ) * (h : ℝ)) / ((p : ℝ) * (q : ℝ))) := by
          rw [← Goldbach.UpperTail.e_add, ← Goldbach.UpperTail.e_add]
          congr 1
    _ = Goldbach.UpperTail.e
          (((h : ℝ) * ((n - (a * q + b * p) : ℕ) : ℝ)) /
            ((p : ℝ) * (q : ℝ))) := by rw [harg]


/-!
## Exact geometric expansion of the diagonal

The single-frequency product is expanded into a double cofactor sum.
The finite sums are then interchanged to obtain the exact geometric
kernel formula of Section 3.
-/

/-- One equal-frequency product of Fourier coefficients is exactly
the double cofactor sum with numerator n-aq-bp. -/
theorem low_prime_diagonal_frequency_expansion
    (U B₁ B₂ n p q h : ℕ)
    (hp : p ≠ 0) (hq : q ≠ 0)
    (hlow : B₂ * (p + q) < n) :
    lowPrimeFourierCoefficient U B₁ B₂ q h *
      lowPrimeFourierCoefficient U B₁ B₂ p h *
        Goldbach.UpperTail.e
          (((n : ℝ) * (h : ℝ)) / ((p : ℝ) * (q : ℝ))) =
      (1 / ((p : ℂ) * (q : ℂ))) *
        (∑ a ∈ Finset.Ioc B₁ B₂,
          ∑ b ∈ Finset.Ioc B₁ B₂,
            (cU U a : ℂ) * (cU U b : ℂ) *
              Goldbach.UpperTail.e
                (((h : ℝ) *
                  ((n - (a * q + b * p) : ℕ) : ℝ)) /
                  ((p : ℝ) * (q : ℝ)))) := by
  let S : Finset ℕ := Finset.Ioc B₁ B₂
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  have hscalar :
      (1 / (q : ℂ)) * (1 / (p : ℂ)) =
        1 / ((p : ℂ) * (q : ℂ)) := by
    field_simp [hpC, hqC]
    <;> ring
  have hdouble :
      (∑ b ∈ S,
        (cU U b : ℂ) *
          Goldbach.UpperTail.e (-((h : ℝ) * (b : ℝ) / (q : ℝ)))) *
      (∑ a ∈ S,
        (cU U a : ℂ) *
          Goldbach.UpperTail.e (-((h : ℝ) * (a : ℝ) / (p : ℝ)))) *
      Goldbach.UpperTail.e
        (((n : ℝ) * (h : ℝ)) / ((p : ℝ) * (q : ℝ))) =
      ∑ a ∈ S, ∑ b ∈ S,
        (cU U a : ℂ) * (cU U b : ℂ) *
          Goldbach.UpperTail.e
            (((h : ℝ) *
              ((n - (a * q + b * p) : ℕ) : ℝ)) /
              ((p : ℝ) * (q : ℝ))) := by
    calc
      _ = ∑ b ∈ S, ∑ a ∈ S,
          (((cU U b : ℂ) *
              Goldbach.UpperTail.e
                (-((h : ℝ) * (b : ℝ) / (q : ℝ)))) *
            ((cU U a : ℂ) *
              Goldbach.UpperTail.e
                (-((h : ℝ) * (a : ℝ) / (p : ℝ)))) *
            Goldbach.UpperTail.e
              (((n : ℝ) * (h : ℝ)) / ((p : ℝ) * (q : ℝ))) := by
        rw [Finset.sum_mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro b hb
        rw [Finset.sum_mul]
      _ = ∑ a ∈ S, ∑ b ∈ S,
          (((cU U b : ℂ) *
              Goldbach.UpperTail.e
                (-((h : ℝ) * (b : ℝ) / (q : ℝ)))) *
            ((cU U a : ℂ) *
              Goldbach.UpperTail.e
                (-((h : ℝ) * (a : ℝ) / (p : ℝ)))) *
            Goldbach.UpperTail.e
              (((n : ℝ) * (h : ℝ)) / ((p : ℝ) * (q : ℝ))) := by
        rw [Finset.sum_comm]
      _ = ∑ a ∈ S, ∑ b ∈ S,
          (cU U a : ℂ) * (cU U b : ℂ) *
            Goldbach.UpperTail.e
              (((h : ℝ) *
                ((n - (a * q + b * p) : ℕ) : ℝ)) /
                ((p : ℝ) * (q : ℝ))) := by
        apply Finset.sum_congr rfl
        intro a ha
        apply Finset.sum_congr rfl
        intro b hb
        have haB : a ≤ B₂ := (Finset.mem_Ioc.mp ha).2
        have hbB : b ≤ B₂ := (Finset.mem_Ioc.mp hb).2
        have haq : a * q ≤ B₂ * q :=
          Nat.mul_le_mul_right q haB
        have hbp : b * p ≤ B₂ * p :=
          Nat.mul_le_mul_right p hbB
        have hsum : a * q + b * p ≤ B₂ * q + B₂ * p :=
          Nat.add_le_add haq hbp
        have hfactor : B₂ * q + B₂ * p = B₂ * (p + q) := by
          rw [Nat.mul_add]
          omega
        have hcut : a * q + b * p ≤ n := by
          calc
            a * q + b * p ≤ B₂ * q + B₂ * p := hsum
            _ = B₂ * (p + q) := hfactor
            _ ≤ n := hlow.le
        calc
          ((cU U b : ℂ) *
              Goldbach.UpperTail.e
                (-((h : ℝ) * (b : ℝ) / (q : ℝ)))) *
            ((cU U a : ℂ) *
              Goldbach.UpperTail.e
                (-((h : ℝ) * (a : ℝ) / (p : ℝ)))) *
            Goldbach.UpperTail.e
              (((n : ℝ) * (h : ℝ)) / ((p : ℝ) * (q : ℝ)))
              =
            ((cU U a : ℂ) * (cU U b : ℂ)) *
              (Goldbach.UpperTail.e
                  (-((h : ℝ) * (a : ℝ) / (p : ℝ))) *
                Goldbach.UpperTail.e
                  (-((h : ℝ) * (b : ℝ) / (q : ℝ))) *
                Goldbach.UpperTail.e
                  (((n : ℝ) * (h : ℝ)) / ((p : ℝ) * (q : ℝ))) := by
                    ring
          _ = (cU U a : ℂ) * (cU U b : ℂ) *
                Goldbach.UpperTail.e
                  (((h : ℝ) *
                    ((n - (a * q + b * p) : ℕ) : ℝ)) /
                    ((p : ℝ) * (q : ℝ))) := by
                rw [low_prime_diagonal_phase_identity hp hq hcut]
  calc
    lowPrimeFourierCoefficient U B₁ B₂ q h *
        lowPrimeFourierCoefficient U B₁ B₂ p h *
        Goldbach.UpperTail.e
          (((n : ℝ) * (h : ℝ)) / ((p : ℝ) * (q : ℝ)))
      = ((1 / (q : ℂ)) * (1 / (p : ℂ))) *
          ((∑ b ∈ S,
              (cU U b : ℂ) *
                Goldbach.UpperTail.e
                  (-((h : ℝ) * (b : ℝ) / (q : ℝ)))) *
            (∑ a ∈ S,
              (cU U a : ℂ) *
                Goldbach.UpperTail.e
                  (-((h : ℝ) * (a : ℝ) / (p : ℝ)))) *
            Goldbach.UpperTail.e
              (((n : ℝ) * (h : ℝ)) / ((p : ℝ) * (q : ℝ))) := by
            dsimp [lowPrimeFourierCoefficient, S]
            ring
    _ = (1 / ((p : ℂ) * (q : ℂ))) *
          (∑ a ∈ S, ∑ b ∈ S,
            (cU U a : ℂ) * (cU U b : ℂ) *
              Goldbach.UpperTail.e
                (((h : ℝ) *
                  ((n - (a * q + b * p) : ℕ) : ℝ)) /
                  ((p : ℝ) * (q : ℝ)))) := by
            rw [hscalar, hdouble]

/-- The complete equal-frequency diagonal is the double cofactor
sum of finite geometric kernels stated in equation (3.1) of Note 0072. -/
theorem low_prime_diagonal_geometric_expansion
    (U B₁ B₂ n p q : ℕ)
    (hp : p ≠ 0) (hq : q ≠ 0)
    (hlow : B₂ * (p + q) < n) :
    lowPrimeDiagonal U B₁ B₂ n p q =
      (1 / ((p : ℂ) * (q : ℂ))) *
        ∑ a ∈ Finset.Ioc B₁ B₂,
          ∑ b ∈ Finset.Ioc B₁ B₂,
            (cU U a : ℂ) * (cU U b : ℂ) *
              (∑ h ∈ Finset.range p,
                Goldbach.UpperTail.e
                  (((h : ℝ) *
                    ((n - (a * q + b * p) : ℕ) : ℝ)) /
                    ((p : ℝ) * (q : ℝ)))) := by
  unfold lowPrimeDiagonal
  calc
    (∑ h ∈ Finset.range p,
      lowPrimeFourierCoefficient U B₁ B₂ q h *
        lowPrimeFourierCoefficient U B₁ B₂ p h *
          Goldbach.UpperTail.e
            (((n : ℝ) * (h : ℝ)) / ((p : ℝ) * (q : ℝ))))
      = ∑ h ∈ Finset.range p,
          (1 / ((p : ℂ) * (q : ℂ))) *
            (∑ a ∈ Finset.Ioc B₁ B₂,
              ∑ b ∈ Finset.Ioc B₁ B₂,
                (cU U a : ℂ) * (cU U b : ℂ) *
                  Goldbach.UpperTail.e
                    (((h : ℝ) *
                      ((n - (a * q + b * p) : ℕ) : ℝ)) /
                      ((p : ℝ) * (q : ℝ)))) := by
          apply Finset.sum_congr rfl
          intro h hh
          exact low_prime_diagonal_frequency_expansion
            U B₁ B₂ n p q h hp hq hlow
    _ = (1 / ((p : ℂ) * (q : ℂ))) *
          ∑ h ∈ Finset.range p,
            ∑ a ∈ Finset.Ioc B₁ B₂,
              ∑ b ∈ Finset.Ioc B₁ B₂,
                (cU U a : ℂ) * (cU U b : ℂ) *
                  Goldbach.UpperTail.e
                    (((h : ℝ) *
                      ((n - (a * q + b * p) : ℕ) : ℝ)) /
                      ((p : ℝ) * (q : ℝ))) := by
            rw [← Finset.mul_sum]
    _ = (1 / ((p : ℂ) * (q : ℂ))) *
          ∑ a ∈ Finset.Ioc B₁ B₂,
            ∑ b ∈ Finset.Ioc B₁ B₂,
              (cU U a : ℂ) * (cU U b : ℂ) *
                (∑ h ∈ Finset.range p,
                  Goldbach.UpperTail.e
                    (((h : ℝ) *
                      ((n - (a * q + b * p) : ℕ) : ℝ)) /
                      ((p : ℝ) * (q : ℝ)))) := by
            congr 1
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro a ha
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro b hb
            rw [← Finset.mul_sum]

end Goldbach.Notes.Note0072
