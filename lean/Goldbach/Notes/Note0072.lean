import Mathlib
import Goldbach.UpperTail.KernelAlgebra

set_option maxHeartbeats 0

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
## Analytic estimate for the finite geometric kernel

The following lemmas supply the missing denominator lower bound
for the geometric-progression estimate in Section 3 of Note 0072.
-/

open Goldbach.UpperTail

/--
On the unit interval, the sine is bounded below by twice the
distance to the nearest endpoint. This is the real-variable
inequality needed to control the denominator of the geometric sum.
-/
theorem sin_pi_mul_ge_two_min
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    2 * min t (1 - t) ≤ Real.sin (Real.pi * t) := by
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  by_cases ht : t ≤ 1 / 2
  · have hmin : min t (1 - t) = t :=
      min_eq_left (by linarith)
    rw [hmin]
    have harg0 : 0 ≤ Real.pi * t := by positivity
    have harg1 : Real.pi * t ≤ Real.pi / 2 := by
      have hmul := mul_le_mul_of_nonneg_left ht Real.pi_pos.le
      nlinarith
    have hs := Real.mul_le_sin harg0 harg1
    have hscale : (2 / Real.pi) * (Real.pi * t) = 2 * t := by
      field_simp [hpi]
    linarith
  · have hhalf : 1 / 2 < t := by linarith
    let u : ℝ := 1 - t
    have hu0 : 0 < u := by dsimp [u]; linarith
    have hu1 : u ≤ 1 / 2 := by dsimp [u]; linarith
    have hmin : min t (1 - t) = u := by
      dsimp [u]
      exact min_eq_right (by linarith)
    rw [hmin]
    have harg0 : 0 ≤ Real.pi * u := by positivity
    have harg1 : Real.pi * u ≤ Real.pi / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hu1 Real.pi_pos.le
      nlinarith
    have hs := Real.mul_le_sin harg0 harg1
    have hscale : (2 / Real.pi) * (Real.pi * u) = 2 * u := by
      field_simp [hpi]
    have hsin : Real.sin (Real.pi * t) = Real.sin (Real.pi * u) := by
      calc
        Real.sin (Real.pi * t) =
            Real.sin (Real.pi - Real.pi * t) :=
          (Real.sin_pi_sub (Real.pi * t)).symm
        _ = Real.sin (Real.pi * u) := by
          congr 1
          dsimp [u]
          ring
    rw [hsin]
    linarith

/-- The additive character has unit modulus. -/
theorem additive_character_norm (x : ℝ) : ‖e x‖ = 1 := by
  simp [e, Complex.norm_exp, Complex.mul_re]

/--
The chord from the point e(t) on the unit circle to 1 has length
at least four times the distance of t to the nearest integer,
for 0<t<1.
-/
theorem norm_one_sub_character_lower
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    4 * min t (1 - t) ≤ ‖(1 : ℂ) - e t‖ := by
  have hs := sin_pi_mul_ge_two_min t ht0 ht1
  have hmin : 0 < min t (1 - t) :=
    lt_min ht0 (by linarith)
  have hsin : 0 < Real.sin (Real.pi * t) := by
    have hpos : 0 < 2 * min t (1 - t) := by positivity
    linarith
  have he : e t = Complex.exp (Complex.I * (2 * Real.pi * t)) := by
    unfold e
    congr 1
    ring
  have hchord : ‖e t - 1‖ = 2 * |Real.sin (Real.pi * t)| := by
    calc
      ‖e t - 1‖ =
          ‖Complex.exp (Complex.I * (2 * Real.pi * t)) - 1‖ := by rw [he]
      _ = ‖2 * Real.sin ((2 * Real.pi * t) / 2)‖ :=
        Complex.norm_exp_I_mul_ofReal_sub_one (2 * Real.pi * t)
      _ = 2 * |Real.sin (Real.pi * t)| := by
        rw [norm_eq_abs, abs_mul,
          abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
        congr 1
        congr 1
        ring
  have hnorm : ‖(1 : ℂ) - e t‖ = 2 * |Real.sin (Real.pi * t)| := by
    calc
      ‖(1 : ℂ) - e t‖ = ‖-(e t - 1)‖ := by congr 1 <;> ring
      _ = ‖e t - 1‖ := norm_neg _
      _ = 2 * |Real.sin (Real.pi * t)| := hchord
  calc
    4 * min t (1 - t) ≤ 2 * Real.sin (Real.pi * t) := by nlinarith
    _ = ‖(1 : ℂ) - e t‖ := by
      rw [hnorm, abs_of_nonneg hsin.le]

/--
A complete finite geometric progression with a nonintegral phase
has the standard reciprocal-distance bound. This is the analytic
estimate behind (3.4) in Note 0072; no prime estimate is involved.
-/
set_option maxHeartbeats 1000000 in
theorem diagonal_geometric_kernel_norm_bound
    {L : ℝ} {p q : ℕ}
    (hp : 0 < p) (hq : 0 < q)
    (hL0 : 0 < L)
    (hLlt : L < (p : ℝ) * (q : ℝ)) :
    ‖(∑ h ∈ Finset.range p,
        e (((h : ℝ) * L) / ((p : ℝ) * (q : ℝ))))‖ ≤
      2 / (4 * min (L / ((p : ℝ) * (q : ℝ)))
        (1 - L / ((p : ℝ) * (q : ℝ)))) := by
  let t : ℝ := L / ((p : ℝ) * (q : ℝ))
  have ht0 : 0 < t := by
    dsimp [t]
    positivity
  have ht1 : t < 1 := by
    dsimp [t]
    rw [div_lt_one (by positivity)]
    exact hLlt
  have hgeom := Goldbach.UpperTail.upper_tail_geometric_sum (L := L) hp hq
  have hnormeq :
      ‖(∑ h ∈ Finset.range p,
          e (((h : ℝ) * L) / ((p : ℝ) * (q : ℝ))))‖ *
        ‖(1 : ℂ) - e t‖ =
      ‖(1 : ℂ) - e (L / (q : ℝ))‖ := by
    have hh := congrArg (fun z : ℂ => ‖z‖) hgeom
    simpa [t, norm_mul] using hh
  have hnum : ‖(1 : ℂ) - e (L / (q : ℝ))‖ ≤ 2 := by
    calc
      ‖(1 : ℂ) - e (L / (q : ℝ))‖ ≤
          ‖(1 : ℂ)‖ + ‖e (L / (q : ℝ))‖ := norm_sub_le _ _
      _ = 2 := by norm_num [additive_character_norm]
  have hden := norm_one_sub_character_lower t ht0 ht1
  have hprod :
      ‖(∑ h ∈ Finset.range p,
          e (((h : ℝ) * L) / ((p : ℝ) * (q : ℝ))))‖ *
        (4 * min t (1 - t)) ≤ 2 := by
    calc
      _ ≤ ‖(∑ h ∈ Finset.range p,
            e (((h : ℝ) * L) / ((p : ℝ) * (q : ℝ))))‖ *
          ‖(1 : ℂ) - e t‖ :=
        mul_le_mul_of_nonneg_left hden (norm_nonneg _)
      _ = ‖(1 : ℂ) - e (L / (q : ℝ))‖ := hnormeq
      _ ≤ 2 := hnum
  have hdenpos : 0 < 4 * min t (1 - t) := by
    have hm : 0 < min t (1 - t) := lt_min ht0 (by linarith)
    positivity
  apply (le_div_iff₀ hdenpos).2
  exact hprod

end Goldbach.Notes.Note0072
