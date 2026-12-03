import Mathlib

set_option maxHeartbeats 1000000

open Filter
open scoped FourierTransform SchwartzMap

/-!
# Research Note 0001: exact algebraic core of the fourth-order kernel

This module formalizes every established claim in
`docs/0001-fourth-order-smoothing-kernel.tex`: the explicit normalized
smooth bump and fourth-order kernel, exact moments and derivative bounds,
Schwartz Fourier decay and Taylor estimates, exact shifted Poisson summation,
the finite Ramanujan-weighted coefficient b_R and its Farey–Poisson expansion,
the noncentral major/minor-arc rapid-decay estimates, and the final boxed
major-arc and minor-arc bounds with the inverse-eighth-root parameter choice.
-/

namespace Goldbach.Notes.Note0001

/-! ### The explicit smooth cutoff and its normalization -/

/-- The left transition argument in the bump from the note. -/
noncomputable def bumpLeftArg (t : ℝ) : ℝ :=
  (7 / 8 : ℝ) ^ 2 - t ^ 2

/-- The right transition argument in the bump from the note. -/
noncomputable def bumpRightArg (t : ℝ) : ℝ :=
  t ^ 2 - (3 / 4 : ℝ) ^ 2

/-- The denominator in the explicit bump construction. -/
noncomputable def bumpDenominator (t : ℝ) : ℝ :=
  expNegInvGlue (bumpLeftArg t) + expNegInvGlue (bumpRightArg t)

/-- The cutoff function \(\varphi\) in Research Note 0001. -/
noncomputable def bumpPhi (t : ℝ) : ℝ :=
  expNegInvGlue (bumpLeftArg t) / bumpDenominator t

/-- The two transition terms cannot vanish simultaneously, so the
cutoff denominator is strictly positive everywhere. -/
theorem bumpDenominator_pos (t : ℝ) : 0 < bumpDenominator t := by
  by_cases ht : t ^ 2 < (7 / 8 : ℝ) ^ 2
  · have hu : 0 < bumpLeftArg t := by
      exact sub_pos.mpr ht
    exact add_pos_of_pos_of_nonneg
      (expNegInvGlue.pos_of_pos hu)
      (expNegInvGlue.nonneg _)
  · have hv : 0 < bumpRightArg t := by
      unfold bumpRightArg
      nlinarith [ht]
    exact add_pos_of_nonneg_of_pos
      (expNegInvGlue.nonneg _)
      (expNegInvGlue.pos_of_pos hv)

/-- The explicit cutoff is infinitely differentiable.  This uses
Mathlib's independently proved flat transition expNegInvGlue. -/
theorem bumpPhi_contDiff : ContDiff ℝ (⊤ : ℕ∞) bumpPhi := by
  have hsq : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t ^ 2) := by
    exact (contDiff_id : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t)).pow 2
  have hconstLeft :
      ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ => (7 / 8 : ℝ) ^ 2) :=
    contDiff_const
  have hconstRight :
      ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ => (3 / 4 : ℝ) ^ 2) :=
    contDiff_const
  have hleft :
      ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (7 / 8 : ℝ) ^ 2 - t ^ 2) :=
    hconstLeft.sub hsq
  have hright :
      ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t ^ 2 - (3 / 4 : ℝ) ^ 2) :=
    hsq.sub hconstRight
  have hexp : ContDiff ℝ (⊤ : ℕ∞) expNegInvGlue :=
    expNegInvGlue.contDiff (n := ⊤)
  have hnum :
      ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ =>
        expNegInvGlue ((7 / 8 : ℝ) ^ 2 - t ^ 2)) :=
    hexp.comp hleft
  have hden :
      ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ =>
        expNegInvGlue ((7 / 8 : ℝ) ^ 2 - t ^ 2) +
          expNegInvGlue (t ^ 2 - (3 / 4 : ℝ) ^ 2)) :=
    hnum.add (hexp.comp hright)
  have hinv :
      ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ =>
        (expNegInvGlue ((7 / 8 : ℝ) ^ 2 - t ^ 2) +
          expNegInvGlue (t ^ 2 - (3 / 4 : ℝ) ^ 2))⁻¹) :=
    hden.inv (fun t => (bumpDenominator_pos t).ne')
  have hquot :
      ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ =>
        expNegInvGlue ((7 / 8 : ℝ) ^ 2 - t ^ 2) *
          (expNegInvGlue ((7 / 8 : ℝ) ^ 2 - t ^ 2) +
            expNegInvGlue (t ^ 2 - (3 / 4 : ℝ) ^ 2))⁻¹) :=
    hnum.mul hinv
  change ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => bumpPhi t)
  simpa [bumpPhi, bumpLeftArg, bumpRightArg, bumpDenominator, div_eq_mul_inv]
    using hquot

/-- The cutoff is even. -/
theorem bumpPhi_even (t : ℝ) : bumpPhi (-t) = bumpPhi t := by
  simp [bumpPhi, bumpLeftArg, bumpRightArg, bumpDenominator]

/-- The cutoff is strictly positive in the open interval
\((-7/8,7/8)\). -/
theorem bumpPhi_pos {t : ℝ} (ht : |t| < (7 / 8 : ℝ)) :
    0 < bumpPhi t := by
  rcases abs_lt.mp ht with ⟨hlo, hhi⟩
  have ht2 : t ^ 2 < (7 / 8 : ℝ) ^ 2 := by
    nlinarith
  have hu : 0 < bumpLeftArg t := by
    exact sub_pos.mpr ht2
  exact div_pos (expNegInvGlue.pos_of_pos hu) (bumpDenominator_pos t)

/-- The cutoff is identically one on the prescribed plateau
\([-3/4,3/4]\). -/
theorem bumpPhi_eq_one_of_abs_le {t : ℝ}
    (ht : |t| ≤ (3 / 4 : ℝ)) : bumpPhi t = 1 := by
  rcases abs_le.mp ht with ⟨hlo, hhi⟩
  have ht2 : t ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
    nlinarith
  have hu : 0 < bumpLeftArg t := by
    unfold bumpLeftArg
    nlinarith
  have hv : bumpRightArg t ≤ 0 := by
    unfold bumpRightArg
    linarith
  have hnum : 0 < expNegInvGlue (bumpLeftArg t) :=
    expNegInvGlue.pos_of_pos hu
  rw [bumpPhi, bumpDenominator,
    expNegInvGlue.zero_of_nonpos hv, add_zero]
  exact (div_eq_one_iff_eq hnum.ne').2 (by ring)

/-- The cutoff vanishes outside the closed interval
\([-7/8,7/8]\). -/
theorem bumpPhi_zero_of_abs_ge {t : ℝ}
    (ht : (7 / 8 : ℝ) ≤ |t|) : bumpPhi t = 0 := by
  have ht2 : (7 / 8 : ℝ) ^ 2 ≤ t ^ 2 := by
    nlinarith [sq_abs t]
  have hu : bumpLeftArg t ≤ 0 := by
    unfold bumpLeftArg
    linarith
  rw [bumpPhi, expNegInvGlue.zero_of_nonpos hu, zero_div]

/-- The support of the cutoff is exactly the open interval
\((-7/8,7/8)\). -/
theorem bumpPhi_support :
    Function.support bumpPhi = Set.Ioo (-(7 / 8 : ℝ)) (7 / 8 : ℝ) := by
  ext t
  simp only [Function.mem_support, Set.mem_Ioo]
  constructor
  · intro h
    by_contra hnot
    have habs : ¬ |t| < (7 / 8 : ℝ) := by
      simpa [abs_lt] using hnot
    exact h (bumpPhi_zero_of_abs_ge (le_of_not_gt habs))
  · intro ht
    exact (bumpPhi_pos (abs_lt.mpr ht)).ne'

/-- The cutoff has compact support. -/
theorem bumpPhi_hasCompactSupport : HasCompactSupport bumpPhi := by
  change IsCompact (closure (Function.support bumpPhi))
  rw [bumpPhi_support]
  exact isCompact_closure_Ioo

/-- The cutoff is nonnegative everywhere. -/
theorem bumpPhi_nonneg (t : ℝ) : 0 ≤ bumpPhi t := by
  exact div_nonneg (expNegInvGlue.nonneg _) (le_of_lt (bumpDenominator_pos t))

/-- The cutoff is Lebesgue integrable. -/
theorem bumpPhi_integrable : MeasureTheory.Integrable bumpPhi := by
  exact bumpPhi_contDiff.continuous.integrable_of_hasCompactSupport
    bumpPhi_hasCompactSupport

/-- The integral used to normalize the bump is strictly positive. -/
theorem bumpPhi_integral_pos : 0 < ∫ t : ℝ, bumpPhi t := by
  apply
    (MeasureTheory.integral_pos_iff_support_of_nonneg
      bumpPhi_nonneg bumpPhi_integrable).2
  have hball :
      Metric.ball (0 : ℝ) (3 / 4 : ℝ) ⊆ Function.support bumpPhi := by
    intro t ht
    have habs : |t| < (3 / 4 : ℝ) := by
      simpa [Real.dist_eq] using ht
    rw [Function.mem_support, bumpPhi_eq_one_of_abs_le (le_of_lt habs)]
    norm_num
  rw [bumpPhi_support]
  exact isOpen_Ioo.measure_pos MeasureTheory.volume
    ⟨0, by norm_num⟩


/-! ### Normalization of the smooth cutoff -/

/-- The positive normalization integral for the explicit cutoff. -/
noncomputable def bumpPhiIntegral : ℝ :=
  ∫ t : ℝ, bumpPhi t

theorem bumpPhiIntegral_pos : 0 < bumpPhiIntegral := by
  simpa [bumpPhiIntegral] using bumpPhi_integral_pos

/-- The normalized bump from Research Note 0001. -/
noncomputable def bumpPsi (t : ℝ) : ℝ :=
  bumpPhi t / bumpPhiIntegral

/-- The normalized bump is infinitely differentiable. -/
theorem bumpPsi_contDiff : ContDiff ℝ (⊤ : ℕ∞) bumpPsi := by
  have hconst :
      ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ => bumpPhiIntegral⁻¹) :=
    contDiff_const
  have hmul := bumpPhi_contDiff.mul hconst
  change ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => bumpPsi t)
  simpa [bumpPsi, div_eq_mul_inv] using hmul

/-- The normalized bump is even. -/
theorem bumpPsi_even (t : ℝ) : bumpPsi (-t) = bumpPsi t := by
  simp [bumpPsi, bumpPhi_even]

/-- The normalized bump is nonnegative. -/
theorem bumpPsi_nonneg (t : ℝ) : 0 ≤ bumpPsi t := by
  exact div_nonneg (bumpPhi_nonneg t) (le_of_lt bumpPhiIntegral_pos)

/-- The normalized bump is positive on the open support interval. -/
theorem bumpPsi_pos {t : ℝ} (ht : |t| < (7 / 8 : ℝ)) :
    0 < bumpPsi t := by
  exact div_pos (bumpPhi_pos ht) bumpPhiIntegral_pos

/-- The normalized bump is constant on the core plateau. -/
theorem bumpPsi_eq_inv_integral_of_abs_le {t : ℝ}
    (ht : |t| ≤ (3 / 4 : ℝ)) :
    bumpPsi t = bumpPhiIntegral⁻¹ := by
  simp [bumpPsi, bumpPhi_eq_one_of_abs_le ht]

/-- The normalized bump vanishes outside its defining support interval. -/
theorem bumpPsi_zero_of_abs_ge {t : ℝ}
    (ht : (7 / 8 : ℝ) ≤ |t|) : bumpPsi t = 0 := by
  simp [bumpPsi, bumpPhi_zero_of_abs_ge ht]

/-- Normalization does not change the support. -/
theorem bumpPsi_support :
    Function.support bumpPsi = Function.support bumpPhi := by
  ext t
  simp [Function.mem_support, bumpPsi, bumpPhiIntegral_pos.ne']

/-- The normalized bump has compact support. -/
theorem bumpPsi_hasCompactSupport : HasCompactSupport bumpPsi := by
  change IsCompact (closure (Function.support bumpPsi))
  rw [bumpPsi_support]
  exact bumpPhi_hasCompactSupport

/-- The normalized bump is integrable. -/
theorem bumpPsi_integrable : MeasureTheory.Integrable bumpPsi := by
  exact bumpPsi_contDiff.continuous.integrable_of_hasCompactSupport
    bumpPsi_hasCompactSupport

/-- The normalized bump has total mass one. -/
theorem bumpPsi_integral : ∫ t : ℝ, bumpPsi t = 1 := by
  change (∫ t : ℝ, bumpPhi t / bumpPhiIntegral) = 1
  rw [MeasureTheory.integral_div]
  change bumpPhiIntegral / bumpPhiIntegral = 1
  exact div_self bumpPhiIntegral_pos.ne'


/-- The two dilation parameters and the coefficients used in G₄. -/
noncomputable def scale₁ : ℝ := 3 / 2
noncomputable def scale₂ : ℝ := 2
noncomputable def coeff₁ : ℝ := 16 / 7
noncomputable def coeff₂ : ℝ := -(9 / 7)

/--
The scale law for the 2j-th moment of a dilated normalized kernel:
the moment is multiplied by a^(2j).
This auxiliary definition isolates coefficient algebra; the later
`g4_bumpEvenMoment_formula` theorem proves the corresponding identity
for the actual integral moments of G₄.
-/
noncomputable def scaledMoment (μ : ℕ → ℝ) (a : ℝ) (j : ℕ) : ℝ :=
  a ^ (2 * j) * μ j

/-- The fourth-order linear combination of scaled moments. -/
noncomputable def g4MomentCombination (μ : ℕ → ℝ) (j : ℕ) : ℝ :=
  coeff₁ * scaledMoment μ scale₁ j +
    coeff₂ * scaledMoment μ scale₂ j

/-- The coefficients have total mass one. -/
theorem g4_mass_coefficient :
    coeff₁ + coeff₂ = 1 := by
  norm_num [coeff₁, coeff₂]

/-- The second-moment coefficient cancels exactly. -/
theorem g4_second_moment_coefficient :
    coeff₁ * scale₁ ^ 2 + coeff₂ * scale₂ ^ 2 = 0 := by
  norm_num [coeff₁, coeff₂, scale₁, scale₂]

/-- The fourth-moment coefficient is exactly -9. -/
theorem g4_fourth_moment_coefficient :
    coeff₁ * scale₁ ^ 4 + coeff₂ * scale₂ ^ 4 = -9 := by
  norm_num [coeff₁, coeff₂, scale₁, scale₂]

/--
If the base kernel has mass one, the G₄ moment combination has
mass one.
-/
theorem g4_mass
    (μ : ℕ → ℝ) (hμ₀ : μ 0 = 1) :
    g4MomentCombination μ 0 = 1 := by
  simp [g4MomentCombination, scaledMoment, coeff₁, coeff₂,
    scale₁, scale₂, hμ₀]
  norm_num

/--
If the base kernel's second moment is μ₂, the G₄ second moment
combination vanishes.
-/
theorem g4_second_moment
    (μ : ℕ → ℝ) :
    g4MomentCombination μ 1 = 0 := by
  simp [g4MomentCombination, scaledMoment, coeff₁, coeff₂,
    scale₁, scale₂]
  ring_nf

/--
The fourth moment of the G₄ combination is -9 times the base
fourth moment.
-/
theorem g4_fourth_moment
    (μ : ℕ → ℝ) :
    g4MomentCombination μ 2 = -9 * μ 2 := by
  simp [g4MomentCombination, scaledMoment, coeff₁, coeff₂,
    scale₁, scale₂]
  ring_nf

/-- A dilated copy of a base kernel. -/
noncomputable def psiScale (ψ : ℝ → ℝ) (a t : ℝ) : ℝ :=
  ψ (t / a) / a

/-- The fourth-order signed kernel assembled from the two dilations. -/
noncomputable def g4Kernel (ψ : ℝ → ℝ) (t : ℝ) : ℝ :=
  coeff₁ * psiScale ψ scale₁ t +
    coeff₂ * psiScale ψ scale₂ t

/--
On the core interval, both dilated arguments lie in the plateau
of the base kernel. The resulting exact plateau height is 37c/42.
-/
theorem g4_core_plateau
    (ψ : ℝ → ℝ) (c t : ℝ)
    (hplateau : ∀ x : ℝ, |x| ≤ 3 / 4 → ψ x = c)
    (ht : |t| ≤ 1) :
    g4Kernel ψ t = (37 / 42) * c := by
  have hs₁ : 0 < scale₁ := by norm_num [scale₁]
  have hs₂ : 0 < scale₂ := by norm_num [scale₂]
  have hdiv₁ : |t / scale₁| = |t| / scale₁ := by
    simp only [abs_div, abs_of_pos hs₁]
  have hdiv₂ : |t / scale₂| = |t| / scale₂ := by
    simp only [abs_div, abs_of_pos hs₂]
  have ha₁ : |t / scale₁| ≤ 3 / 4 := by
    calc
      |t / scale₁| = |t| / scale₁ := hdiv₁
      _ ≤ 1 / scale₁ :=
        div_le_div_of_nonneg_right ht (le_of_lt hs₁)
      _ ≤ 3 / 4 := by norm_num [scale₁]
  have ha₂ : |t / scale₂| ≤ 3 / 4 := by
    calc
      |t / scale₂| = |t| / scale₂ := hdiv₂
      _ ≤ 1 / scale₂ :=
        div_le_div_of_nonneg_right ht (le_of_lt hs₂)
      _ ≤ 3 / 4 := by norm_num [scale₂]
  have hψ₁ := hplateau (t / scale₁) ha₁
  have hψ₂ := hplateau (t / scale₂) ha₂
  unfold g4Kernel psiScale coeff₁ coeff₂
  rw [hψ₁, hψ₂]
  norm_num [scale₁, scale₂]
  field_simp [scale₁, scale₂]
  ring

/-- The core plateau is strictly positive when the base plateau is. -/
theorem g4_core_positive
    (ψ : ℝ → ℝ) (c t : ℝ)
    (hc : 0 < c)
    (hplateau : ∀ x : ℝ, |x| ≤ 3 / 4 → ψ x = c)
    (ht : |t| ≤ 1) :
    0 < g4Kernel ψ t := by
  rw [g4_core_plateau ψ c t hplateau ht]
  positivity

/--
If the base bump vanishes outside [-7/8,7/8], then the combined
G₄ kernel vanishes outside [-7/4,7/4].
-/
theorem g4_support
    (ψ : ℝ → ℝ)
    (hsupp : ∀ x : ℝ, 7 / 8 < |x| → ψ x = 0)
    (t : ℝ)
    (ht : 7 / 4 < |t|) :
    g4Kernel ψ t = 0 := by
  have hs₁ : 0 < scale₁ := by norm_num [scale₁]
  have hs₂ : 0 < scale₂ := by norm_num [scale₂]
  have harg₁_div : 7 / 8 < |t| / scale₁ := by
    apply (lt_div_iff₀ hs₁).2
    change (7 / 8 : ℝ) * (3 / 2) < |t|
    nlinarith [ht]
  have harg₂_div : 7 / 8 < |t| / scale₂ := by
    apply (lt_div_iff₀ hs₂).2
    change (7 / 8 : ℝ) * 2 < |t|
    nlinarith [ht]
  have harg₁ : 7 / 8 < |t / scale₁| := by
    simpa only [abs_div, abs_of_pos hs₁] using harg₁_div
  have harg₂ : 7 / 8 < |t / scale₂| := by
    simpa only [abs_div, abs_of_pos hs₂] using harg₂_div
  have hψ₁ := hsupp (t / scale₁) harg₁
  have hψ₂ := hsupp (t / scale₂) harg₂
  simp [g4Kernel, psiScale, hψ₁, hψ₂]


/-! ### Moments and dilation of the normalized bump -/

noncomputable def bumpMomentIntegrand (r : ℕ) (t : ℝ) : ℝ :=
  t ^ (2 * r) * bumpPsi t

/-- The even moments of the normalized bump. -/
noncomputable def bumpEvenMoment (r : ℕ) : ℝ :=
  ∫ t : ℝ, bumpMomentIntegrand r t

/-- The moment integrand is infinitely differentiable. -/
theorem bumpMomentIntegrand_contDiff (r : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (bumpMomentIntegrand r) := by
  have hpow :
      ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t ^ (2 * r)) :=
    (contDiff_id : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t)).pow (2 * r)
  change ContDiff ℝ (⊤ : ℕ∞)
    (fun t : ℝ => t ^ (2 * r) * bumpPsi t)
  exact hpow.mul bumpPsi_contDiff

/-- Every even-moment integrand is integrable, since it is a smooth
polynomial multiple of a compactly supported bump. -/
theorem bumpMomentIntegrand_integrable (r : ℕ) :
    MeasureTheory.Integrable (bumpMomentIntegrand r) := by
  exact (bumpMomentIntegrand_contDiff r).continuous.integrable_of_hasCompactSupport
    bumpPsi_hasCompactSupport.mul_left

/-- The even-moment integrand is nonnegative everywhere. -/
theorem bumpMomentIntegrand_nonneg (r : ℕ) (t : ℝ) :
    0 ≤ bumpMomentIntegrand r t := by
  have hpow : 0 ≤ t ^ (2 * r) := by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg t) r
  exact mul_nonneg hpow (bumpPsi_nonneg t)

/-- The even-moment integrand is strictly positive for 0 < t < 7/8. -/
theorem bumpMomentIntegrand_pos (r : ℕ) {t : ℝ}
    (ht₀ : 0 < t) (ht₁ : t < (7 / 8 : ℝ)) :
    0 < bumpMomentIntegrand r t := by
  have habs : |t| < (7 / 8 : ℝ) := by
    rw [abs_of_pos ht₀]
    exact ht₁
  exact mul_pos (pow_pos ht₀ _) (bumpPsi_pos habs)

/-- All even moments exist as finite real numbers. -/
theorem bumpEvenMoment_integrable (r : ℕ) :
    MeasureTheory.Integrable (bumpMomentIntegrand r) :=
  bumpMomentIntegrand_integrable r

/-- The zeroth moment is one, by normalization. -/
theorem bumpEvenMoment_zero : bumpEvenMoment 0 = 1 := by
  simp [bumpEvenMoment, bumpMomentIntegrand, bumpPsi_integral]

/-- Every even moment of the normalized bump is strictly positive. -/
theorem bumpEvenMoment_pos (r : ℕ) : 0 < bumpEvenMoment r := by
  apply
    (MeasureTheory.integral_pos_iff_support_of_nonneg
      (fun t => bumpMomentIntegrand_nonneg r t)
      (bumpMomentIntegrand_integrable r)).2
  have hball :
      Metric.ball (1 / 2 : ℝ) (1 / 8 : ℝ) ⊆
        Function.support (bumpMomentIntegrand r) := by
    intro t ht
    have hdist : |t - (1 / 2 : ℝ)| < (1 / 8 : ℝ) := by
      simpa [Real.dist_eq] using ht
    rcases abs_lt.mp hdist with ⟨hlo, hhi⟩
    have ht₀ : 0 < t := by
      norm_num at hlo
      linarith
    have ht₁ : t < (7 / 8 : ℝ) := by
      linarith
    exact (Function.mem_support).2
      (bumpMomentIntegrand_pos r ht₀ ht₁).ne'
  exact lt_of_lt_of_le
    (Metric.measure_ball_pos MeasureTheory.volume (1 / 2 : ℝ) (by norm_num))
    (MeasureTheory.measure_mono hball)


/-! ### Dilating the normalized bump -/

/-- The dilation of the normalized bump by a positive scale a. -/
noncomputable def bumpPsiScale (a t : ℝ) : ℝ :=
  a⁻¹ * bumpPsi (t / a)

/-- Dilation preserves evenness. -/
theorem bumpPsiScale_even (a t : ℝ) :
    bumpPsiScale a (-t) = bumpPsiScale a t := by
  unfold bumpPsiScale
  rw [neg_div, bumpPsi_even]

/-- The moment integrand of the bump dilated by a. -/
noncomputable def bumpPsiScaleMomentIntegrand (a : ℝ) (r : ℕ) (t : ℝ) : ℝ :=
  t ^ (2 * r) * bumpPsiScale a t

/-- The change-of-variables identity for every even moment of the
dilated normalized bump. -/
theorem bumpPsiScale_evenMoment (a : ℝ) (ha : 0 < a) (r : ℕ) :
    (∫ t : ℝ, bumpPsiScaleMomentIntegrand a r t) =
      a ^ (2 * r) * bumpEvenMoment r := by
  let g : ℝ → ℝ :=
    fun u => (a ^ (2 * r) / a) * bumpMomentIntegrand r u
  have hpoint (t : ℝ) :
      bumpPsiScaleMomentIntegrand a r t = g (a⁻¹ * t) := by
    change t ^ (2 * r) * (a⁻¹ * bumpPsi (t / a)) =
      (a ^ (2 * r) / a) *
        ((a⁻¹ * t) ^ (2 * r) * bumpPsi (a⁻¹ * t))
    simp only [div_eq_mul_inv]
    rw [mul_comm t a⁻¹, mul_pow]
    field_simp [ha.ne']
    have hpow :
        a ^ (2 * r) * (1 / a) ^ (2 * r) = 1 := by
      rw [← mul_pow, div_eq_mul_inv, one_mul, mul_inv_cancel₀ ha.ne', one_pow]
    calc
      t ^ (2 * r) * bumpPsi (t / a) =
          t ^ (2 * r) * bumpPsi (t / a) * 1 := by ring
      _ = t ^ (2 * r) * bumpPsi (t / a) *
            (a ^ (2 * r) * (1 / a) ^ (2 * r)) := by rw [hpow]
      _ = t ^ (2 * r) * bumpPsi (t / a) *
            a ^ (2 * r) * (1 / a) ^ (2 * r) := by ring
  have hfun :
      (fun t : ℝ => bumpPsiScaleMomentIntegrand a r t) =
        (fun t : ℝ => g (a⁻¹ * t)) :=
    funext hpoint
  have hchange :
      (∫ t : ℝ, bumpPsiScaleMomentIntegrand a r t) =
        |a| • ∫ u : ℝ, g u := by
    rw [hfun, MeasureTheory.Measure.integral_comp_inv_mul_left]
  have hg :
      (∫ u : ℝ, g u) = (a ^ (2 * r) / a) * bumpEvenMoment r := by
    simp [g, bumpEvenMoment, bumpMomentIntegrand,
      MeasureTheory.integral_const_mul]
  calc
    (∫ t : ℝ, bumpPsiScaleMomentIntegrand a r t) =
        |a| • ∫ u : ℝ, g u := hchange
    _ = a ^ (2 * r) * bumpEvenMoment r := by
      rw [smul_eq_mul, abs_of_pos ha, hg]
      field_simp [ha.ne']


/-! ### Concrete properties of the fourth-order kernel -/

/-- The actual fourth-order kernel is even. -/
theorem g4_bump_even (t : ℝ) :
    g4Kernel bumpPsi (-t) = g4Kernel bumpPsi t := by
  simp [g4Kernel, psiScale, bumpPsi_even, neg_div]

/-- The actual kernel has the plateau stated in Research Note 0001. -/
theorem g4_bump_core_plateau {t : ℝ} (ht : |t| ≤ 1) :
    g4Kernel bumpPsi t = (37 / 42) * bumpPhiIntegral⁻¹ := by
  apply g4_core_plateau bumpPsi bumpPhiIntegral⁻¹ t
  · intro x hx
    exact bumpPsi_eq_inv_integral_of_abs_le hx
  · exact ht

/-- The actual kernel is strictly positive on its core interval. -/
theorem g4_bump_core_positive {t : ℝ} (ht : |t| ≤ 1) :
    0 < g4Kernel bumpPsi t := by
  rw [g4_bump_core_plateau ht]
  exact mul_pos (by norm_num) (inv_pos.mpr bumpPhiIntegral_pos)

/-- The actual kernel vanishes outside the support interval. -/
theorem g4_bump_support {t : ℝ} (ht : 7 / 4 < |t|) :
    g4Kernel bumpPsi t = 0 := by
  apply g4_support bumpPsi (fun x hx => bumpPsi_zero_of_abs_ge (le_of_lt hx))
  exact ht

/-- On the outer annulus only the second dilate survives, with the
negative coefficient asserted in Research Note 0001. -/
theorem g4_bump_outer_formula {t : ℝ}
    (htLo : 3 / 2 < |t|) (htHi : |t| < 7 / 4) :
    g4Kernel bumpPsi t = -(9 / 14) * bumpPsi (t / 2) := by
  have hs₁ : 0 < scale₁ := by norm_num [scale₁]
  have hs₂ : 0 < scale₂ := by norm_num [scale₂]
  have hratio₁ : 1 < |t| / scale₁ := by
    apply (lt_div_iff₀ hs₁).2
    simpa [scale₁] using htLo
  have harg₁ : (7 / 8 : ℝ) ≤ |t / scale₁| := by
    rw [abs_div, abs_of_pos hs₁]
    linarith
  have hratio₂ : |t| / scale₂ < 7 / 8 := by
    apply (div_lt_iff₀ hs₂).2
    calc
      |t| < (7 / 4 : ℝ) := htHi
      _ = (7 / 8 : ℝ) * scale₂ := by norm_num [scale₂]
  have harg₂ : |t / scale₂| < (7 / 8 : ℝ) := by
    simpa only [abs_div, abs_of_pos hs₂] using hratio₂
  have hzero : bumpPsi (t / scale₁) = 0 :=
    bumpPsi_zero_of_abs_ge harg₁
  unfold g4Kernel psiScale coeff₁ coeff₂
  rw [hzero]
  norm_num [scale₁, scale₂]
  ring

/-- The actual fourth-order kernel is strictly negative on its outer
support annulus. -/
theorem g4_bump_outer_negative {t : ℝ}
    (htLo : 3 / 2 < |t|) (htHi : |t| < 7 / 4) :
    g4Kernel bumpPsi t < 0 := by
  rw [g4_bump_outer_formula htLo htHi]
  have ht2 : |t / 2| < (7 / 8 : ℝ) := by
    have hpos : 0 < scale₂ := by norm_num [scale₂]
    simpa [scale₂, abs_div] using
      (show |t| / scale₂ < (7 / 8 : ℝ) from by
        apply (div_lt_iff₀ hpos).2
        calc
          |t| < (7 / 4 : ℝ) := htHi
          _ = (7 / 8 : ℝ) * scale₂ := by norm_num [scale₂])
  exact mul_neg_of_neg_of_pos (by norm_num) (bumpPsi_pos ht2)


/-! ### Smoothness and support of the two dilates -/

theorem bumpPsiScale_contDiff (a : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (bumpPsiScale a) := by
  have harg :
      ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t / a) :=
    (contDiff_id : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t)).div_const a
  have hcomp : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => bumpPsi (t / a)) :=
    bumpPsi_contDiff.comp harg
  have hconst : ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ => a⁻¹) :=
    contDiff_const
  change ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => a⁻¹ * bumpPsi (t / a))
  exact hconst.mul hcomp

/-- A dilated bump vanishes once its argument is outside the scaled support. -/
theorem bumpPsiScale_zero_of_abs_ge (a : ℝ) (ha : 0 < a) (ha2 : a ≤ 2)
    {t : ℝ} (ht : (7 / 4 : ℝ) ≤ |t|) :
    bumpPsiScale a t = 0 := by
  have hscaled : (7 / 8 : ℝ) ≤ |t / a| := by
    rw [abs_div, abs_of_pos ha]
    apply (le_div_iff₀ ha).2
    calc
      (7 / 8 : ℝ) * a ≤ (7 / 8 : ℝ) * 2 :=
        mul_le_mul_of_nonneg_left ha2 (by norm_num)
      _ = 7 / 4 := by norm_num
      _ ≤ |t| := ht
  simp [bumpPsiScale, bumpPsi_zero_of_abs_ge hscaled]

/-- Every dilation with scale at most two is supported in [-7/4,7/4]. -/
theorem bumpPsiScale_support_subset (a : ℝ) (ha : 0 < a) (ha2 : a ≤ 2) :
    Function.support (bumpPsiScale a) ⊆
      Set.Icc (-(7 / 4 : ℝ)) (7 / 4) := by
  refine Function.support_subset_iff'.mpr ?_
  intro t htIcc
  have hnot : ¬ (-(7 / 4 : ℝ) ≤ t ∧ t ≤ 7 / 4) := by
    simpa [Set.mem_Icc] using htIcc
  rcases not_and_or.mp hnot with hleft | hright
  · have hlt : t < -(7 / 4 : ℝ) := lt_of_not_ge hleft
    have hlarge : (7 / 4 : ℝ) ≤ |t| := by
      rw [abs_of_neg (by linarith : t < 0)]
      linarith
    exact bumpPsiScale_zero_of_abs_ge a ha ha2 hlarge
  · have hgt : (7 / 4 : ℝ) < t := lt_of_not_ge hright
    have hlarge : (7 / 4 : ℝ) ≤ |t| := by
      rw [abs_of_pos (by linarith : 0 < t)]
      linarith
    exact bumpPsiScale_zero_of_abs_ge a ha ha2 hlarge

/-- Every admissible dilated bump has compact support. -/
theorem bumpPsiScale_hasCompactSupport (a : ℝ) (ha : 0 < a) (ha2 : a ≤ 2) :
    HasCompactSupport (bumpPsiScale a) :=
  HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc : IsCompact (Set.Icc (-(7 / 4 : ℝ)) (7 / 4)))
    (bumpPsiScale_support_subset a ha ha2)


/-- The note's division-based dilation agrees with the inverse-scale
form used for the normalized bump. -/
theorem psiScale_bumpPsi_eq (a : ℝ) :
    psiScale bumpPsi a = bumpPsiScale a := by
  funext t
  simp [psiScale, bumpPsiScale, div_eq_mul_inv, mul_comm]

/-- Each of the two dilates appearing in G₄ is infinitely differentiable. -/
theorem psiScale_bumpPsi_contDiff (a : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (psiScale bumpPsi a) := by
  rw [psiScale_bumpPsi_eq]
  exact bumpPsiScale_contDiff a

/-- Each dilate in G₄ is supported in the common compact interval. -/
theorem psiScale_bumpPsi_hasCompactSupport (a : ℝ)
    (ha : 0 < a) (ha₂ : a ≤ 2) :
    HasCompactSupport (psiScale bumpPsi a) := by
  rw [psiScale_bumpPsi_eq]
  exact bumpPsiScale_hasCompactSupport a ha ha₂

/-- The actual fourth-order kernel is infinitely differentiable. -/
theorem g4_bump_contDiff :
    ContDiff ℝ (⊤ : ℕ∞) (g4Kernel bumpPsi) := by
  have h₁ := psiScale_bumpPsi_contDiff scale₁
  have h₂ := psiScale_bumpPsi_contDiff scale₂
  have hc₁ : ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ => coeff₁) := contDiff_const
  have hc₂ : ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ => coeff₂) := contDiff_const
  change ContDiff ℝ (⊤ : ℕ∞)
    (fun t : ℝ =>
      coeff₁ * psiScale bumpPsi scale₁ t +
        coeff₂ * psiScale bumpPsi scale₂ t)
  exact (hc₁.mul h₁).add (hc₂.mul h₂)

/-- The support of G₄ is contained in the interval asserted in the note. -/
theorem g4_bump_support_subset :
    Function.support (g4Kernel bumpPsi) ⊆
      Set.Icc (-(7 / 4 : ℝ)) (7 / 4) := by
  refine Function.support_subset_iff'.mpr ?_
  intro t htIcc
  have hnot : ¬ (-(7 / 4 : ℝ) ≤ t ∧ t ≤ 7 / 4) := by
    simpa [Set.mem_Icc] using htIcc
  rcases not_and_or.mp hnot with hleft | hright
  · have hlt : t < -(7 / 4 : ℝ) := lt_of_not_ge hleft
    have hlarge : (7 / 4 : ℝ) < |t| := by
      rw [abs_of_neg (by linarith : t < 0)]
      linarith
    exact g4_bump_support hlarge
  · have hgt : (7 / 4 : ℝ) < t := lt_of_not_ge hright
    have hlarge : (7 / 4 : ℝ) < |t| := by
      rw [abs_of_pos (by linarith : 0 < t)]
      exact hgt
    exact g4_bump_support hlarge

/-- The actual fourth-order kernel has compact support. -/
theorem g4_bump_hasCompactSupport :
    HasCompactSupport (g4Kernel bumpPsi) :=
  HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc : IsCompact (Set.Icc (-(7 / 4 : ℝ)) (7 / 4)))
    g4_bump_support_subset

/-- The actual fourth-order kernel is Lebesgue integrable. -/
theorem g4_bump_integrable :
    MeasureTheory.Integrable (g4Kernel bumpPsi) :=
  g4_bump_contDiff.continuous.integrable_of_hasCompactSupport
    g4_bump_hasCompactSupport

/-- Every even-moment integrand of G₄ is smooth. -/
noncomputable def g4BumpMomentIntegrand (r : ℕ) (t : ℝ) : ℝ :=
  t ^ (2 * r) * g4Kernel bumpPsi t

theorem g4BumpMomentIntegrand_contDiff (r : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (g4BumpMomentIntegrand r) := by
  have hpow :
      ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t ^ (2 * r)) :=
    (contDiff_id : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t)).pow (2 * r)
  change ContDiff ℝ (⊤ : ℕ∞)
    (fun t : ℝ => t ^ (2 * r) * g4Kernel bumpPsi t)
  exact hpow.mul g4_bump_contDiff

/-- Every even-moment integrand of G₄ is integrable. -/
theorem g4BumpMomentIntegrand_integrable (r : ℕ) :
    MeasureTheory.Integrable (g4BumpMomentIntegrand r) :=
  (g4BumpMomentIntegrand_contDiff r).continuous.integrable_of_hasCompactSupport
    g4_bump_hasCompactSupport.mul_left



/-! ### Mass and integrability of the dilated bump -/

/-- A positive dilation of the normalized bump is nonnegative. -/
theorem bumpPsiScale_nonneg (a : ℝ) (ha : 0 < a) (t : ℝ) :
    0 ≤ bumpPsiScale a t := by
  exact mul_nonneg (inv_nonneg.mpr (le_of_lt ha)) (bumpPsi_nonneg _)

/-- Every dilation used in G₄ is integrable. -/
theorem bumpPsiScale_integrable (a : ℝ) (ha : 0 < a) (ha₂ : a ≤ 2) :
    MeasureTheory.Integrable (bumpPsiScale a) :=
  (bumpPsiScale_contDiff a).continuous.integrable_of_hasCompactSupport
    (bumpPsiScale_hasCompactSupport a ha ha₂)

/-- Every positive dilation has the same total mass as the normalized bump. -/
theorem bumpPsiScale_integral (a : ℝ) (ha : 0 < a) :
    ∫ t : ℝ, bumpPsiScale a t = 1 := by
  simpa [bumpPsiScaleMomentIntegrand, bumpEvenMoment_zero] using
    (bumpPsiScale_evenMoment a ha 0)

/-- The division-based dilates in G₄ also have mass one. -/
theorem psiScale_bumpPsi_integral (a : ℝ) (ha : 0 < a) :
    ∫ t : ℝ, psiScale bumpPsi a t = 1 := by
  rw [psiScale_bumpPsi_eq]
  exact bumpPsiScale_integral a ha

/-- The L¹ bound in Research Note 0001 follows from the triangle
inequality and the unit mass of each positive dilate. -/
theorem g4_bump_L1_bound :
    ∫ t : ℝ, |g4Kernel bumpPsi t| ≤ 25 / 7 := by
  have ha₁ : 0 < scale₁ := by norm_num [scale₁]
  have ha₂ : 0 < scale₂ := by norm_num [scale₂]
  have hb₁ : scale₁ ≤ 2 := by norm_num [scale₁]
  have hb₂ : scale₂ ≤ 2 := by norm_num [scale₂]
  have hf : MeasureTheory.Integrable (bumpPsiScale scale₁) :=
    bumpPsiScale_integrable scale₁ ha₁ hb₁
  have hg : MeasureTheory.Integrable (bumpPsiScale scale₂) :=
    bumpPsiScale_integrable scale₂ ha₂ hb₂
  have hsum : MeasureTheory.Integrable
      (fun t : ℝ =>
        (16 / 7 : ℝ) * bumpPsiScale scale₁ t +
          (9 / 7 : ℝ) * bumpPsiScale scale₂ t) :=
    (hf.const_mul (16 / 7 : ℝ)).add (hg.const_mul (9 / 7 : ℝ))
  have hpoint (t : ℝ) :
      |g4Kernel bumpPsi t| ≤
        (16 / 7 : ℝ) * bumpPsiScale scale₁ t +
          (9 / 7 : ℝ) * bumpPsiScale scale₂ t := by
    rw [show g4Kernel bumpPsi t =
      (16 / 7 : ℝ) * bumpPsiScale scale₁ t -
        (9 / 7 : ℝ) * bumpPsiScale scale₂ t by
        simp [g4Kernel, coeff₁, coeff₂, psiScale_bumpPsi_eq,
          sub_eq_add_neg, neg_mul]]
    have hf0 := bumpPsiScale_nonneg scale₁ ha₁ t
    have hg0 := bumpPsiScale_nonneg scale₂ ha₂ t
    calc
      |(16 / 7 : ℝ) * bumpPsiScale scale₁ t -
          (9 / 7 : ℝ) * bumpPsiScale scale₂ t|
          ≤ |(16 / 7 : ℝ) * bumpPsiScale scale₁ t| +
            |(9 / 7 : ℝ) * bumpPsiScale scale₂ t| := abs_sub _ _
      _ = (16 / 7 : ℝ) * bumpPsiScale scale₁ t +
            (9 / 7 : ℝ) * bumpPsiScale scale₂ t := by
        rw [abs_of_nonneg (mul_nonneg (by norm_num) hf0),
          abs_of_nonneg (mul_nonneg (by norm_num) hg0)]
  have hmono := MeasureTheory.integral_mono_ae
    g4_bump_integrable.abs hsum (Filter.Eventually.of_forall hpoint)
  calc
    (∫ t : ℝ, |g4Kernel bumpPsi t|) ≤
        ∫ t : ℝ,
          ((16 / 7 : ℝ) * bumpPsiScale scale₁ t +
            (9 / 7 : ℝ) * bumpPsiScale scale₂ t) := hmono
    _ = (16 / 7 : ℝ) * (∫ t : ℝ, bumpPsiScale scale₁ t) +
          (9 / 7 : ℝ) * (∫ t : ℝ, bumpPsiScale scale₂ t) := by
      rw [MeasureTheory.integral_add
        (hf.const_mul (16 / 7 : ℝ)) (hg.const_mul (9 / 7 : ℝ))]
      simp [MeasureTheory.integral_const_mul]
    _ = 25 / 7 := by
      rw [bumpPsiScale_integral scale₁ ha₁,
        bumpPsiScale_integral scale₂ ha₂]
      norm_num




/-! ### Derivative L¹ estimates -/

/-- A smooth compactly supported real function has integrable absolute
iterated derivatives of every order. -/
theorem iteratedDeriv_abs_integrable_of_contDiff_hasCompactSupport
    {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hs : HasCompactSupport f) (j : ℕ) :
    MeasureTheory.Integrable (fun t : ℝ => |iteratedDeriv j f t|) := by
  have hcont : Continuous (iteratedDeriv j f) :=
    (contDiff_iff_iteratedDeriv.mp hf).1 j (by simp)
  have hcompact : HasCompactSupport (iteratedDeriv j f) := by
    rw [iteratedDeriv_eq_equiv_comp]
    exact (hs.iteratedFDeriv j).comp_left (map_zero _)
  exact hcont.abs.integrable_of_hasCompactSupport hcompact.abs

/-- The j-th derivative of a dilated normalized bump has the expected
chain-rule factor a⁻¹ * (a⁻¹)^j. -/
theorem bumpPsiScale_iteratedDeriv (a : ℝ) (j : ℕ) :
    iteratedDeriv j (bumpPsiScale a) =
      fun t => a⁻¹ * (a⁻¹)^j * iteratedDeriv j bumpPsi (a⁻¹ * t) := by
  have hfun : bumpPsiScale a =
      fun t => a⁻¹ * bumpPsi (a⁻¹ * t) := by
    funext t
    simp [bumpPsiScale, div_eq_mul_inv, mul_comm]
  have hbump : ContDiff ℝ j bumpPsi :=
    bumpPsi_contDiff.of_le (by simp)
  rw [hfun]
  funext t
  rw [iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_const_mul hbump]
  ring

/-- Exact L¹ scaling for every iterated derivative of a positive dilation. -/
theorem bumpPsiScale_iteratedDeriv_L1 (a : ℝ) (ha : 0 < a) (j : ℕ) :
    (∫ t : ℝ, |iteratedDeriv j (bumpPsiScale a) t|) =
      (a⁻¹)^j * ∫ t : ℝ, |iteratedDeriv j bumpPsi t| := by
  let g : ℝ → ℝ := fun u =>
    (a⁻¹ * (a⁻¹)^j) * |iteratedDeriv j bumpPsi u|
  have hpoint (t : ℝ) :
      |iteratedDeriv j (bumpPsiScale a) t| = g (a⁻¹ * t) := by
    rw [bumpPsiScale_iteratedDeriv]
    calc
      |(a⁻¹ * (a⁻¹)^j) * iteratedDeriv j bumpPsi (a⁻¹ * t)| =
          (a⁻¹ * (a⁻¹)^j) *
            |iteratedDeriv j bumpPsi (a⁻¹ * t)| := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ a⁻¹ * (a⁻¹)^j)]
      _ = g (a⁻¹ * t) := by rfl
  have hfun :
      (fun t : ℝ => |iteratedDeriv j (bumpPsiScale a) t|) =
        (fun t : ℝ => g (a⁻¹ * t)) :=
    funext hpoint
  have hchange :
      (∫ t : ℝ, |iteratedDeriv j (bumpPsiScale a) t|) =
        |a| • ∫ u : ℝ, g u := by
    rw [hfun, MeasureTheory.Measure.integral_comp_inv_mul_left]
  have hg :
      (∫ u : ℝ, g u) =
        (a⁻¹ * (a⁻¹)^j) *
          ∫ u : ℝ, |iteratedDeriv j bumpPsi u| := by
    simp [g, MeasureTheory.integral_const_mul]
  calc
    (∫ t : ℝ, |iteratedDeriv j (bumpPsiScale a) t|) =
        |a| • ∫ u : ℝ, g u := hchange
    _ = a * ((a⁻¹ * (a⁻¹)^j) *
          ∫ u : ℝ, |iteratedDeriv j bumpPsi u|) := by
      rw [smul_eq_mul, abs_of_pos ha, hg]
    _ = (a⁻¹)^j *
          ∫ u : ℝ, |iteratedDeriv j bumpPsi u| := by
      field_simp [ha.ne']

/-- Iterated derivatives distribute over the two dilates defining G₄. -/
theorem g4_bump_iteratedDeriv (j : ℕ) :
    iteratedDeriv j (g4Kernel bumpPsi) =
      fun t =>
        coeff₁ * iteratedDeriv j (bumpPsiScale scale₁) t +
          coeff₂ * iteratedDeriv j (bumpPsiScale scale₂) t := by
  have hkernel : g4Kernel bumpPsi =
      (fun t =>
        coeff₁ * bumpPsiScale scale₁ t +
          coeff₂ * bumpPsiScale scale₂ t) := by
    funext t
    simp [g4Kernel, psiScale_bumpPsi_eq]
  have h₁ : ContDiff ℝ (⊤ : ℕ∞)
      (fun t : ℝ => coeff₁ * bumpPsiScale scale₁ t) :=
    contDiff_const.mul (bumpPsiScale_contDiff scale₁)
  have h₂ : ContDiff ℝ (⊤ : ℕ∞)
      (fun t : ℝ => coeff₂ * bumpPsiScale scale₂ t) :=
    contDiff_const.mul (bumpPsiScale_contDiff scale₂)
  have h₁j : ContDiff ℝ j
      (fun t : ℝ => coeff₁ * bumpPsiScale scale₁ t) :=
    h₁.of_le (by simp)
  have h₂j : ContDiff ℝ j
      (fun t : ℝ => coeff₂ * bumpPsiScale scale₂ t) :=
    h₂.of_le (by simp)
  rw [hkernel]
  funext t
  change iteratedDeriv j
    ((fun t : ℝ => coeff₁ * bumpPsiScale scale₁ t) +
     (fun t : ℝ => coeff₂ * bumpPsiScale scale₂ t)) t = _
  rw [iteratedDeriv_add h₁j.contDiffAt h₂j.contDiffAt]
  simp only [iteratedDeriv_const_mul_field]

/-- The derivative L¹ estimate in Research Note 0001, valid for every
nonnegative derivative order. -/
theorem g4_bump_iteratedDeriv_L1_bound (j : ℕ) :
    (∫ t : ℝ, |iteratedDeriv j (g4Kernel bumpPsi) t|) ≤
      ((16 / 7 : ℝ) * (2 / 3 : ℝ)^j +
        (9 / 7 : ℝ) * (1 / 2 : ℝ)^j) *
          ∫ t : ℝ, |iteratedDeriv j bumpPsi t| := by
  have ha₁ : 0 < scale₁ := by norm_num [scale₁]
  have ha₂ : 0 < scale₂ := by norm_num [scale₂]
  have hb₁ : scale₁ ≤ 2 := by norm_num [scale₁]
  have hb₂ : scale₂ ≤ 2 := by norm_num [scale₂]
  have hscale₁ :=
    iteratedDeriv_abs_integrable_of_contDiff_hasCompactSupport
      (bumpPsiScale_contDiff scale₁)
      (bumpPsiScale_hasCompactSupport scale₁ ha₁ hb₁) j
  have hscale₂ :=
    iteratedDeriv_abs_integrable_of_contDiff_hasCompactSupport
      (bumpPsiScale_contDiff scale₂)
      (bumpPsiScale_hasCompactSupport scale₂ ha₂ hb₂) j
  have hleft :=
    iteratedDeriv_abs_integrable_of_contDiff_hasCompactSupport
      g4_bump_contDiff g4_bump_hasCompactSupport j
  have hsum : MeasureTheory.Integrable
      (fun t : ℝ =>
        (16 / 7 : ℝ) * |iteratedDeriv j (bumpPsiScale scale₁) t| +
          (9 / 7 : ℝ) * |iteratedDeriv j (bumpPsiScale scale₂) t|) :=
    (hscale₁.const_mul (16 / 7 : ℝ)).add
      (hscale₂.const_mul (9 / 7 : ℝ))
  have hpoint (t : ℝ) :
      |iteratedDeriv j (g4Kernel bumpPsi) t| ≤
        (16 / 7 : ℝ) * |iteratedDeriv j (bumpPsiScale scale₁) t| +
          (9 / 7 : ℝ) * |iteratedDeriv j (bumpPsiScale scale₂) t| := by
    rw [g4_bump_iteratedDeriv]
    calc
      |coeff₁ * iteratedDeriv j (bumpPsiScale scale₁) t +
          coeff₂ * iteratedDeriv j (bumpPsiScale scale₂) t|
          ≤ |coeff₁ * iteratedDeriv j (bumpPsiScale scale₁) t| +
            |coeff₂ * iteratedDeriv j (bumpPsiScale scale₂) t| :=
              abs_add_le _ _
      _ = (16 / 7 : ℝ) * |iteratedDeriv j (bumpPsiScale scale₁) t| +
            (9 / 7 : ℝ) * |iteratedDeriv j (bumpPsiScale scale₂) t| := by
        norm_num [coeff₁, coeff₂, abs_mul]
  have hmono := MeasureTheory.integral_mono_ae
    hleft hsum (Filter.Eventually.of_forall hpoint)
  calc
    (∫ t : ℝ, |iteratedDeriv j (g4Kernel bumpPsi) t|) ≤
        ∫ t : ℝ,
          ((16 / 7 : ℝ) * |iteratedDeriv j (bumpPsiScale scale₁) t| +
            (9 / 7 : ℝ) * |iteratedDeriv j (bumpPsiScale scale₂) t|) := hmono
    _ = (16 / 7 : ℝ) *
          (∫ t : ℝ, |iteratedDeriv j (bumpPsiScale scale₁) t|) +
        (9 / 7 : ℝ) *
          (∫ t : ℝ, |iteratedDeriv j (bumpPsiScale scale₂) t|) := by
      rw [MeasureTheory.integral_add
        (hscale₁.const_mul (16 / 7 : ℝ))
        (hscale₂.const_mul (9 / 7 : ℝ))]
      simp only [MeasureTheory.integral_const_mul]
    _ = ((16 / 7 : ℝ) * (2 / 3 : ℝ)^j +
          (9 / 7 : ℝ) * (1 / 2 : ℝ)^j) *
          ∫ t : ℝ, |iteratedDeriv j bumpPsi t| := by
      have h₁L1 := bumpPsiScale_iteratedDeriv_L1 scale₁ ha₁ j
      have h₂L1 := bumpPsiScale_iteratedDeriv_L1 scale₂ ha₂ j
      calc
        (16 / 7 : ℝ) *
            (∫ t : ℝ, |iteratedDeriv j (bumpPsiScale scale₁) t|) +
          (9 / 7 : ℝ) *
            (∫ t : ℝ, |iteratedDeriv j (bumpPsiScale scale₂) t|) =
          (16 / 7 : ℝ) *
              ((scale₁⁻¹)^j * (∫ t : ℝ, |iteratedDeriv j bumpPsi t|)) +
            (9 / 7 : ℝ) *
              ((scale₂⁻¹)^j * (∫ t : ℝ, |iteratedDeriv j bumpPsi t|)) := by
          rw [h₁L1, h₂L1]
        _ = ((16 / 7 : ℝ) * (2 / 3 : ℝ)^j +
              (9 / 7 : ℝ) * (1 / 2 : ℝ)^j) *
              ∫ t : ℝ, |iteratedDeriv j bumpPsi t| := by
          norm_num [scale₁, scale₂]
          ring




/-! ### Separation of distinct reduced rational points on the circle -/

/-- Distinct reduced representatives have a nonzero cross-difference. -/
theorem g4_farey_cross_difference_ne_zero
    {a q a₀ q₀ : ℕ}
    (hq : 0 < q)
    (hcop : Nat.Coprime a q) (hcop₀ : Nat.Coprime a₀ q₀)
    (hpair : (a, q) ≠ (a₀, q₀)) :
    (a : ℤ) * (q₀ : ℤ) - (a₀ : ℤ) * (q : ℤ) ≠ 0 := by
  intro hcross
  have hmul_int : (a : ℤ) * (q₀ : ℤ) = (a₀ : ℤ) * (q : ℤ) :=
    sub_eq_zero.mp hcross
  have hmul : a * q₀ = a₀ * q := by
    exact_mod_cast hmul_int
  have hq_dvd_aq₀ : q ∣ a * q₀ := by
    rw [hmul]
    exact ⟨a₀, by ac_rfl⟩
  have hq_dvd_q₀ : q ∣ q₀ :=
    hcop.symm.dvd_of_dvd_mul_left hq_dvd_aq₀
  have hq₀_dvd_a₀q : q₀ ∣ a₀ * q := by
    rw [← hmul]
    exact ⟨a, by ac_rfl⟩
  have hq₀_dvd_q : q₀ ∣ q :=
    hcop₀.symm.dvd_of_dvd_mul_left hq₀_dvd_a₀q
  have hqeq : q = q₀ := Nat.dvd_antisymm hq_dvd_q₀ hq₀_dvd_q
  have ha_mul : a * q = a₀ * q := by
    simpa [hqeq] using hmul
  have ha : a = a₀ := Nat.mul_right_cancel hq ha_mul
  exact hpair (Prod.ext ha hqeq)

/-- The circle distance of two different reduced fractions is at least
the reciprocal of the product of their denominators. -/
theorem g4_farey_circle_separation
    {a q a₀ q₀ : ℕ}
    (hq : 0 < q) (hq₀ : 0 < q₀)
    (ha : a < q) (ha₀ : a₀ < q₀)
    (hcop : Nat.Coprime a q) (hcop₀ : Nat.Coprime a₀ q₀)
    (hpair : (a, q) ≠ (a₀, q₀)) :
    (1 : ℝ) / (q * q₀) ≤
      ‖((((a : ℝ) / (q : ℝ) - (a₀ : ℝ) / (q₀ : ℝ)) : ℝ) :
          UnitAddCircle)‖ := by
  let x : ℝ := (a : ℝ) / (q : ℝ) - (a₀ : ℝ) / (q₀ : ℝ)
  let Q : ℕ := q * q₀
  let D : ℤ := (a : ℤ) * (q₀ : ℤ) - (a₀ : ℤ) * (q : ℤ)
  let k : ℤ := round x
  let M : ℤ := D - k * (Q : ℤ)
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hq₀R : 0 < (q₀ : ℝ) := by exact_mod_cast hq₀
  have hqNe : (q : ℝ) ≠ 0 := ne_of_gt hqR
  have hq₀Ne : (q₀ : ℝ) ≠ 0 := ne_of_gt hq₀R
  have hQR : 0 < (Q : ℝ) := by
    dsimp [Q]
    positivity
  have hQNe : (Q : ℝ) ≠ 0 := ne_of_gt hQR
  have haR : (a : ℝ) < (q : ℝ) := by exact_mod_cast ha
  have ha₀R : (a₀ : ℝ) < (q₀ : ℝ) := by exact_mod_cast ha₀
  have hfrac : 0 ≤ (a : ℝ) / (q : ℝ) ∧
      (a : ℝ) / (q : ℝ) < 1 ∧
      0 ≤ (a₀ : ℝ) / (q₀ : ℝ) ∧
      (a₀ : ℝ) / (q₀ : ℝ) < 1 := by
    constructor
    · exact div_nonneg (by positivity) (le_of_lt hqR)
    constructor
    · exact (div_lt_one₀ hqR).2 haR
    constructor
    · exact div_nonneg (by positivity) (le_of_lt hq₀R)
    · exact (div_lt_one₀ hq₀R).2 ha₀R
  have hx_abs : |x| < 1 := by
    rw [abs_lt]
    constructor
    · dsimp [x]
      linarith [hfrac.1, hfrac.2.1, hfrac.2.2.1]
    · dsimp [x]
      linarith [hfrac.1, hfrac.2.1, hfrac.2.2.1, hfrac.2.2.2]
  have hx_repr : x = (D : ℝ) / (Q : ℝ) := by
    dsimp [x, D, Q]
    push_cast
    field_simp [hqNe, hq₀Ne]
  have hM_ne : M ≠ 0 := by
    intro hM
    have hzeroR : (D : ℝ) - (k : ℝ) * (Q : ℝ) = 0 := by
      have hcast : ((D - k * (Q : ℤ) : ℤ) : ℝ) = 0 := by
        exact_mod_cast hM
      simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast] using hcast
    have hD : (D : ℝ) = (k : ℝ) * (Q : ℝ) := sub_eq_zero.mp hzeroR
    have hkx : x = (k : ℝ) := by
      calc
        x = (D : ℝ) / (Q : ℝ) := hx_repr
        _ = ((k : ℝ) * (Q : ℝ)) / (Q : ℝ) := by rw [hD]
        _ = (k : ℝ) := mul_div_cancel_right₀ _ hQNe
    have hklo : (-1 : ℝ) < (k : ℝ) := by
      rw [← hkx]
      exact (abs_lt.mp hx_abs).1
    have hkhi : (k : ℝ) < 1 := by
      rw [← hkx]
      exact (abs_lt.mp hx_abs).2
    have hkloZ : (-1 : ℤ) < k := by exact_mod_cast hklo
    have hkhiZ : k < 1 := by exact_mod_cast hkhi
    have hk0 : k = 0 := by omega
    have hcross_ne :=
      g4_farey_cross_difference_ne_zero hq hcop hcop₀ hpair
    have hD0R : (D : ℝ) = 0 := by
      rw [hk0] at hzeroR
      simpa using hzeroR
    have hD0 : D = 0 := by exact_mod_cast hD0R
    exact hcross_ne (by simpa [D] using hD0)
  have hM_abs : (1 : ℝ) ≤ |(M : ℝ)| := by
    exact_mod_cast (Int.one_le_abs hM_ne)
  have hdiff : x - (k : ℝ) = (M : ℝ) / (Q : ℝ) := by
    rw [hx_repr]
    dsimp [M]
    push_cast
    field_simp [hQNe]
  have htarget : (1 : ℝ) / (Q : ℝ) ≤ |x - (k : ℝ)| := by
    rw [hdiff, abs_div, abs_of_pos hQR]
    exact (div_le_div_iff_of_pos_right hQR).2 hM_abs
  rw [UnitAddCircle.norm_eq]
  simpa [Q, x, k] using htarget


/-- Adding a real offset to one of two distinct reduced fractions can
decrease their circle separation by at most the absolute size of that
offset. This is the shifted form used on a major arc. -/
theorem g4_farey_circle_separation_shifted
    {a q a₀ q₀ : ℕ}
    (hq : 0 < q) (hq₀ : 0 < q₀)
    (ha : a < q) (ha₀ : a₀ < q₀)
    (hcop : Nat.Coprime a q) (hcop₀ : Nat.Coprime a₀ q₀)
    (hpair : (a, q) ≠ (a₀, q₀)) (β : ℝ) :
    (1 : ℝ) / (q₀ * q) - |β| ≤
      ‖((((a₀ : ℝ) / (q₀ : ℝ) - (a : ℝ) / (q : ℝ) + β) : ℝ) :
          UnitAddCircle)‖ := by
  let δ : ℝ := (a₀ : ℝ) / (q₀ : ℝ) - (a : ℝ) / (q : ℝ)
  let x : ℝ := δ + β
  have hsep0 :=
    g4_farey_circle_separation hq₀ hq ha₀ ha hcop₀ hcop hpair.symm
  rw [UnitAddCircle.norm_eq] at hsep0
  have hsep : (1 : ℝ) / (q₀ * q) ≤
      |δ - (round δ : ℝ)| := by
    simpa [δ] using hsep0
  have hround : |δ - (round δ : ℝ)| ≤
      |δ - (round x : ℝ)| := by
    simpa using (round_le δ (round x))
  have htriangle :
      |δ - (round x : ℝ)| ≤
        |x - (round x : ℝ)| + |β| := by
    calc
      |δ - (round x : ℝ)| =
          |(x - (round x : ℝ)) + (-β)| := by
            congr 1
            dsimp [x, δ]
            ring
      _ ≤ |x - (round x : ℝ)| + |-β| := abs_add_le _ _
      _ = |x - (round x : ℝ)| + |β| := by simp
  have hcombined :
      (1 : ℝ) / (q₀ * q) ≤
        |x - (round x : ℝ)| + |β| :=
    le_trans hsep (le_trans hround htriangle)
  rw [UnitAddCircle.norm_eq]
  dsimp [x, δ] at hcombined ⊢
  linarith


/-- Under the major-arc size condition, the rational separation left
after subtracting the allowed arc width is still large at the scale
\(T_q=\eta Nq/R\). -/
theorem g4_farey_scaled_gap_lower_bound
    (η N R q q₀ : ℝ)
    (hη : 0 < η) (hηle : η ≤ 1)
    (hR : 1 ≤ R) (hsize : 10 * R ^ 2 ≤ η * N)
    (hq : 0 < q) (hq₀ : 0 < q₀)
    (hqR : q ≤ R) (hq₀R : q₀ ≤ R) :
    (9 / 10 : ℝ) * (η * N / R ^ 2) ≤
      (η * N * q / R) *
        (1 / (q₀ * q) - R / (q₀ * N)) := by
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num) hR
  have hNpos : 0 < N := by nlinarith [hsize]
  have hqRprod : q * R ≤ R ^ 2 := by
    nlinarith [hqR, hRpos]
  have hratio : q * R / N ≤ η / 10 := by
    apply (div_le_iff₀ hNpos).2
    nlinarith [hqRprod, hsize]
  have hfactorLower : (9 / 10 : ℝ) ≤ 1 - q * R / N := by
    linarith
  have hdenpos : 0 < R * q₀ := mul_pos hRpos hq₀
  have hdenle : R * q₀ ≤ R ^ 2 := by
    nlinarith [hq₀R, hRpos]
  have hnumpos : 0 < η * N := mul_pos hη hNpos
  have hcoeff :
      η * N / R ^ 2 ≤ η * N / (R * q₀) :=
    div_le_div_of_nonneg_left (le_of_lt hnumpos) hdenpos hdenle
  have hcoeff_nonneg : 0 ≤ η * N / (R * q₀) := by positivity
  have hfactor :
      (η * N * q / R) *
          (1 / (q₀ * q) - R / (q₀ * N)) =
        (η * N / (R * q₀)) * (1 - q * R / N) := by
    field_simp [ne_of_gt hRpos, ne_of_gt hNpos,
      ne_of_gt hq, ne_of_gt hq₀]
    <;> ring
  calc
    (9 / 10 : ℝ) * (η * N / R ^ 2) =
        (η * N / R ^ 2) * (9 / 10 : ℝ) := by ring
    _ ≤ (η * N / (R * q₀)) * (9 / 10 : ℝ) :=
      mul_le_mul_of_nonneg_right hcoeff (by norm_num)
    _ ≤ (η * N / (R * q₀)) * (1 - q * R / N) :=
      mul_le_mul_of_nonneg_left hfactorLower hcoeff_nonneg
    _ = (η * N * q / R) *
          (1 / (q₀ * q) - R / (q₀ * N)) := hfactor.symm


/-- On a major arc centered at a reduced fraction a₀/q₀, every
different reduced fraction a/q with q ≤ R has its scaled circle
frequency bounded below by the uniform Farey gap. -/
theorem g4_major_arc_noncentral_scaled_frequency_lower_bound
    {a q a₀ q₀ : ℕ}
    (hq : 0 < q) (hq₀ : 0 < q₀)
    (ha : a < q) (ha₀ : a₀ < q₀)
    (hcop : Nat.Coprime a q) (hcop₀ : Nat.Coprime a₀ q₀)
    (hpair : (a, q) ≠ (a₀, q₀))
    (η N R β : ℝ)
    (hη : 0 < η) (hηle : η ≤ 1)
    (hR : 1 ≤ R) (hsize : 10 * R ^ 2 ≤ η * N)
    (hqR : (q : ℝ) ≤ R) (hq₀R : (q₀ : ℝ) ≤ R)
    (hβ : |β| ≤ R / ((q₀ : ℝ) * N)) :
    (9 / 10 : ℝ) * (η * N / R ^ 2) ≤
      (η * N * (q : ℝ) / R) *
        ‖((((a₀ : ℝ) / (q₀ : ℝ) -
              (a : ℝ) / (q : ℝ) + β) : ℝ) : UnitAddCircle)‖ := by
  have hqRpos : 0 < (q : ℝ) := by exact_mod_cast hq
  have hq₀Rpos : 0 < (q₀ : ℝ) := by exact_mod_cast hq₀
  have hshift := g4_farey_circle_separation_shifted
    hq hq₀ ha ha₀ hcop hcop₀ hpair β
  have hraw :
      1 / ((q₀ : ℝ) * (q : ℝ)) -
          R / ((q₀ : ℝ) * N) ≤
        ‖((((a₀ : ℝ) / (q₀ : ℝ) -
              (a : ℝ) / (q : ℝ) + β) : ℝ) : UnitAddCircle)‖ := by
    linarith [hshift, hβ]
  have hgap := g4_farey_scaled_gap_lower_bound
    η N R (q : ℝ) (q₀ : ℝ)
    hη hηle hR hsize hqRpos hq₀Rpos hqR hq₀R
  have hRpos : 0 < R := by linarith
  have hNpos : 0 < N := by nlinarith [hsize, hR]
  have hscale_nonneg : 0 ≤ η * N * (q : ℝ) / R := by
    positivity
  calc
    (9 / 10 : ℝ) * (η * N / R ^ 2) ≤
        (η * N * (q : ℝ) / R) *
          (1 / ((q₀ : ℝ) * (q : ℝ)) -
            R / ((q₀ : ℝ) * N)) := hgap
    _ ≤ (η * N * (q : ℝ) / R) *
          ‖((((a₀ : ℝ) / (q₀ : ℝ) -
                (a : ℝ) / (q : ℝ) + β) : ℝ) : UnitAddCircle)‖ :=
      mul_le_mul_of_nonneg_left hraw hscale_nonneg



/-- If a reduced Farey fraction is nearest to a real point on the
circle, every distinct reduced fraction is at least half the Farey
separation away from that point. -/
theorem g4_farey_circle_separation_of_nearest
    {a q a₀ q₀ : ℕ}
    (hq : 0 < q) (hq₀ : 0 < q₀)
    (ha : a < q) (ha₀ : a₀ < q₀)
    (hcop : Nat.Coprime a q) (hcop₀ : Nat.Coprime a₀ q₀)
    (hpair : (a, q) ≠ (a₀, q₀))
    (x : ℝ)
    (hnearest :
      ‖((((a₀ : ℝ) / (q₀ : ℝ) - x) : ℝ) : UnitAddCircle)‖ ≤
        ‖((((a : ℝ) / (q : ℝ) - x) : ℝ) : UnitAddCircle)‖) :
    (1 : ℝ) / (2 * (q₀ : ℝ) * (q : ℝ)) ≤
      ‖((((a : ℝ) / (q : ℝ) - x) : ℝ) : UnitAddCircle)‖ := by
  let c₀ : ℝ := (a₀ : ℝ) / (q₀ : ℝ)
  let c : ℝ := (a : ℝ) / (q : ℝ)
  have hsep :=
    g4_farey_circle_separation hq₀ hq ha₀ ha hcop₀ hcop hpair.symm
  have hnearest' :
      ‖((c₀ - x : ℝ) : UnitAddCircle)‖ ≤
        ‖((c - x : ℝ) : UnitAddCircle)‖ := by
    simpa [c₀, c] using hnearest
  have hnearestDist :
      dist (c₀ : UnitAddCircle) (x : UnitAddCircle) ≤
        dist (c : UnitAddCircle) (x : UnitAddCircle) := by
    simpa only [dist_eq_norm, AddCircle.coe_sub] using hnearest'
  have htriangleDist :
      dist (c₀ : UnitAddCircle) (c : UnitAddCircle) ≤
        dist (c₀ : UnitAddCircle) (x : UnitAddCircle) +
          dist (x : UnitAddCircle) (c : UnitAddCircle) :=
    dist_triangle _ _ _
  have htriangleDist' :
      dist (c₀ : UnitAddCircle) (c : UnitAddCircle) ≤
        2 * dist (c : UnitAddCircle) (x : UnitAddCircle) := by
    rw [dist_comm (x : UnitAddCircle) (c : UnitAddCircle)] at htriangleDist
    linarith [htriangleDist, hnearestDist]
  have hsep' :
      (1 : ℝ) / ((q₀ : ℝ) * (q : ℝ)) ≤
        dist (c₀ : UnitAddCircle) (c : UnitAddCircle) := by
    simpa only [dist_eq_norm, AddCircle.coe_sub] using hsep
  have hdenpos :
      0 < (q₀ : ℝ) * (q : ℝ) := by
    exact mul_pos (by exact_mod_cast hq₀) (by exact_mod_cast hq)
  have hseparated :
      (1 : ℝ) ≤
        2 * dist (c : UnitAddCircle) (x : UnitAddCircle) *
          ((q₀ : ℝ) * (q : ℝ)) := by
    have hsepMul := (div_le_iff₀ hdenpos).mp hsep'
    have htriangleMul :=
      mul_le_mul_of_nonneg_right htriangleDist' (le_of_lt hdenpos)
    calc
      1 ≤ dist (c₀ : UnitAddCircle) (c : UnitAddCircle) *
          ((q₀ : ℝ) * (q : ℝ)) := by
            simpa [mul_comm] using hsepMul
      _ ≤ 2 * dist (c : UnitAddCircle) (x : UnitAddCircle) *
          ((q₀ : ℝ) * (q : ℝ)) := by
            simpa [mul_assoc, mul_comm, mul_left_comm] using htriangleMul
  have hdenpos₂ :
      0 < 2 * (q₀ : ℝ) * (q : ℝ) :=
    mul_pos (mul_pos (by norm_num) (by exact_mod_cast hq₀))
      (by exact_mod_cast hq)
  have hdist :
      (1 : ℝ) / (2 * (q₀ : ℝ) * (q : ℝ)) ≤
        dist (c : UnitAddCircle) (x : UnitAddCircle) := by
    apply (div_le_iff₀ hdenpos₂).2
    calc
      1 ≤ 2 * dist (c : UnitAddCircle) (x : UnitAddCircle) *
          ((q₀ : ℝ) * (q : ℝ)) := hseparated
      _ = dist (c : UnitAddCircle) (x : UnitAddCircle) *
          (2 * (q₀ : ℝ) * (q : ℝ)) := by ring
  simpa only [dist_eq_norm, AddCircle.coe_sub, c] using hdist


/-- On the minor arcs, once a nearest Farey fraction is selected,
every other fraction has scaled circle frequency at least
\(\eta N/(2R^2)\). -/
theorem g4_minor_arc_noncentral_scaled_frequency_lower_bound
    {a q a₀ q₀ : ℕ}
    (hq : 0 < q) (hq₀ : 0 < q₀)
    (ha : a < q) (ha₀ : a₀ < q₀)
    (hcop : Nat.Coprime a q) (hcop₀ : Nat.Coprime a₀ q₀)
    (hpair : (a, q) ≠ (a₀, q₀))
    (η N R : ℝ)
    (hη : 0 < η) (hN : 0 < N) (hR : 1 ≤ R)
    (hqR : (q : ℝ) ≤ R) (hq₀R : (q₀ : ℝ) ≤ R)
    (x : ℝ)
    (hnearest :
      ‖((((a₀ : ℝ) / (q₀ : ℝ) - x) : ℝ) : UnitAddCircle)‖ ≤
        ‖((((a : ℝ) / (q : ℝ) - x) : ℝ) : UnitAddCircle)‖) :
    (1 / 2 : ℝ) * (η * N / R ^ 2) ≤
      (η * N * (q : ℝ) / R) *
        ‖((((a : ℝ) / (q : ℝ) - x) : ℝ) : UnitAddCircle)‖ := by
  have hqRpos : 0 < (q : ℝ) := by exact_mod_cast hq
  have hq₀Rpos : 0 < (q₀ : ℝ) := by exact_mod_cast hq₀
  have hRpos : 0 < R := by linarith
  have hηNpos : 0 < η * N := mul_pos hη hN
  have hdist :=
    g4_farey_circle_separation_of_nearest hq hq₀ ha ha₀ hcop hcop₀
      hpair x hnearest
  have hdenpos : 0 < 2 * R * (q₀ : ℝ) :=
    mul_pos (mul_pos (by norm_num) hRpos) hq₀Rpos
  have hdenle : 2 * R * (q₀ : ℝ) ≤ 2 * R ^ 2 := by
    nlinarith [hq₀R]
  have hcoeff :
      η * N / (2 * R ^ 2) ≤ η * N / (2 * R * (q₀ : ℝ)) :=
    div_le_div_of_nonneg_left (le_of_lt hηNpos) hdenpos hdenle
  have hscale :
      (η * N * (q : ℝ) / R) *
          (1 / (2 * (q₀ : ℝ) * (q : ℝ))) =
        η * N / (2 * R * (q₀ : ℝ)) := by
    field_simp [ne_of_gt hRpos, ne_of_gt hqRpos, ne_of_gt hq₀Rpos]
    <;> ring
  have hscale_nonneg : 0 ≤ η * N * (q : ℝ) / R := by positivity
  calc
    (1 / 2 : ℝ) * (η * N / R ^ 2) =
        η * N / (2 * R ^ 2) := by ring
    _ ≤ η * N / (2 * R * (q₀ : ℝ)) := hcoeff
    _ = (η * N * (q : ℝ) / R) *
          (1 / (2 * (q₀ : ℝ) * (q : ℝ))) := hscale.symm
    _ ≤ (η * N * (q : ℝ) / R) *
          ‖((((a : ℝ) / (q : ℝ) - x) : ℝ) : UnitAddCircle)‖ :=
      mul_le_mul_of_nonneg_left hdist hscale_nonneg


/-- The finite set of reduced Farey fractions with denominator at
most R, represented by numerator-denominator pairs (a,q). -/
def g4FareyPairs (R : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (R + 1)).product (Finset.range (R + 1))).filter
    (fun p => 0 < p.2 ∧ p.1 < p.2 ∧ Nat.Coprime p.1 p.2)

/-- The Farey set is nonempty for every positive cutoff: it contains 0/1. -/
theorem g4FareyPairs_nonempty {R : ℕ} (hR : 1 ≤ R) :
    (g4FareyPairs R).Nonempty := by
  refine ⟨(0, 1), ?_⟩
  simp [g4FareyPairs]
  omega

/-- Circle distance from a real number to a reduced rational point. -/
noncomputable def g4FareyDistance (x : ℝ) (p : ℕ × ℕ) : ℝ :=
  ‖((((p.1 : ℝ) / (p.2 : ℝ) - x) : ℝ) : UnitAddCircle)‖

/-- Every real point has a nearest reduced Farey fraction among the
finitely many fractions of denominator at most R. -/
theorem g4_exists_nearest_farey_fraction
    {R : ℕ} (hR : 1 ≤ R) (x : ℝ) :
    ∃ a₀ q₀ : ℕ,
      0 < q₀ ∧ q₀ ≤ R ∧ a₀ < q₀ ∧ Nat.Coprime a₀ q₀ ∧
        ∀ {a q : ℕ}, 0 < q → q ≤ R → a < q → Nat.Coprime a q →
          ‖((((a₀ : ℝ) / (q₀ : ℝ) - x) : ℝ) : UnitAddCircle)‖ ≤
            ‖((((a : ℝ) / (q : ℝ) - x) : ℝ) : UnitAddCircle)‖ := by
  obtain ⟨p, hp, hmin⟩ :=
    (g4FareyPairs R).exists_min_image (g4FareyDistance x)
      (g4FareyPairs_nonempty hR)
  have hp' := Finset.mem_filter.mp hp
  rcases Finset.mem_product.mp hp'.1 with ⟨hp₁, hp₂⟩
  have hpRange₁ : p.1 < R + 1 := by
    simpa [Finset.mem_range] using hp₁
  have hpRange₂ : p.2 < R + 1 := by
    simpa [Finset.mem_range] using hp₂
  have hpPos : 0 < p.2 := hp'.2.1
  have hpNum : p.1 < p.2 := hp'.2.2.1
  have hpCoprime : Nat.Coprime p.1 p.2 := hp'.2.2.2
  have hpDen : p.2 ≤ R := by omega
  refine ⟨p.1, p.2, hpPos, hpDen, hpNum, hpCoprime, ?_⟩
  intro a q hq hqR ha hcop
  have haRange : a < R + 1 := by omega
  have hqRange : q < R + 1 := by omega
  have hmem : (a, q) ∈ g4FareyPairs R := by
    change (a, q) ∈
      ((Finset.range (R + 1)).product (Finset.range (R + 1))).filter
        (fun p => 0 < p.2 ∧ p.1 < p.2 ∧ Nat.Coprime p.1 p.2)
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr haRange, Finset.mem_range.mpr hqRange⟩
    · exact ⟨hq, ha, hcop⟩
  have hmin' := hmin (a, q) hmem
  simpa [g4FareyDistance] using hmin'


/-! ### Exact integral moments of the actual fourth-order kernel -/

/-- The moment integrand of a dilated normalized bump is smooth. -/
theorem bumpPsiScaleMomentIntegrand_contDiff (a : ℝ) (r : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (bumpPsiScaleMomentIntegrand a r) := by
  have hpow :
      ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t ^ (2 * r)) :=
    (contDiff_id : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t)).pow (2 * r)
  change ContDiff ℝ (⊤ : ℕ∞)
    (fun t : ℝ => t ^ (2 * r) * bumpPsiScale a t)
  exact hpow.mul (bumpPsiScale_contDiff a)

/-- The dilated-bump moment integrands are integrable for the two
scales used in G₄. -/
theorem bumpPsiScaleMomentIntegrand_integrable (a : ℝ)
    (ha : 0 < a) (ha₂ : a ≤ 2) (r : ℕ) :
    MeasureTheory.Integrable (bumpPsiScaleMomentIntegrand a r) :=
  (bumpPsiScaleMomentIntegrand_contDiff a r).continuous.integrable_of_hasCompactSupport
    (bumpPsiScale_hasCompactSupport a ha ha₂).mul_left

/-- The even moments of the actual fourth-order kernel. -/
noncomputable def g4BumpEvenMoment (r : ℕ) : ℝ :=
  ∫ t : ℝ, g4BumpMomentIntegrand r t

/-- The integral moment of G₄ is the exact signed combination of the
scaled moments of the normalized base bump. -/
theorem g4_bumpEvenMoment_formula (r : ℕ) :
    g4BumpEvenMoment r =
      coeff₁ * (scale₁ ^ (2 * r) * bumpEvenMoment r) +
        coeff₂ * (scale₂ ^ (2 * r) * bumpEvenMoment r) := by
  have ha₁ : 0 < scale₁ := by norm_num [scale₁]
  have ha₂ : 0 < scale₂ := by norm_num [scale₂]
  have hb₁ : scale₁ ≤ 2 := by norm_num [scale₁]
  have hb₂ : scale₂ ≤ 2 := by norm_num [scale₂]
  have hi₁ :=
    bumpPsiScaleMomentIntegrand_integrable scale₁ ha₁ hb₁ r
  have hi₂ :=
    bumpPsiScaleMomentIntegrand_integrable scale₂ ha₂ hb₂ r
  have hpoint (t : ℝ) :
      g4BumpMomentIntegrand r t =
        coeff₁ * bumpPsiScaleMomentIntegrand scale₁ r t +
          coeff₂ * bumpPsiScaleMomentIntegrand scale₂ r t := by
    simp [g4BumpMomentIntegrand, g4Kernel, psiScale,
      bumpPsiScaleMomentIntegrand, bumpPsiScale, div_eq_mul_inv]
    ring
  calc
    g4BumpEvenMoment r =
        ∫ t : ℝ,
          (coeff₁ * bumpPsiScaleMomentIntegrand scale₁ r t +
            coeff₂ * bumpPsiScaleMomentIntegrand scale₂ r t) := by
      apply MeasureTheory.integral_congr_ae
      exact Filter.Eventually.of_forall hpoint
    _ =
        (∫ t : ℝ, coeff₁ * bumpPsiScaleMomentIntegrand scale₁ r t) +
          (∫ t : ℝ, coeff₂ * bumpPsiScaleMomentIntegrand scale₂ r t) :=
      MeasureTheory.integral_add (hi₁.const_mul coeff₁) (hi₂.const_mul coeff₂)
    _ =
        coeff₁ * (∫ t : ℝ, bumpPsiScaleMomentIntegrand scale₁ r t) +
          coeff₂ * (∫ t : ℝ, bumpPsiScaleMomentIntegrand scale₂ r t) := by
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    _ =
        coeff₁ * (scale₁ ^ (2 * r) * bumpEvenMoment r) +
          coeff₂ * (scale₂ ^ (2 * r) * bumpEvenMoment r) := by
      rw [bumpPsiScale_evenMoment scale₁ ha₁ r,
        bumpPsiScale_evenMoment scale₂ ha₂ r]

/-- G₄ has total mass one. -/
theorem g4_bump_mass : g4BumpEvenMoment 0 = 1 := by
  rw [g4_bumpEvenMoment_formula, bumpEvenMoment_zero]
  norm_num [coeff₁, coeff₂]

/-- G₄ has exact second-moment cancellation. -/
theorem g4_bump_second_moment : g4BumpEvenMoment 1 = 0 := by
  rw [g4_bumpEvenMoment_formula]
  norm_num [coeff₁, coeff₂, scale₁, scale₂]
  ring

/-- The fourth moment of G₄ is exactly -9 times the fourth moment of
the normalized base bump. -/
theorem g4_bump_fourth_moment :
    g4BumpEvenMoment 2 = -9 * bumpEvenMoment 2 := by
  rw [g4_bumpEvenMoment_formula]
  norm_num [coeff₁, coeff₂, scale₁, scale₂]
  ring



/-! ### Schwartz regularity and rapid Fourier decay -/

/-- The complex-valued Schwartz representative of the real kernel G₄. -/
noncomputable def g4BumpSchwartz : 𝓢(ℝ, ℂ) :=
  ((g4_bump_hasCompactSupport).comp_left rfl).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp g4_bump_contDiff)

/-- Every polynomially weighted Fourier transform of G₄ is bounded.
This is the rapid-decay estimate required in Research Note 0001. -/
theorem g4_bump_fourier_rapid_decay (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ ξ : ℝ, |ξ| ^ k * ‖(𝓕 g4BumpSchwartz) ξ‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := (𝓕 g4BumpSchwartz).decay k 0
  refine ⟨C, hC, fun ξ => ?_⟩
  simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hbound ξ



/-! ### Scaled and modulated Schwartz input for Poisson summation -/

/-- The scaled kernel G₄,T(t) = T⁻¹ G₄(t/T). -/
noncomputable def g4BumpScale (T t : ℝ) : ℝ :=
  T⁻¹ * g4Kernel bumpPsi (t / T)

/-- Scaling preserves smoothness. -/
theorem g4BumpScale_contDiff (T : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (g4BumpScale T) := by
  have harg :
      ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t / T) :=
    (contDiff_id : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t)).div_const T
  have hcomp :
      ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => g4Kernel bumpPsi (t / T)) :=
    g4_bump_contDiff.comp harg
  have hconst : ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ => T⁻¹) :=
    contDiff_const
  change ContDiff ℝ (⊤ : ℕ∞)
    (fun t : ℝ => T⁻¹ * g4Kernel bumpPsi (t / T))
  exact hconst.mul hcomp

/-- The actual fourth-order kernel vanishes on and outside the
closed support boundary. -/
theorem g4_bump_zero_of_abs_ge {t : ℝ}
    (ht : (7 / 4 : ℝ) ≤ |t|) :
    g4Kernel bumpPsi t = 0 := by
  have hs₁ : 0 < scale₁ := by norm_num [scale₁]
  have hs₂ : 0 < scale₂ := by norm_num [scale₂]
  have harg₁ : (7 / 8 : ℝ) ≤ |t / scale₁| := by
    rw [abs_div, abs_of_pos hs₁]
    apply (le_div_iff₀ hs₁).2
    calc
      (7 / 8 : ℝ) * scale₁ ≤ (7 / 8 : ℝ) * 2 := by
        gcongr <;> norm_num [scale₁]
      _ = 7 / 4 := by norm_num
      _ ≤ |t| := ht
  have harg₂ : (7 / 8 : ℝ) ≤ |t / scale₂| := by
    rw [abs_div, abs_of_pos hs₂]
    apply (le_div_iff₀ hs₂).2
    calc
      (7 / 8 : ℝ) * scale₂ = 7 / 4 := by norm_num [scale₂]
      _ ≤ |t| := ht
  have hz₁ := bumpPsi_zero_of_abs_ge harg₁
  have hz₂ := bumpPsi_zero_of_abs_ge harg₂
  unfold g4Kernel psiScale
  rw [hz₁, hz₂]
  norm_num

/-- The scaled kernel vanishes beyond its scaled support. -/
theorem g4BumpScale_zero_of_abs_ge (T : ℝ) (hT : 0 < T)
    {t : ℝ} (ht : (7 / 4 : ℝ) * T ≤ |t|) :
    g4BumpScale T t = 0 := by
  have hscaled : (7 / 4 : ℝ) ≤ |t / T| := by
    rw [abs_div, abs_of_pos hT]
    exact (le_div_iff₀ hT).2 ht
  simp [g4BumpScale, g4_bump_zero_of_abs_ge hscaled]
 
/-- The support of the scaled kernel lies in its compact scaled interval. -/
theorem g4BumpScale_support_subset (T : ℝ) (hT : 0 < T) :
    Function.support (g4BumpScale T) ⊆
      Set.Icc (-((7 / 4 : ℝ) * T)) ((7 / 4 : ℝ) * T) := by
  refine Function.support_subset_iff'.mpr ?_
  intro t htIcc
  have hnot :
      ¬ (-((7 / 4 : ℝ) * T) ≤ t ∧
        t ≤ (7 / 4 : ℝ) * T) := by
    simpa [Set.mem_Icc] using htIcc
  rcases not_and_or.mp hnot with hleft | hright
  · have hneg : t < -((7 / 4 : ℝ) * T) := lt_of_not_ge hleft
    have hlarge : (7 / 4 : ℝ) * T ≤ |t| := by
      rw [abs_of_neg (by nlinarith [hneg, hT])]
      linarith
    exact g4BumpScale_zero_of_abs_ge T hT hlarge
  · have hpos : (7 / 4 : ℝ) * T < t := lt_of_not_ge hright
    have hlarge : (7 / 4 : ℝ) * T ≤ |t| := by
      rw [abs_of_pos (by nlinarith [hpos, hT])]
      linarith
    exact g4BumpScale_zero_of_abs_ge T hT hlarge

/-- The scaled kernel has compact support. -/
theorem g4BumpScale_hasCompactSupport (T : ℝ) (hT : 0 < T) :
    HasCompactSupport (g4BumpScale T) :=
  HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc :
      IsCompact (Set.Icc (-((7 / 4 : ℝ) * T)) ((7 / 4 : ℝ) * T)))
    (g4BumpScale_support_subset T hT)

/-- The additive character e(βt) used in the Poisson formula. -/
noncomputable def g4BumpCharacter (β t : ℝ) : ℂ :=
  Complex.exp (↑(2 * Real.pi * β * t) * Complex.I)


/-- Additive characters multiply by adding their frequencies. -/
theorem g4BumpCharacter_add (β γ t : ℝ) :
    g4BumpCharacter β t * g4BumpCharacter γ t =
      g4BumpCharacter (β + γ) t := by
  simp only [g4BumpCharacter]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The modulated scaled kernel appearing on the left of Poisson summation. -/
noncomputable def g4BumpPoissonInput (T β t : ℝ) : ℂ :=
  g4BumpCharacter β t * Complex.ofReal (g4BumpScale T t)

/-- The modulated input is infinitely differentiable. -/
theorem g4BumpPoissonInput_contDiff (T β : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (g4BumpPoissonInput T β) := by
  have hreal :
      ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => 2 * Real.pi * β * t) := by
    fun_prop
  have hcast :
      ContDiff ℝ (⊤ : ℕ∞)
        (fun t : ℝ => Complex.ofReal (2 * Real.pi * β * t)) :=
    Complex.ofRealCLM.contDiff.comp hreal
  have harg :
      ContDiff ℝ (⊤ : ℕ∞)
        (fun t : ℝ => Complex.ofReal (2 * Real.pi * β * t) * Complex.I) :=
    hcast.mul contDiff_const
  have hchar :
      ContDiff ℝ (⊤ : ℕ∞)
        (fun t : ℝ =>
          Complex.exp (Complex.ofReal (2 * Real.pi * β * t) * Complex.I)) :=
    Complex.contDiff_exp.comp harg
  have hscale :
      ContDiff ℝ (⊤ : ℕ∞)
        (fun t : ℝ => Complex.ofReal (g4BumpScale T t)) :=
    Complex.ofRealCLM.contDiff.comp (g4BumpScale_contDiff T)
  change ContDiff ℝ (⊤ : ℕ∞)
    (fun t : ℝ =>
      g4BumpCharacter β t * Complex.ofReal (g4BumpScale T t))
  exact hchar.mul hscale

/-- Multiplication by the oscillatory character does not enlarge support. -/
theorem g4BumpPoissonInput_hasCompactSupport (T β : ℝ) (hT : 0 < T) :
    HasCompactSupport (g4BumpPoissonInput T β) := by
  have hscale :
      HasCompactSupport
        (fun t : ℝ => Complex.ofReal (g4BumpScale T t)) := by
    change HasCompactSupport (Complex.ofReal ∘ g4BumpScale T)
    exact (g4BumpScale_hasCompactSupport T hT).comp_left
      (g := Complex.ofReal) (by simp)
  change HasCompactSupport
    (fun t : ℝ =>
      g4BumpCharacter β t * Complex.ofReal (g4BumpScale T t))
  exact hscale.mul_left

/-- The modulated scaled kernel as an actual Schwartz function. -/
noncomputable def g4BumpPoissonSchwartz (T β : ℝ) (hT : 0 < T) :
    𝓢(ℝ, ℂ) :=
  (g4BumpPoissonInput_hasCompactSupport T β hT).toSchwartzMap
    (g4BumpPoissonInput_contDiff T β)

/-- Poisson summation for the modulated, scaled fourth-order kernel.
This is the exact sum identity; the frequency-shift identity is a
separate Fourier calculation. -/
theorem g4_bump_poisson_sum (T β : ℝ) (hT : 0 < T) :
    ∑' n : ℤ, g4BumpPoissonInput T β n =
      ∑' k : ℤ, 𝓕 (g4BumpPoissonSchwartz T β hT) k := by
  simpa [g4BumpPoissonSchwartz, g4BumpPoissonInput,
    g4BumpCharacter, g4BumpScale] using
      (SchwartzMap.tsum_eq_tsum_fourier
        (g4BumpPoissonSchwartz T β hT) 0)



/-! ### Differentiating the Fourier transform through the integral -/

/-- Complex moment integrands needed for differentiating the Fourier
transform under the integral sign. -/
noncomputable def g4BumpComplexMomentIntegrand (n : ℕ) (t : ℝ) : ℂ :=
  t ^ n • Complex.ofReal (g4Kernel bumpPsi t)

/-- Every complex moment integrand is smooth. -/
theorem g4BumpComplexMomentIntegrand_contDiff (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (g4BumpComplexMomentIntegrand n) := by
  have hpow :
      ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t ^ n) :=
    (contDiff_id : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t)).pow n
  have hreal :
      ContDiff ℝ (⊤ : ℕ∞)
        (fun t : ℝ => Complex.ofReal (g4Kernel bumpPsi t)) :=
    Complex.ofRealCLM.contDiff.comp g4_bump_contDiff
  change ContDiff ℝ (⊤ : ℕ∞)
    (fun t : ℝ => t ^ n • Complex.ofReal (g4Kernel bumpPsi t))
  exact hpow.smul hreal

/-- Every complex moment integrand is integrable because it has
compact support. -/
theorem g4BumpComplexMomentIntegrand_integrable (n : ℕ) :
    MeasureTheory.Integrable (g4BumpComplexMomentIntegrand n) := by
  have hsupp :
      HasCompactSupport
        (fun t : ℝ => Complex.ofReal (g4Kernel bumpPsi t)) :=
    g4_bump_hasCompactSupport.comp_left
      (g := Complex.ofReal) (by simp)
  have hcompact : HasCompactSupport (g4BumpComplexMomentIntegrand n) := by
    change HasCompactSupport
      (fun t : ℝ => t ^ n • Complex.ofReal (g4Kernel bumpPsi t))
    exact HasCompactSupport.smul_left (R := ℝ) (M := ℂ)
      (f := fun t : ℝ => t ^ n) hsupp
  exact (g4BumpComplexMomentIntegrand_contDiff n).continuous.integrable_of_hasCompactSupport
    hcompact

/-- The Fourier transform of the actual fourth-order kernel. -/
noncomputable def g4BumpFourier (ξ : ℝ) : ℂ :=
  𝓕 (fun t : ℝ => Complex.ofReal (g4Kernel bumpPsi t)) ξ



/-- The Fourier transform of G₄ is bounded by the L¹ norm of the
kernel, which is at most 25/7. -/
theorem g4BumpFourier_norm_le (ξ : ℝ) :
    ‖g4BumpFourier ξ‖ ≤ 25 / 7 := by
  rw [g4BumpFourier]
  calc
    ‖𝓕 (fun t : ℝ => Complex.ofReal (g4Kernel bumpPsi t)) ξ‖
        ≤ ∫ t : ℝ, ‖Complex.ofReal (g4Kernel bumpPsi t)‖ :=
      Real.norm_fourier_le_integral_norm _ _
    _ = ∫ t : ℝ, |g4Kernel bumpPsi t| := by simp
    _ ≤ 25 / 7 := g4_bump_L1_bound


/-- Exact Fourier scaling for the normalized dilation
\(G_{4,T}(t)=T^{-1}G_4(t/T)\), with the Fourier convention of the note. -/
theorem g4BumpScale_fourier (T ξ : ℝ) (hT : 0 < T) :
    𝓕 (fun t : ℝ => Complex.ofReal (g4BumpScale T t)) ξ =
      g4BumpFourier (T * ξ) := by
  rw [Real.fourier_real_eq_integral_exp_smul,
    g4BumpFourier, Real.fourier_real_eq_integral_exp_smul]
  let H : ℝ → ℂ := fun u =>
    Complex.exp (↑(-2 * Real.pi * (T * u) * ξ) * Complex.I) *
      Complex.ofReal (g4Kernel bumpPsi u)
  have hdiv (t : ℝ) : t / T = T⁻¹ * t := by
    rw [div_eq_mul_inv]
    ring
  have hmul (t : ℝ) : T * (T⁻¹ * t) = t := by
    calc
      T * (T⁻¹ * t) = (T * T⁻¹) * t := by ring
      _ = t := by rw [mul_inv_cancel₀ hT.ne', one_mul]
  have hmulComplex (t : ℝ) :
      (T : ℂ) * (((T⁻¹ : ℝ) : ℂ) * (t : ℂ)) = (t : ℂ) := by
    exact_mod_cast hmul t
  have hpoint (t : ℝ) :
      Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) •
          Complex.ofReal (g4BumpScale T t) =
        Complex.ofReal (T⁻¹) * H (T⁻¹ * t) := by
    simp only [g4BumpScale, smul_eq_mul, Complex.ofReal_mul, H]
    rw [hdiv t, hmulComplex t]
    ring
  have hchange :
      (∫ t : ℝ, H (T⁻¹ * t)) =
        |T| • ∫ u : ℝ, H u := by
    simpa using
      (MeasureTheory.Measure.integral_comp_inv_mul_left H T)
  calc
    (∫ t : ℝ,
      Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) •
        Complex.ofReal (g4BumpScale T t)) =
      ∫ t : ℝ, Complex.ofReal (T⁻¹) * H (T⁻¹ * t) := by
        apply MeasureTheory.integral_congr_ae
        exact Filter.Eventually.of_forall hpoint
    _ = Complex.ofReal (T⁻¹) * ∫ t : ℝ, H (T⁻¹ * t) := by
      rw [MeasureTheory.integral_const_mul]
    _ = Complex.ofReal (T⁻¹) * (|T| • ∫ u : ℝ, H u) := by
      rw [hchange]
    _ = ∫ u : ℝ, H u := by
      rw [abs_of_pos hT, Complex.real_smul, ← mul_assoc,
        ← Complex.ofReal_mul, inv_mul_cancel₀ hT.ne']
      simp
    _ = ∫ u : ℝ,
        Complex.exp (↑(-2 * Real.pi * u * (T * ξ)) * Complex.I) •
          Complex.ofReal (g4Kernel bumpPsi u) := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards with u
        simp only [H, smul_eq_mul]
        congr 1
        congr 1
        ring_nf


/-- Every iterated derivative of the Fourier transform is the Fourier
transform of the corresponding polynomially weighted kernel. -/
theorem g4BumpFourier_iteratedDeriv (n : ℕ) :
    iteratedDeriv n g4BumpFourier =
      𝓕 (fun t : ℝ =>
        (-2 * Real.pi * Complex.I * t) ^ n •
          Complex.ofReal (g4Kernel bumpPsi t)) := by
  change iteratedDeriv n
      (𝓕 (fun t : ℝ => Complex.ofReal (g4Kernel bumpPsi t))) = _
  exact Real.iteratedDeriv_fourier
    (f := fun t : ℝ => Complex.ofReal (g4Kernel bumpPsi t))
    (N := ⊤)
    (fun m hm => g4BumpComplexMomentIntegrand_integrable m)
    le_top



/-! ### Vanishing of odd moments by evenness -/

/-- The odd-moment integrand of the actual kernel. -/
noncomputable def g4BumpOddMomentIntegrand (r : ℕ) (t : ℝ) : ℝ :=
  t ^ (2 * r + 1) * g4Kernel bumpPsi t

/-- The odd-moment integrand is smooth. -/
theorem g4BumpOddMomentIntegrand_contDiff (r : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (g4BumpOddMomentIntegrand r) := by
  have hpow :
      ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t ^ (2 * r + 1)) :=
    (contDiff_id : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t)).pow (2 * r + 1)
  change ContDiff ℝ (⊤ : ℕ∞)
    (fun t : ℝ => t ^ (2 * r + 1) * g4Kernel bumpPsi t)
  exact hpow.mul g4_bump_contDiff

/-- Every odd-moment integrand is integrable. -/
theorem g4BumpOddMomentIntegrand_integrable (r : ℕ) :
    MeasureTheory.Integrable (g4BumpOddMomentIntegrand r) :=
  (g4BumpOddMomentIntegrand_contDiff r).continuous.integrable_of_hasCompactSupport
    g4_bump_hasCompactSupport.mul_left

/-- Every odd moment of the even fourth-order kernel vanishes. -/
theorem g4_bump_odd_moment (r : ℕ) :
    (∫ t : ℝ, g4BumpOddMomentIntegrand r t) = 0 := by
  let f : ℝ → ℝ := g4BumpOddMomentIntegrand r
  have hpow (t : ℝ) : (-t) ^ (2 * r + 1) = -(t ^ (2 * r + 1)) := by
    calc
      (-t) ^ (2 * r + 1) = (-t) ^ (2 * r) * (-t) := by
        rw [pow_succ]
      _ = t ^ (2 * r) * (-t) := by
        congr 1
        rw [pow_mul, show (-t) ^ 2 = t ^ 2 by ring, ← pow_mul]
      _ = -(t ^ (2 * r + 1)) := by
        rw [pow_succ]
        ring
  have hodd (t : ℝ) : f (-t) = -f t := by
    simp [f, g4BumpOddMomentIntegrand, hpow, g4_bump_even]
  have hreflect :
      (∫ t : ℝ, f (-t)) = ∫ t : ℝ, f t := by
    simpa [f] using
      (MeasureTheory.Measure.integral_comp_inv_mul_left f (-1 : ℝ))
  have hneg :
      (∫ t : ℝ, f (-t)) = -(∫ t : ℝ, f t) := by
    rw [← MeasureTheory.integral_neg]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with t
    exact hodd t
  have hzero : (∫ t : ℝ, f t) = 0 := by
    rw [← hreflect] at hneg
    linarith
  simpa [f, g4BumpOddMomentIntegrand] using hzero

/-- Fourier derivatives at zero are the corresponding complex moments. -/
theorem g4BumpFourier_iteratedDeriv_zero (n : ℕ) :
    iteratedDeriv n g4BumpFourier 0 =
      ∫ t : ℝ,
        (-2 * Real.pi * Complex.I * t) ^ n •
          Complex.ofReal (g4Kernel bumpPsi t) := by
  rw [g4BumpFourier_iteratedDeriv]
  rw [Real.fourier_eq]
  simp



/-! ### Real moments in all integer orders and Fourier jets -/

/-- The general real moment integrand of G₄. -/
noncomputable def g4BumpRealMomentIntegrand (n : ℕ) (t : ℝ) : ℝ :=
  t ^ n * g4Kernel bumpPsi t

/-- The general real moment integrand is smooth and compactly supported. -/
theorem g4BumpRealMomentIntegrand_contDiff (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (g4BumpRealMomentIntegrand n) := by
  have hpow :
      ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t ^ n) :=
    (contDiff_id : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t)).pow n
  change ContDiff ℝ (⊤ : ℕ∞)
    (fun t : ℝ => t ^ n * g4Kernel bumpPsi t)
  exact hpow.mul g4_bump_contDiff

theorem g4BumpRealMomentIntegrand_integrable (n : ℕ) :
    MeasureTheory.Integrable (g4BumpRealMomentIntegrand n) :=
  (g4BumpRealMomentIntegrand_contDiff n).continuous.integrable_of_hasCompactSupport
    g4_bump_hasCompactSupport.mul_left

/-- The n-th real moment of the actual kernel. -/
noncomputable def g4BumpRealMoment (n : ℕ) : ℝ :=
  ∫ t : ℝ, g4BumpRealMomentIntegrand n t

/-- Even real moments are exactly the moments already computed. -/
theorem g4BumpRealMoment_even (r : ℕ) :
    g4BumpRealMoment (2 * r) = g4BumpEvenMoment r := by
  rfl

/-- Odd real moments vanish because G₄ is even. -/
theorem g4BumpRealMoment_odd (r : ℕ) :
    g4BumpRealMoment (2 * r + 1) = 0 := by
  simpa [g4BumpRealMoment, g4BumpRealMomentIntegrand,
    g4BumpOddMomentIntegrand] using g4_bump_odd_moment r

/-- The n-th Fourier derivative at zero is the scalar Fourier
constant times the n-th real moment. -/
theorem g4BumpFourier_iteratedDeriv_zero_formula (n : ℕ) :
    iteratedDeriv n g4BumpFourier 0 =
      (-2 * Real.pi * Complex.I) ^ n *
        Complex.ofReal (g4BumpRealMoment n) := by
  rw [g4BumpFourier_iteratedDeriv_zero]
  have hpoint (t : ℝ) :
      (-2 * Real.pi * Complex.I * t) ^ n •
          Complex.ofReal (g4Kernel bumpPsi t) =
        (-2 * Real.pi * Complex.I) ^ n *
          Complex.ofReal (g4BumpRealMomentIntegrand n t) := by
    simp only [g4BumpRealMomentIntegrand, smul_eq_mul,
      Complex.ofReal_mul, mul_pow, Complex.ofReal_pow]
    ring
  calc
    (∫ t : ℝ,
      (-2 * Real.pi * Complex.I * t) ^ n •
        Complex.ofReal (g4Kernel bumpPsi t)) =
      ∫ t : ℝ,
        (-2 * Real.pi * Complex.I) ^ n *
          Complex.ofReal (g4BumpRealMomentIntegrand n t) := by
            apply MeasureTheory.integral_congr_ae
            exact Filter.Eventually.of_forall hpoint
    _ = (-2 * Real.pi * Complex.I) ^ n *
          ∫ t : ℝ, Complex.ofReal (g4BumpRealMomentIntegrand n t) := by
            rw [MeasureTheory.integral_const_mul]
    _ = (-2 * Real.pi * Complex.I) ^ n *
          Complex.ofReal (g4BumpRealMoment n) := by
            rw [integral_complex_ofReal, g4BumpRealMoment]

/-- The Fourier transform takes the value one at zero. -/
theorem g4BumpFourier_at_zero :
    g4BumpFourier 0 = 1 := by
  have hm : g4BumpRealMoment 0 = 1 := by
    rw [show (0 : ℕ) = 2 * 0 by norm_num,
      g4BumpRealMoment_even, g4_bump_mass]
  have h := g4BumpFourier_iteratedDeriv_zero_formula 0
  simpa only [iteratedDeriv_zero, pow_zero, one_mul, hm, Complex.ofReal_one] using h

/-- The first and third Fourier derivatives vanish at zero. -/
theorem g4BumpFourier_odd_jets_zero (r : ℕ) :
    iteratedDeriv (2 * r + 1) g4BumpFourier 0 = 0 := by
  rw [g4BumpFourier_iteratedDeriv_zero_formula,
    g4BumpRealMoment_odd]
  simp

/-- The second Fourier derivative vanishes at zero. -/
theorem g4BumpFourier_second_jet_zero :
    iteratedDeriv 2 g4BumpFourier 0 = 0 := by
  rw [g4BumpFourier_iteratedDeriv_zero_formula,
    show (2 : ℕ) = 2 * 1 by norm_num,
    g4BumpRealMoment_even, g4_bump_second_moment]
  simp

/-- The fourth Fourier derivative at zero is exactly
(-144π^4 μ_4), where μ₄ is the normalized bump's fourth moment. -/
theorem g4BumpFourier_fourth_jet :
    iteratedDeriv 4 g4BumpFourier 0 =
      Complex.ofReal (-(144 * Real.pi ^ 4) * bumpEvenMoment 2) := by
  have hm : g4BumpRealMoment 4 = g4BumpEvenMoment 2 := by
    simpa using (g4BumpRealMoment_even 2)
  rw [g4BumpFourier_iteratedDeriv_zero_formula, hm, g4_bump_fourth_moment]
  have hcoef : (-2 * Real.pi * Complex.I) ^ 4 =
      (16 : ℂ) * (Real.pi : ℂ) ^ 4 := by
    simp only [mul_pow]
    rw [show Complex.I ^ 4 = (1 : ℂ) by norm_num [Complex.I_sq]]
    norm_num
  rw [hcoef]
  push_cast
  ring_nf



/-! ### Smoothness and evenness of the Fourier transform -/

/-- The raw Fourier transform agrees with the Fourier transform in
Schwartz space. -/
theorem g4BumpFourier_eq_schwartz (ξ : ℝ) :
    g4BumpFourier ξ = (𝓕 g4BumpSchwartz : 𝓢(ℝ, ℂ)) ξ := by
  rw [g4BumpFourier, SchwartzMap.fourier_coe]
  rfl


/-- Away from the central integer frequency, rapid Fourier decay gives
a uniform pointwise bound with the expected distance factor.  This is
the individual-frequency estimate used before summing the Poisson tail. -/
theorem g4BumpFourier_off_center_decay
    (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T β : ℝ), 1 ≤ T → |β| ≤ 1 / 2 →
        ∀ k : ℤ, k ≠ 0 →
          ‖g4BumpFourier (T * ((k : ℝ) - β))‖ ≤
            C / (T * |(k : ℝ)| / 2) ^ m := by
  obtain ⟨C, hC, hdecay⟩ := g4_bump_fourier_rapid_decay m
  refine ⟨C, hC, fun T β hT hβ k hk => ?_⟩
  have hTpos : 0 < T := by linarith
  have hkabs : (1 : ℤ) ≤ |k| := by
    by_cases hkpos : 0 < k
    · rw [abs_of_pos hkpos]
      omega
    · have hkneg : k < 0 := by omega
      rw [abs_of_neg hkneg]
      omega
  have hkabsR : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast hkabs
  have htriangle :
      |(k : ℝ)| ≤ |(k : ℝ) - β| + |β| := by
    apply abs_le.mpr
    constructor
    · calc
        -(|(k : ℝ) - β| + |β|) =
            -|(k : ℝ) - β| + -|β| := by ring
        _ ≤ ((k : ℝ) - β) + β :=
          add_le_add (neg_abs_le _) (neg_abs_le _)
        _ = (k : ℝ) := by ring
    · calc
        (k : ℝ) = ((k : ℝ) - β) + β := by ring
        _ ≤ |(k : ℝ) - β| + |β| :=
          add_le_add (le_abs_self _) (le_abs_self _)
  have hdistance : |(k : ℝ)| / 2 ≤ |(k : ℝ) - β| := by
    nlinarith
  let x : ℝ := T * ((k : ℝ) - β)
  have hscaledDistance :=
    mul_le_mul_of_nonneg_left hdistance (le_of_lt hTpos)
  have hxlower : T * |(k : ℝ)| / 2 ≤ |x| := by
    dsimp [x]
    rw [abs_mul, abs_of_pos hTpos]
    nlinarith [hscaledDistance]
  have hdenpos : 0 < T * |(k : ℝ)| / 2 := by positivity
  have hxpos : 0 < |x| := lt_of_lt_of_le hdenpos hxlower
  have hpow : (T * |(k : ℝ)| / 2) ^ m ≤ |x| ^ m := by
    exact pow_le_pow_left₀ (le_of_lt hdenpos) hxlower m
  have hfourier :
      ‖g4BumpFourier x‖ = ‖(𝓕 g4BumpSchwartz) x‖ := by
    rw [g4BumpFourier_eq_schwartz]
  have hraw : |x| ^ m * ‖g4BumpFourier x‖ ≤ C := by
    simpa [hfourier] using hdecay x
  have hbound :
      ‖g4BumpFourier x‖ ≤ C / |x| ^ m := by
    exact (le_div_iff₀ (pow_pos hxpos m)).2 (by simpa [mul_comm] using hraw)
  have hcompare :
      C / |x| ^ m ≤ C / (T * |(k : ℝ)| / 2) ^ m :=
    div_le_div_of_nonneg_left (le_of_lt hC) (pow_pos hdenpos m) hpow
  simpa [x] using le_trans hbound hcompare


/-- The noncentral Fourier frequencies are absolutely summable.
The comparison is with the convergent integer p-series, with exponent
strictly larger than one. -/
theorem g4BumpFourier_off_center_summable
    (m : ℕ) (hm : 1 < m) (T β : ℝ)
    (hT : 1 ≤ T) (hβ : |β| ≤ 1 / 2) :
    Summable (fun k : ℤ =>
      if k = 0 then 0 else
        ‖g4BumpFourier (T * ((k : ℝ) - β))‖) := by
  obtain ⟨C, hC, hbound⟩ :=
    g4BumpFourier_off_center_decay m
  have hmR : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hTpos : 0 < T := by linarith
  have hmajor : Summable (fun k : ℤ =>
      C * (2 / T) ^ m * |(k : ℝ)| ^ (-(m : ℝ))) :=
    (Real.summable_abs_int_rpow hmR).mul_left _
  refine Summable.of_nonneg_of_le
    (f := fun k : ℤ => C * (2 / T) ^ m * |(k : ℝ)| ^ (-(m : ℝ)))
    (g := fun k : ℤ =>
      if k = 0 then 0 else
        ‖g4BumpFourier (T * ((k : ℝ) - β))‖) ?_ ?_ hmajor
  · intro k
    positivity
  · intro k
    by_cases hk : k = 0
    · simp [hk]
      positivity
    · have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
      have hkr : 0 < |(k : ℝ)| := abs_pos.mpr hkR
      have hfactor :
          C / (T * |(k : ℝ)| / 2) ^ m =
            C * (2 / T) ^ m * |(k : ℝ)| ^ (-(m : ℝ)) := by
        rw [Real.rpow_neg hkr.le, Real.rpow_natCast]
        field_simp [ne_of_gt hTpos, ne_of_gt hkr]
        have hbase :
            (T * |(k : ℝ)| / 2) * (2 / T) = |(k : ℝ)| := by
          field_simp [ne_of_gt hTpos]
          <;> ring
        calc
          |(k : ℝ)| ^ m =
              ((T * |(k : ℝ)| / 2) * (2 / T)) ^ m := by rw [hbase]
          _ = (T * |(k : ℝ)| / 2) ^ m * (2 / T) ^ m := by rw [mul_pow]
      simpa only [if_neg hk] using
        (hbound T β hT hβ k hk).trans_eq hfactor


/-- Quantitative bound for the total absolute mass of all noncentral
Fourier frequencies. The constant is independent of T and β. -/
theorem g4BumpFourier_off_center_tsum_bound
    (m : ℕ) (hm : 1 < m) (T β : ℝ)
    (hT : 1 ≤ T) (hβ : |β| ≤ 1 / 2) :
    ∃ D : ℝ, 0 < D ∧
      (∑' k : ℤ,
        if k = 0 then 0 else
          ‖g4BumpFourier (T * ((k : ℝ) - β))‖) ≤
        D * (2 / T) ^ m := by
  obtain ⟨C, hC, hpoint⟩ :=
    g4BumpFourier_off_center_decay m
  have hmR : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hTpos : 0 < T := by linarith
  have hseries : Summable (fun k : ℤ =>
      |(k : ℝ)| ^ (-(m : ℝ))) :=
    Real.summable_abs_int_rpow hmR
  have hmajor : Summable (fun k : ℤ =>
      C * (2 / T) ^ m * |(k : ℝ)| ^ (-(m : ℝ))) :=
    hseries.mul_left (C * (2 / T) ^ m)
  have hsum : Summable (fun k : ℤ =>
      if k = 0 then 0 else
        ‖g4BumpFourier (T * ((k : ℝ) - β))‖) :=
    g4BumpFourier_off_center_summable m hm T β hT hβ
  have hpointwise : ∀ k : ℤ,
      (if k = 0 then 0 else
        ‖g4BumpFourier (T * ((k : ℝ) - β))‖) ≤
          C * (2 / T) ^ m * |(k : ℝ)| ^ (-(m : ℝ)) := by
    intro k
    by_cases hk : k = 0
    · simp [hk]
      positivity
    · have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
      have hkr : 0 < |(k : ℝ)| := abs_pos.mpr hkR
      have hfactor :
          C / (T * |(k : ℝ)| / 2) ^ m =
            C * (2 / T) ^ m * |(k : ℝ)| ^ (-(m : ℝ)) := by
        rw [Real.rpow_neg hkr.le, Real.rpow_natCast]
        field_simp [ne_of_gt hTpos, ne_of_gt hkr]
        have hbase :
            (T * |(k : ℝ)| / 2) * (2 / T) = |(k : ℝ)| := by
          field_simp [ne_of_gt hTpos]
          <;> ring
        calc
          |(k : ℝ)| ^ m =
              ((T * |(k : ℝ)| / 2) * (2 / T)) ^ m := by rw [hbase]
          _ = (T * |(k : ℝ)| / 2) ^ m * (2 / T) ^ m := by rw [mul_pow]
      simpa only [if_neg hk] using
        (hpoint T β hT hβ k hk).trans_eq hfactor
  have hsum_le : (∑' k : ℤ,
      if k = 0 then 0 else
        ‖g4BumpFourier (T * ((k : ℝ) - β))‖) ≤
      ∑' k : ℤ, C * (2 / T) ^ m * |(k : ℝ)| ^ (-(m : ℝ)) :=
    hsum.tsum_le_tsum hpointwise hmajor
  let S : ℝ := ∑' k : ℤ, |(k : ℝ)| ^ (-(m : ℝ))
  have hS_nonneg : 0 ≤ S := by
    dsimp [S]
    exact tsum_nonneg fun k => Real.rpow_nonneg (abs_nonneg _) _
  have hsum_factor :
      (∑' k : ℤ, C * (2 / T) ^ m * |(k : ℝ)| ^ (-(m : ℝ))) =
        C * (2 / T) ^ m * S := by
    dsimp [S]
    simpa [mul_assoc] using
      hseries.tsum_mul_left (C * (2 / T) ^ m)
  let D : ℝ := C * (S + 1)
  have hDpos : 0 < D := by
    dsimp [D]
    exact mul_pos hC (by linarith)
  refine ⟨D, hDpos, ?_⟩
  calc
    (∑' k : ℤ,
      if k = 0 then 0 else
        ‖g4BumpFourier (T * ((k : ℝ) - β))‖)
        ≤ ∑' k : ℤ, C * (2 / T) ^ m * |(k : ℝ)| ^ (-(m : ℝ)) :=
      hsum_le
    _ = C * (2 / T) ^ m * S := hsum_factor
    _ ≤ D * (2 / T) ^ m := by
      dsimp [D]
      have hscale : 0 ≤ C * (2 / T) ^ m := by positivity
      have hSle : S ≤ S + 1 := by linarith
      calc
        C * (2 / T) ^ m * S ≤
            C * (2 / T) ^ m * (S + 1) :=
          mul_le_mul_of_nonneg_left hSle hscale
        _ = C * (S + 1) * (2 / T) ^ m := by ring


/-- A single constant controls the total noncentral Poisson tail for
all scales T ≥ 1 and all centered frequencies |β| ≤ 1/2. -/
theorem g4BumpFourier_off_center_tsum_uniform_bound
    (m : ℕ) (hm : 1 < m) :
    ∃ D : ℝ, 0 < D ∧
      ∀ (T β : ℝ), 1 ≤ T → |β| ≤ 1 / 2 →
        (∑' k : ℤ,
          if k = 0 then 0 else
            ‖g4BumpFourier (T * ((k : ℝ) - β))‖) ≤
          D * (2 / T) ^ m := by
  obtain ⟨C, hC, hpoint⟩ :=
    g4BumpFourier_off_center_decay m
  have hmR : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hseries : Summable (fun k : ℤ =>
      |(k : ℝ)| ^ (-(m : ℝ))) :=
    Real.summable_abs_int_rpow hmR
  let S : ℝ := ∑' k : ℤ, |(k : ℝ)| ^ (-(m : ℝ))
  have hS_nonneg : 0 ≤ S := by
    dsimp [S]
    exact tsum_nonneg fun k => Real.rpow_nonneg (abs_nonneg _) _
  let D : ℝ := C * (S + 1)
  have hDpos : 0 < D := by
    dsimp [D]
    exact mul_pos hC (by linarith)
  refine ⟨D, hDpos, fun T β hT hβ => ?_⟩
  have hTpos : 0 < T := by linarith
  have hmajor : Summable (fun k : ℤ =>
      C * (2 / T) ^ m * |(k : ℝ)| ^ (-(m : ℝ))) :=
    hseries.mul_left (C * (2 / T) ^ m)
  have hsum : Summable (fun k : ℤ =>
      if k = 0 then 0 else
        ‖g4BumpFourier (T * ((k : ℝ) - β))‖) :=
    g4BumpFourier_off_center_summable m hm T β hT hβ
  have hpointwise : ∀ k : ℤ,
      (if k = 0 then 0 else
        ‖g4BumpFourier (T * ((k : ℝ) - β))‖) ≤
          C * (2 / T) ^ m * |(k : ℝ)| ^ (-(m : ℝ)) := by
    intro k
    by_cases hk : k = 0
    · simp [hk]
      positivity
    · have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
      have hkr : 0 < |(k : ℝ)| := abs_pos.mpr hkR
      have hfactor :
          C / (T * |(k : ℝ)| / 2) ^ m =
            C * (2 / T) ^ m * |(k : ℝ)| ^ (-(m : ℝ)) := by
        rw [Real.rpow_neg hkr.le, Real.rpow_natCast]
        field_simp [ne_of_gt hTpos, ne_of_gt hkr]
        have hbase :
            (T * |(k : ℝ)| / 2) * (2 / T) = |(k : ℝ)| := by
          field_simp [ne_of_gt hTpos]
          <;> ring
        calc
          |(k : ℝ)| ^ m =
              ((T * |(k : ℝ)| / 2) * (2 / T)) ^ m := by rw [hbase]
          _ = (T * |(k : ℝ)| / 2) ^ m * (2 / T) ^ m := by rw [mul_pow]
      simpa only [if_neg hk] using
        (hpoint T β hT hβ k hk).trans_eq hfactor
  have hsum_le : (∑' k : ℤ,
      if k = 0 then 0 else
        ‖g4BumpFourier (T * ((k : ℝ) - β))‖) ≤
      ∑' k : ℤ, C * (2 / T) ^ m * |(k : ℝ)| ^ (-(m : ℝ)) :=
    hsum.tsum_le_tsum hpointwise hmajor
  have hsum_factor :
      (∑' k : ℤ, C * (2 / T) ^ m * |(k : ℝ)| ^ (-(m : ℝ))) =
        C * (2 / T) ^ m * S := by
    dsimp [S]
    simpa [mul_assoc] using
      hseries.tsum_mul_left (C * (2 / T) ^ m)
  calc
    (∑' k : ℤ,
      if k = 0 then 0 else
        ‖g4BumpFourier (T * ((k : ℝ) - β))‖)
        ≤ ∑' k : ℤ, C * (2 / T) ^ m * |(k : ℝ)| ^ (-(m : ℝ)) :=
      hsum_le
    _ = C * (2 / T) ^ m * S := hsum_factor
    _ ≤ D * (2 / T) ^ m := by
      dsimp [D]
      have hscale : 0 ≤ C * (2 / T) ^ m := by positivity
      have hSle : S ≤ S + 1 := by linarith
      calc
        C * (2 / T) ^ m * S ≤
            C * (2 / T) ^ m * (S + 1) :=
          mul_le_mul_of_nonneg_left hSle hscale
        _ = C * (S + 1) * (2 / T) ^ m := by ring


/-- The Fourier transform of G₄ is infinitely differentiable. -/
theorem g4BumpFourier_contDiff :
    ContDiff ℝ (⊤ : ℕ∞) g4BumpFourier := by
  let F : 𝓢(ℝ, ℂ) := 𝓕 g4BumpSchwartz
  have heq : g4BumpFourier = fun ξ : ℝ => F ξ := by
    funext ξ
    exact g4BumpFourier_eq_schwartz ξ
  rw [heq]
  exact F.smooth ⊤

/-- The Fourier transform of a real even kernel is even. -/
theorem g4BumpFourier_even (ξ : ℝ) :
    g4BumpFourier (-ξ) = g4BumpFourier ξ := by
  change
    𝓕 (fun t : ℝ => Complex.ofReal (g4Kernel bumpPsi t)) (-ξ) =
      𝓕 (fun t : ℝ => Complex.ofReal (g4Kernel bumpPsi t)) ξ
  rw [Real.fourier_real_eq_integral_exp_smul,
    Real.fourier_real_eq_integral_exp_smul]
  let f : ℝ → ℂ := fun t =>
    Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) *
      Complex.ofReal (g4Kernel bumpPsi t)
  have hchange :
      (∫ t : ℝ, f (-t)) = ∫ t : ℝ, f t := by
    simpa [f] using
      (MeasureTheory.Measure.integral_comp_inv_mul_left f (-1 : ℝ))
  calc
    (∫ t : ℝ,
      Complex.exp (↑(-2 * Real.pi * t * (-ξ)) * Complex.I) •
        Complex.ofReal (g4Kernel bumpPsi t)) =
      ∫ t : ℝ, f (-t) := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards with t
        simp [f, smul_eq_mul, g4_bump_even]
    _ = ∫ t : ℝ, f t := hchange
    _ = ∫ t : ℝ,
        Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) •
          Complex.ofReal (g4Kernel bumpPsi t) := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards with t
        simp [f, smul_eq_mul]



/-! ### The fourth-order Fourier expansion with a sixth-order remainder -/

/-- The degree-five Taylor polynomial of the Fourier transform at
zero is exactly its fourth-order term. -/
theorem g4BumpFourier_taylorPolynomial (x : ℝ) :
    taylorWithinEval g4BumpFourier 5 (Set.Icc (0 : ℝ) 1) 0 x =
      Complex.ofReal
        (1 - 6 * Real.pi ^ 4 * bumpEvenMoment 2 * x ^ 4) := by
  have hs : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) :=
    uniqueDiffOn_Icc (by norm_num)
  have hwithin (k : ℕ) :
      iteratedDerivWithin k g4BumpFourier (Set.Icc (0 : ℝ) 1) 0 =
        iteratedDeriv k g4BumpFourier 0 :=
    iteratedDerivWithin_eq_iteratedDeriv hs
      ((g4BumpFourier_contDiff.of_le (by simp)).contDiffAt)
      (by simp)
  have h1 : deriv g4BumpFourier 0 = 0 := by
    simpa using (g4BumpFourier_odd_jets_zero 0)
  have h3 : iteratedDeriv 3 g4BumpFourier 0 = 0 := by
    simpa using (g4BumpFourier_odd_jets_zero 1)
  have h5 : iteratedDeriv 5 g4BumpFourier 0 = 0 := by
    simpa using (g4BumpFourier_odd_jets_zero 2)
  rw [taylor_within_apply]
  simp_rw [hwithin]
  simp [Finset.sum_range_succ, g4BumpFourier_at_zero, h1, h3, h5,
    g4BumpFourier_second_jet_zero, g4BumpFourier_fourth_jet]
  ring_nf

/-- On the unit interval, the fourth-order Fourier expansion has a
uniform sixth-order remainder. -/
theorem g4BumpFourier_taylor_remainder_bound :
    ∃ C : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ‖g4BumpFourier x -
        Complex.ofReal
          (1 - 6 * Real.pi ^ 4 * bumpEvenMoment 2 * x ^ 4)‖ ≤
        C * x ^ 6 := by
  have hcont : ContDiffOn ℝ 6 g4BumpFourier (Set.Icc (0 : ℝ) 1) :=
    (g4BumpFourier_contDiff.of_le (by simp)).contDiffOn
  obtain ⟨C, hC⟩ := exists_taylor_mean_remainder_bound (n := 5) hcont
  refine ⟨C, fun x hx => ?_⟩
  have hBound :
      ‖g4BumpFourier x -
        taylorWithinEval g4BumpFourier 5
          (Set.Icc (0 : ℝ) 1) 0 x‖ ≤ C * x ^ 6 := by
    simpa [sub_zero] using hC x hx
  rw [g4BumpFourier_taylorPolynomial] at hBound
  simpa using hBound

/-- Since G₄ is even, its Fourier expansion holds for both signs of
the frequency. -/
theorem g4BumpFourier_taylor_small_frequency :
    ∃ C : ℝ, ∀ ξ : ℝ, |ξ| ≤ 1 →
      ‖g4BumpFourier ξ -
        Complex.ofReal
          (1 - 6 * Real.pi ^ 4 * bumpEvenMoment 2 * ξ ^ 4)‖ ≤
        C * |ξ| ^ 6 := by
  obtain ⟨C, hC⟩ := g4BumpFourier_taylor_remainder_bound
  refine ⟨C, fun ξ hξ => ?_⟩
  have hmem : |ξ| ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨abs_nonneg ξ, hξ⟩
  have hF : g4BumpFourier ξ = g4BumpFourier |ξ| := by
    by_cases h : 0 ≤ ξ
    · rw [abs_of_nonneg h]
    · have hneg : ξ < 0 := lt_of_not_ge h
      rw [abs_of_neg hneg]
      exact (g4BumpFourier_even ξ).symm
  have hpow : |ξ| ^ 4 = ξ ^ 4 := by
    by_cases h : 0 ≤ ξ
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h), neg_pow]
      norm_num
  calc
    ‖g4BumpFourier ξ -
        Complex.ofReal
          (1 - 6 * Real.pi ^ 4 * bumpEvenMoment 2 * ξ ^ 4)‖ =
      ‖g4BumpFourier |ξ| -
        Complex.ofReal
          (1 - 6 * Real.pi ^ 4 * bumpEvenMoment 2 * |ξ| ^ 4)‖ := by
            rw [hF, hpow]
    _ ≤ C * |ξ| ^ 6 := hC |ξ| hmem



/-- The fourth-order cancellation implies the stated quartic small-frequency
bound for the Fourier transform. -/
theorem g4BumpFourier_quartic_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : ℝ, |ξ| ≤ 1 →
      ‖g4BumpFourier ξ - 1‖ ≤ C * |ξ| ^ 4 := by
  obtain ⟨C₀, hC₀⟩ := g4BumpFourier_taylor_small_frequency
  let C := max C₀ 0 + |6 * Real.pi ^ 4 * bumpEvenMoment 2|
  refine ⟨C, by positivity, fun ξ hξ => ?_⟩
  have hxi4 : 0 ≤ |ξ| ^ 4 := by positivity
  have hxi6le : |ξ| ^ 6 ≤ |ξ| ^ 4 := by
    calc
      |ξ| ^ 6 = |ξ| ^ 4 * |ξ| ^ 2 := by ring
      _ ≤ |ξ| ^ 4 * 1 := by
        gcongr
        nlinarith [abs_nonneg ξ, hξ]
      _ = |ξ| ^ 4 := by ring
  have hC₀' : C₀ ≤ max C₀ 0 := le_max_left _ _
  have hxi6 : 0 ≤ |ξ| ^ 6 := by positivity
  have hTaylor :
      ‖g4BumpFourier ξ -
        Complex.ofReal
          (1 - 6 * Real.pi ^ 4 * bumpEvenMoment 2 * ξ ^ 4)‖
        ≤ max C₀ 0 * |ξ| ^ 6 := by
    calc
      _ ≤ C₀ * |ξ| ^ 6 := hC₀ ξ hξ
      _ ≤ max C₀ 0 * |ξ| ^ 6 :=
        mul_le_mul_of_nonneg_right hC₀' hxi6
  have hlead :
      ‖Complex.ofReal
          (1 - 6 * Real.pi ^ 4 * bumpEvenMoment 2 * ξ ^ 4) - 1‖
        ≤ |6 * Real.pi ^ 4 * bumpEvenMoment 2| * |ξ| ^ 4 := by
    have hcast :
        Complex.ofReal
            (1 - 6 * Real.pi ^ 4 * bumpEvenMoment 2 * ξ ^ 4) - (1 : ℂ) =
          Complex.ofReal
            ((1 - 6 * Real.pi ^ 4 * bumpEvenMoment 2 * ξ ^ 4) - 1) := by
      simp
    rw [hcast, Complex.norm_real]
    have hsub :
        (1 - 6 * Real.pi ^ 4 * bumpEvenMoment 2 * ξ ^ 4) - 1 =
          -(6 * Real.pi ^ 4 * bumpEvenMoment 2 * ξ ^ 4) := by ring
    rw [hsub]
    simp [abs_mul, abs_pow]
  calc
    ‖g4BumpFourier ξ - 1‖ ≤
        ‖g4BumpFourier ξ -
          Complex.ofReal
            (1 - 6 * Real.pi ^ 4 * bumpEvenMoment 2 * ξ ^ 4)‖ +
        ‖Complex.ofReal
          (1 - 6 * Real.pi ^ 4 * bumpEvenMoment 2 * ξ ^ 4) - 1‖ := by
            calc
              _ = ‖(g4BumpFourier ξ -
                  Complex.ofReal
                    (1 - 6 * Real.pi ^ 4 * bumpEvenMoment 2 * ξ ^ 4)) +
                  (Complex.ofReal
                    (1 - 6 * Real.pi ^ 4 * bumpEvenMoment 2 * ξ ^ 4) - 1)‖ := by
                      congr 1
                      ring
              _ ≤ _ := norm_add_le _ _
    _ ≤ max C₀ 0 * |ξ| ^ 6 +
          |6 * Real.pi ^ 4 * bumpEvenMoment 2| * |ξ| ^ 4 :=
      add_le_add hTaylor hlead
    _ ≤ C * |ξ| ^ 4 := by
      dsimp [C]
      calc
        max C₀ 0 * |ξ| ^ 6 +
            |6 * Real.pi ^ 4 * bumpEvenMoment 2| * |ξ| ^ 4
            ≤ max C₀ 0 * |ξ| ^ 4 +
                |6 * Real.pi ^ 4 * bumpEvenMoment 2| * |ξ| ^ 4 := by
                  exact add_le_add
                    (mul_le_mul_of_nonneg_left hxi6le (le_max_right _ _))
                    le_rfl
        _ = (max C₀ 0 + |6 * Real.pi ^ 4 * bumpEvenMoment 2|) *
              |ξ| ^ 4 := by ring


/-- On the central major arc, the central Fourier frequency is at
distance at most η from zero, so the fourth-order cancellation gives
an O(η⁴) error from its unit main term. -/
theorem g4_major_arc_central_fourier_quartic_bound
    (η N R q₀ β : ℝ)
    (hη : 0 < η) (hηle : η ≤ 1)
    (hR : 1 ≤ R) (hsize : 10 * R ^ 2 ≤ η * N)
    (hq₀ : 0 < q₀) (hq₀R : q₀ ≤ R)
    (hβ : |β| ≤ R / (q₀ * N)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ‖g4BumpFourier ((η * N * q₀ / R) * |β|) - 1‖ ≤ C * η ^ 4 := by
  obtain ⟨C, hC, hquartic⟩ := g4BumpFourier_quartic_bound
  have hRpos : 0 < R := by linarith
  have hNpos : 0 < N := by nlinarith [hsize, hR]
  have hq₀Npos : 0 < q₀ * N := mul_pos hq₀ hNpos
  have hTpos : 0 < η * N * q₀ / R := by
    exact div_pos (mul_pos (mul_pos hη hNpos) hq₀) hRpos
  have hfreq_nonneg :
      0 ≤ (η * N * q₀ / R) * |β| :=
    mul_nonneg (le_of_lt hTpos) (abs_nonneg β)
  have hfreq_le :
      (η * N * q₀ / R) * |β| ≤ η := by
    calc
      (η * N * q₀ / R) * |β| ≤
          (η * N * q₀ / R) * (R / (q₀ * N)) :=
        mul_le_mul_of_nonneg_left hβ (le_of_lt hTpos)
      _ = η := by
        field_simp [ne_of_gt hRpos, ne_of_gt hq₀, ne_of_gt hNpos]
        <;> ring
  have hfreq_abs_le :
      |((η * N * q₀ / R) * |β|)| ≤ 1 := by
    rw [abs_of_nonneg hfreq_nonneg]
    linarith
  have hpow :
      ((η * N * q₀ / R) * |β|) ^ 4 ≤ η ^ 4 :=
    pow_le_pow_left₀ hfreq_nonneg hfreq_le 4
  refine ⟨C, hC, ?_⟩
  calc
    ‖g4BumpFourier ((η * N * q₀ / R) * |β|) - 1‖ ≤
        C * |((η * N * q₀ / R) * |β|)| ^ 4 :=
      hquartic _ hfreq_abs_le
    _ = C * ((η * N * q₀ / R) * |β|) ^ 4 := by
      rw [abs_of_nonneg hfreq_nonneg]
    _ ≤ C * η ^ 4 :=
      mul_le_mul_of_nonneg_left hpow hC



/-! ### Exact frequency shift for the modulated Poisson input -/

/-- Modulation by the additive character shifts the Fourier variable by
\(\beta\), with the sign fixed by the note's Fourier convention. -/
theorem g4BumpPoissonInput_fourier_shift (T β ξ : ℝ) :
    𝓕 (g4BumpPoissonInput T β) ξ =
      𝓕 (fun t : ℝ => Complex.ofReal (g4BumpScale T t)) (ξ - β) := by
  rw [Real.fourier_real_eq_integral_exp_smul,
    Real.fourier_real_eq_integral_exp_smul]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with t
  simp only [g4BumpPoissonInput, g4BumpCharacter, smul_eq_mul]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 1
  push_cast
  ring_nf

/-- The Fourier transform of the modulated Schwartz input is exactly
\(\widehat G_4(T(k-\beta))\). -/
theorem g4BumpPoissonSchwartz_fourier (T β : ℝ) (hT : 0 < T) (k : ℤ) :
    (𝓕 (g4BumpPoissonSchwartz T β hT) : 𝓢(ℝ, ℂ)) k =
      g4BumpFourier (T * ((k : ℝ) - β)) := by
  have hcoe :
      (𝓕 (g4BumpPoissonSchwartz T β hT) : 𝓢(ℝ, ℂ)) (k : ℝ) =
        𝓕 (g4BumpPoissonInput T β) (k : ℝ) := by
    rw [g4BumpPoissonSchwartz, SchwartzMap.fourier_coe]
    rfl
  calc
    (𝓕 (g4BumpPoissonSchwartz T β hT) : 𝓢(ℝ, ℂ)) k =
        𝓕 (g4BumpPoissonInput T β) (k : ℝ) := hcoe
    _ = 𝓕 (fun t : ℝ => Complex.ofReal (g4BumpScale T t))
          ((k : ℝ) - β) :=
      g4BumpPoissonInput_fourier_shift T β (k : ℝ)
    _ = g4BumpFourier (T * ((k : ℝ) - β)) :=
      g4BumpScale_fourier T ((k : ℝ) - β) hT

/-- Exact Poisson summation in the frequency-shifted form stated in
Research Note 0001. -/
theorem g4_bump_poisson_exact (T β : ℝ) (hT : 0 < T) :
    ∑' n : ℤ, g4BumpPoissonInput T β n =
      ∑' k : ℤ, g4BumpFourier (T * ((k : ℝ) - β)) := by
  rw [g4_bump_poisson_sum T β hT]
  apply tsum_congr
  intro k
  exact g4BumpPoissonSchwartz_fourier T β hT k


/-- The noncentral terms in the Poisson formula contribute a uniformly
rapidly decaying error.  Consequently the full Poisson sum is its
central Fourier frequency plus an error of arbitrary polynomial order. -/
theorem g4_bump_poisson_central_frequency_bound
    (m : ℕ) (hm : 1 < m) (T β : ℝ)
    (hT : 1 ≤ T) (hβ : |β| ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧
      ‖(∑' n : ℤ, g4BumpPoissonInput T β n) -
          g4BumpFourier (T * |β|)‖ ≤ C / T ^ m := by
  have hTpos : 0 < T := by linarith
  obtain ⟨D, hD, hD_bound⟩ :=
    g4BumpFourier_off_center_tsum_bound m hm T β hT hβ
  let F : ℤ → ℂ := fun k =>
    g4BumpFourier (T * ((k : ℝ) - β))
  let central : ℤ → ℂ := fun k => if k = 0 then F k else 0
  let tail : ℤ → ℂ := fun k => if k = 0 then 0 else F k
  have hcentral : HasSum central (F 0) := by
    refine hasSum_single (α := ℂ) (0 : ℤ) ?_
    intro k hk
    simp [central, hk]
  have htail_norm : Summable (fun k : ℤ => ‖tail k‖) := by
    exact (g4BumpFourier_off_center_summable m hm T β hT hβ).congr fun k => by
      by_cases hk : k = 0 <;> simp [tail, F, hk]
  have htail : Summable tail := Summable.of_norm htail_norm
  have hsplit (k : ℤ) : F k = central k + tail k := by
    by_cases hk : k = 0 <;> simp [central, tail, hk]
  have hfourier_sum :
      (∑' k : ℤ, F k) = F 0 + ∑' k : ℤ, tail k := by
    calc
      (∑' k : ℤ, F k) =
          ∑' k : ℤ, (central k + tail k) :=
        tsum_congr fun k => hsplit k
      _ = (∑' k : ℤ, central k) + ∑' k : ℤ, tail k :=
        Summable.tsum_add hcentral.summable htail
      _ = F 0 + ∑' k : ℤ, tail k := by
        rw [hcentral.tsum_eq]
  have hpoisson_sum :
      (∑' n : ℤ, g4BumpPoissonInput T β n) =
        F 0 + ∑' k : ℤ, tail k := by
    rw [g4_bump_poisson_exact T β hTpos]
    exact hfourier_sum
  have hcentral_frequency :
      F 0 = g4BumpFourier (T * |β|) := by
    dsimp [F]
    have harg : T * (((0 : ℤ) : ℝ) - β) = -(T * β) := by
      ring
    rw [harg]
    by_cases hβ_nonneg : 0 ≤ β
    · rw [abs_of_nonneg hβ_nonneg]
      exact g4BumpFourier_even (T * β)
    · have hβ_neg : β < 0 := lt_of_not_ge hβ_nonneg
      rw [abs_of_neg hβ_neg]
      exact congrArg g4BumpFourier (by ring)
  have herror :
      ‖(∑' n : ℤ, g4BumpPoissonInput T β n) - F 0‖ ≤
        D * (2 / T) ^ m := by
    rw [hpoisson_sum]
    calc
      ‖(F 0 + ∑' k : ℤ, tail k) - F 0‖ =
          ‖∑' k : ℤ, tail k‖ := by
            congr 1
            abel
      _ ≤ ∑' k : ℤ, ‖tail k‖ :=
        norm_tsum_le_tsum_norm htail_norm
      _ = ∑' k : ℤ,
            (if k = 0 then 0 else
              ‖g4BumpFourier (T * ((k : ℝ) - β))‖) := by
            apply tsum_congr
            intro k
            by_cases hk : k = 0 <;> simp [tail, F, hk]
      _ ≤ D * (2 / T) ^ m := hD_bound
  refine ⟨D * 2 ^ m, by positivity, ?_⟩
  calc
    ‖(∑' n : ℤ, g4BumpPoissonInput T β n) -
        g4BumpFourier (T * |β|)‖ =
      ‖(∑' n : ℤ, g4BumpPoissonInput T β n) - F 0‖ := by
        rw [hcentral_frequency]
    _ ≤ D * (2 / T) ^ m := herror
    _ = D * 2 ^ m / T ^ m := by
      rw [div_pow]
      ring


/-- The noncentral Poisson tail has a uniform constant for every
T ≥ 1 and every centered frequency β. -/
theorem g4_bump_poisson_central_frequency_bound_uniform
    (m : ℕ) (hm : 1 < m) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T β : ℝ), 1 ≤ T → |β| ≤ 1 / 2 →
        ‖(∑' n : ℤ, g4BumpPoissonInput T β n) -
            g4BumpFourier (T * |β|)‖ ≤ C / T ^ m := by
  obtain ⟨D, hD, hD_bound⟩ :=
    g4BumpFourier_off_center_tsum_uniform_bound m hm
  refine ⟨D * 2 ^ m, by positivity, fun T β hT hβ => ?_⟩
  have hTpos : 0 < T := by linarith
  let F : ℤ → ℂ := fun k =>
    g4BumpFourier (T * ((k : ℝ) - β))
  let central : ℤ → ℂ := fun k => if k = 0 then F k else 0
  let tail : ℤ → ℂ := fun k => if k = 0 then 0 else F k
  have hcentral : HasSum central (F 0) := by
    refine hasSum_single (α := ℂ) (0 : ℤ) ?_
    intro k hk
    simp [central, hk]
  have htail_norm : Summable (fun k : ℤ => ‖tail k‖) := by
    exact (g4BumpFourier_off_center_summable m hm T β hT hβ).congr fun k => by
      by_cases hk : k = 0 <;> simp [tail, F, hk]
  have htail : Summable tail := Summable.of_norm htail_norm
  have hsplit (k : ℤ) : F k = central k + tail k := by
    by_cases hk : k = 0 <;> simp [central, tail, hk]
  have hfourier_sum :
      (∑' k : ℤ, F k) = F 0 + ∑' k : ℤ, tail k := by
    calc
      (∑' k : ℤ, F k) =
          ∑' k : ℤ, (central k + tail k) :=
        tsum_congr fun k => hsplit k
      _ = (∑' k : ℤ, central k) + ∑' k : ℤ, tail k :=
        Summable.tsum_add hcentral.summable htail
      _ = F 0 + ∑' k : ℤ, tail k := by
        rw [hcentral.tsum_eq]
  have hpoisson_sum :
      (∑' n : ℤ, g4BumpPoissonInput T β n) =
        F 0 + ∑' k : ℤ, tail k := by
    rw [g4_bump_poisson_exact T β hTpos]
    exact hfourier_sum
  have hcentral_frequency :
      F 0 = g4BumpFourier (T * |β|) := by
    dsimp [F]
    have harg : T * (((0 : ℤ) : ℝ) - β) = -(T * β) := by
      ring
    rw [harg]
    by_cases hβ_nonneg : 0 ≤ β
    · rw [abs_of_nonneg hβ_nonneg]
      exact g4BumpFourier_even (T * β)
    · have hβ_neg : β < 0 := lt_of_not_ge hβ_nonneg
      rw [abs_of_neg hβ_neg]
      exact congrArg g4BumpFourier (by ring)
  have herror :
      ‖(∑' n : ℤ, g4BumpPoissonInput T β n) - F 0‖ ≤
        D * (2 / T) ^ m := by
    rw [hpoisson_sum]
    calc
      ‖(F 0 + ∑' k : ℤ, tail k) - F 0‖ =
          ‖∑' k : ℤ, tail k‖ := by
            congr 1
            abel
      _ ≤ ∑' k : ℤ, ‖tail k‖ :=
        norm_tsum_le_tsum_norm htail_norm
      _ = ∑' k : ℤ,
            (if k = 0 then 0 else
              ‖g4BumpFourier (T * ((k : ℝ) - β))‖) := by
            apply tsum_congr
            intro k
            by_cases hk : k = 0 <;> simp [tail, F, hk]
      _ ≤ D * (2 / T) ^ m := hD_bound T β hT hβ
  calc
    ‖(∑' n : ℤ, g4BumpPoissonInput T β n) -
        g4BumpFourier (T * |β|)‖ =
      ‖(∑' n : ℤ, g4BumpPoissonInput T β n) - F 0‖ := by
        rw [hcentral_frequency]
    _ ≤ D * (2 / T) ^ m := herror
    _ = D * 2 ^ m / T ^ m := by
      rw [div_pow]
      ring


/-- Adding an integer to the frequency does not change the additive
character sampled at integer arguments. -/
theorem g4BumpCharacter_int_periodic (β : ℝ) (z n : ℤ) :
    g4BumpCharacter (β + (z : ℝ)) (n : ℝ) =
      g4BumpCharacter β (n : ℝ) := by
  unfold g4BumpCharacter
  have harg :
      (↑(2 * Real.pi * (β + (z : ℝ)) * (n : ℝ)) : ℂ) * Complex.I =
        (↑(2 * Real.pi * β * (n : ℝ)) : ℂ) * Complex.I +
          (z * n : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [harg, Complex.exp_add]
  have hperiod : Complex.exp
      ((z : ℂ) * (n : ℂ) * (2 * Real.pi * Complex.I)) = 1 := by
    simpa only [Int.cast_mul] using
      (Complex.exp_int_mul_two_pi_mul_I (z * n))
  rw [hperiod]
  simp

/-- The sampled, periodized Poisson input is one-periodic in its
frequency parameter. -/
theorem g4BumpPoissonInput_int_periodic (T β : ℝ) (z n : ℤ) :
    g4BumpPoissonInput T (β + (z : ℝ)) n =
      g4BumpPoissonInput T β n := by
  simp [g4BumpPoissonInput, g4BumpCharacter_int_periodic]

/-- The Poisson-side sum defining the periodized kernel. -/
noncomputable def g4BumpPoissonSeries (T β : ℝ) : ℂ :=
  ∑' n : ℤ, g4BumpPoissonInput T β n

/-- The periodized Poisson sum is invariant under integer frequency
translations. -/
theorem g4BumpPoissonSeries_int_periodic (T β : ℝ) (z : ℤ) :
    g4BumpPoissonSeries T (β + (z : ℝ)) =
      g4BumpPoissonSeries T β := by
  simp only [g4BumpPoissonSeries]
  apply tsum_congr
  intro n
  exact g4BumpPoissonInput_int_periodic T β z n

/-- The scaled kernel remains even under every real dilation. -/
theorem g4BumpScale_even (T t : ℝ) :
    g4BumpScale T (-t) = g4BumpScale T t := by
  by_cases hT : T = 0
  · simp [g4BumpScale, hT]
  · change T⁻¹ * g4Kernel bumpPsi ((-t) / T) =
      T⁻¹ * g4Kernel bumpPsi (t / T)
    apply congrArg (fun x : ℝ => T⁻¹ * x)
    rw [neg_div]
    exact g4_bump_even (t / T)

/-- Reversing the frequency is equivalent to reversing the integer
sample, because the underlying fourth-order kernel is even. -/
theorem g4BumpPoissonInput_neg (T β t : ℝ) :
    g4BumpPoissonInput T (-β) t =
      g4BumpPoissonInput T β (-t) := by
  simp only [g4BumpPoissonInput, g4BumpCharacter]
  congr 1
  · congr 1
    push_cast
    ring
  · exact (congrArg Complex.ofReal (g4BumpScale_even T t)).symm

/-- The periodized Poisson sum is even in its frequency parameter.
This makes the sign convention in the Farey term identical to the
one in Research Note 0001. -/
theorem g4BumpPoissonSeries_even (T β : ℝ) :
    g4BumpPoissonSeries T (-β) = g4BumpPoissonSeries T β := by
  unfold g4BumpPoissonSeries
  calc
    (∑' n : ℤ, g4BumpPoissonInput T (-β) (n : ℝ)) =
        ∑' n : ℤ, g4BumpPoissonInput T β ((-n : ℤ) : ℝ) := by
          apply tsum_congr
          intro n
          simpa only [Int.cast_neg] using
            g4BumpPoissonInput_neg T β (n : ℝ)
    _ = ∑' n : ℤ, g4BumpPoissonInput T β (n : ℝ) := by
          simpa using
            (tsum_comp_neg (fun n : ℤ =>
              g4BumpPoissonInput T β (n : ℝ)))

/-- The centered representative obtained by subtracting the nearest
integer has absolute value at most one half. -/
theorem g4_abs_sub_round_le_half (β : ℝ) :
    |β - (round β : ℝ)| ≤ 1 / 2 := by
  rw [abs_sub_round_eq_min, min_le_iff]
  rcases le_total (Int.fract β) (1 / 2 : ℝ) with h | h
  · exact Or.inl h
  · exact Or.inr (by
      have hfract := Int.fract_lt_one β
      linarith)

/-- The central-frequency approximation holds for every real frequency,
not just a preselected representative in the interval [-1/2,1/2]. -/
theorem g4_bump_poisson_central_frequency_bound_periodic
    (m : ℕ) (hm : 1 < m) (T β : ℝ) (hT : 1 ≤ T) :
    ∃ C : ℝ, 0 < C ∧
      ‖(∑' n : ℤ, g4BumpPoissonInput T β n) -
          g4BumpFourier (T * |β - (round β : ℝ)|)‖ ≤ C / T ^ m := by
  let β₀ : ℝ := β - (round β : ℝ)
  have hβ₀ : |β₀| ≤ 1 / 2 := by
    simpa [β₀] using g4_abs_sub_round_le_half β
  have hperiod :
      g4BumpPoissonSeries T β = g4BumpPoissonSeries T β₀ := by
    have h := g4BumpPoissonSeries_int_periodic T β₀ (round β)
    have hβ : β₀ + (round β : ℝ) = β := by
      dsimp [β₀]
      ring
    rw [← hβ]
    exact h
  obtain ⟨C, hC, hbound⟩ :=
    g4_bump_poisson_central_frequency_bound m hm T β₀ hT hβ₀
  refine ⟨C, hC, ?_⟩
  have hsum :
      (∑' n : ℤ, g4BumpPoissonInput T β n) =
        ∑' n : ℤ, g4BumpPoissonInput T β₀ n := by
    simpa [g4BumpPoissonSeries] using hperiod
  rw [hsum]
  simpa [β₀] using hbound


/-- The full sixth-order low-frequency expansion of the periodized
Poisson series, including the noncentral-frequency tail. -/
theorem g4_bump_poisson_central_frequency_taylor_bound
    (m : ℕ) (hm : 1 < m) (T β : ℝ)
    (hT : 1 ≤ T)
    (hfreq : T * |β - (round β : ℝ)| ≤ 1) :
    ∃ C₆ Ctail : ℝ, 0 ≤ C₆ ∧ 0 < Ctail ∧
      ‖g4BumpPoissonSeries T β -
        Complex.ofReal
          (1 - 6 * Real.pi ^ 4 * bumpEvenMoment 2 *
            (T * |β - (round β : ℝ)|) ^ 4)‖ ≤
        C₆ * (T * |β - (round β : ℝ)|) ^ 6 +
          Ctail / T ^ m := by
  let ξ : ℝ := T * |β - (round β : ℝ)|
  have hξ0 : 0 ≤ ξ := by
    dsimp [ξ]
    exact mul_nonneg (by linarith) (abs_nonneg _)
  have hξle : |ξ| ≤ 1 := by
    rw [abs_of_nonneg hξ0]
    exact hfreq
  obtain ⟨C₀, hTaylor⟩ := g4BumpFourier_taylor_small_frequency
  obtain ⟨Ctail, hCtail, hPoisson⟩ :=
    g4_bump_poisson_central_frequency_bound_periodic m hm T β hT
  let C₆ : ℝ := max C₀ 0
  have hC₆ : 0 ≤ C₆ := le_max_right _ _
  have hTaylorBound :
      ‖g4BumpFourier ξ -
        Complex.ofReal
          (1 - 6 * Real.pi ^ 4 * bumpEvenMoment 2 * ξ ^ 4)‖ ≤
        C₆ * ξ ^ 6 := by
    calc
      _ ≤ C₀ * |ξ| ^ 6 := hTaylor ξ hξle
      _ = C₀ * ξ ^ 6 := by rw [abs_of_nonneg hξ0]
      _ ≤ C₆ * ξ ^ 6 :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hPoissonBound :
      ‖g4BumpPoissonSeries T β - g4BumpFourier ξ‖ ≤
        Ctail / T ^ m := by
    simpa [g4BumpPoissonSeries, ξ] using hPoisson
  refine ⟨C₆, Ctail, hC₆, hCtail, ?_⟩
  change
    ‖g4BumpPoissonSeries T β -
      Complex.ofReal
        (1 - 6 * Real.pi ^ 4 * bumpEvenMoment 2 * ξ ^ 4)‖ ≤
      C₆ * ξ ^ 6 + Ctail / T ^ m
  calc
    ‖g4BumpPoissonSeries T β -
        Complex.ofReal
          (1 - 6 * Real.pi ^ 4 * bumpEvenMoment 2 * ξ ^ 4)‖ =
      ‖(g4BumpPoissonSeries T β - g4BumpFourier ξ) +
          (g4BumpFourier ξ -
            Complex.ofReal
              (1 - 6 * Real.pi ^ 4 * bumpEvenMoment 2 * ξ ^ 4))‖ := by
        congr 1
        abel
    _ ≤
      ‖g4BumpPoissonSeries T β - g4BumpFourier ξ‖ +
        ‖g4BumpFourier ξ -
          Complex.ofReal
            (1 - 6 * Real.pi ^ 4 * bumpEvenMoment 2 * ξ ^ 4)‖ :=
      norm_add_le _ _
    _ ≤ Ctail / T ^ m + C₆ * ξ ^ 6 :=
      add_le_add hPoissonBound hTaylorBound
    _ = C₆ * ξ ^ 6 + Ctail / T ^ m := by ring


/-- The quartic small-frequency approximation for the periodized
Poisson series, with the same power-saving aliasing error. -/
theorem g4_bump_poisson_central_frequency_quartic_bound
    (m : ℕ) (hm : 1 < m) (T β : ℝ)
    (hT : 1 ≤ T)
    (hfreq : T * |β - (round β : ℝ)| ≤ 1) :
    ∃ Cquartic Ctail : ℝ, 0 ≤ Cquartic ∧ 0 < Ctail ∧
      ‖g4BumpPoissonSeries T β - (1 : ℂ)‖ ≤
        Cquartic * (T * |β - (round β : ℝ)|) ^ 4 +
          Ctail / T ^ m := by
  let ξ : ℝ := T * |β - (round β : ℝ)|
  have hξ0 : 0 ≤ ξ := by
    dsimp [ξ]
    exact mul_nonneg (by linarith) (abs_nonneg _)
  have hξle : |ξ| ≤ 1 := by
    rw [abs_of_nonneg hξ0]
    exact hfreq
  obtain ⟨Cquartic, hCquartic, hQuartic⟩ :=
    g4BumpFourier_quartic_bound
  obtain ⟨Ctail, hCtail, hPoisson⟩ :=
    g4_bump_poisson_central_frequency_bound_periodic m hm T β hT
  have hQuarticBound :
      ‖g4BumpFourier ξ - (1 : ℂ)‖ ≤ Cquartic * ξ ^ 4 := by
    simpa [abs_of_nonneg hξ0] using hQuartic ξ hξle
  have hPoissonBound :
      ‖g4BumpPoissonSeries T β - g4BumpFourier ξ‖ ≤
        Ctail / T ^ m := by
    simpa [g4BumpPoissonSeries, ξ] using hPoisson
  refine ⟨Cquartic, Ctail, hCquartic, hCtail, ?_⟩
  change
    ‖g4BumpPoissonSeries T β - (1 : ℂ)‖ ≤
      Cquartic * ξ ^ 4 + Ctail / T ^ m
  calc
    ‖g4BumpPoissonSeries T β - (1 : ℂ)‖ =
      ‖(g4BumpPoissonSeries T β - g4BumpFourier ξ) +
          (g4BumpFourier ξ - (1 : ℂ))‖ := by
        congr 1
        abel
    _ ≤
      ‖g4BumpPoissonSeries T β - g4BumpFourier ξ‖ +
        ‖g4BumpFourier ξ - (1 : ℂ)‖ :=
      norm_add_le _ _
    _ ≤ Ctail / T ^ m + Cquartic * ξ ^ 4 :=
      add_le_add hPoissonBound hQuarticBound
    _ = Cquartic * ξ ^ 4 + Ctail / T ^ m := by ring


/-- Away from every integer frequency by at least L/T, the periodized
Poisson input is rapidly decreasing.  The first term is controlled by
Schwartz decay of the central Fourier frequency; the second is the
already-proved noncentral Poisson tail. -/
theorem g4_bump_poisson_series_rapid_decay_of_frequency_lower_bound
    (m : ℕ) (hm : 1 < m) (T β L : ℝ)
    (hT : 1 ≤ T) (hL : 0 < L) (hLT : L ≤ T)
    (hfreq : L ≤ T * |β - (round β : ℝ)|) :
    ∃ C : ℝ, 0 < C ∧
      ‖g4BumpPoissonSeries T β‖ ≤ C / L ^ m := by
  obtain ⟨Ctail, hCtail, htail⟩ :=
    g4_bump_poisson_central_frequency_bound_periodic m hm T β hT
  obtain ⟨Cdecay, hCdecay, hdecay⟩ :=
    g4_bump_fourier_rapid_decay m
  let x : ℝ := T * |β - (round β : ℝ)|
  have hxpos : 0 < x := by
    dsimp [x]
    exact lt_of_lt_of_le hL hfreq
  have hraw :
      ‖g4BumpFourier x‖ * x ^ m ≤ Cdecay := by
    simpa [x, g4BumpFourier_eq_schwartz,
      abs_of_pos hxpos, mul_comm] using
      hdecay (T * |β - (round β : ℝ)|)
  have hfourier :
      ‖g4BumpFourier x‖ ≤ Cdecay / L ^ m := by
    have hbound :
        ‖g4BumpFourier x‖ ≤ Cdecay / x ^ m :=
      (le_div_iff₀ (pow_pos hxpos m)).2 hraw
    have hpow : L ^ m ≤ x ^ m :=
      pow_le_pow_left₀ (le_of_lt hL) hfreq m
    exact le_trans hbound
      (div_le_div_of_nonneg_left (le_of_lt hCdecay)
        (pow_pos hL m) hpow)
  have htailT :
      ‖g4BumpPoissonSeries T β -
        g4BumpFourier (T * |β - (round β : ℝ)|)‖ ≤
        Ctail / T ^ m := by
    simpa [g4BumpPoissonSeries] using htail
  have htail' :
      ‖g4BumpPoissonSeries T β - g4BumpFourier x‖ ≤
        Ctail / L ^ m := by
    have hpow : L ^ m ≤ T ^ m :=
      pow_le_pow_left₀ (le_of_lt hL) hLT m
    have hscaled := le_trans htailT
      (div_le_div_of_nonneg_left (le_of_lt hCtail)
        (pow_pos hL m) hpow)
    simpa [x] using hscaled
  refine ⟨Ctail + Cdecay, add_pos hCtail hCdecay, ?_⟩
  calc
    ‖g4BumpPoissonSeries T β‖ ≤
        ‖g4BumpPoissonSeries T β - g4BumpFourier x‖ +
          ‖g4BumpFourier x‖ := by
            calc
              _ = ‖(g4BumpPoissonSeries T β -
                    g4BumpFourier x) + g4BumpFourier x‖ := by
                      congr 1
                      abel
              _ ≤ _ := norm_add_le _ _
    _ ≤ Ctail / L ^ m + Cdecay / L ^ m :=
      add_le_add htail' hfourier
    _ = (Ctail + Cdecay) / L ^ m := by
      rw [add_div]


/-- Uniform central-frequency Poisson approximation, with β allowed
to be any real frequency after reduction modulo the integers. -/
theorem g4_bump_poisson_central_frequency_bound_periodic_uniform
    (m : ℕ) (hm : 1 < m) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T β : ℝ), 1 ≤ T →
        ‖(∑' n : ℤ, g4BumpPoissonInput T β n) -
          g4BumpFourier (T * |β - (round β : ℝ)|)‖ ≤ C / T ^ m := by
  obtain ⟨C, hC, hcentral⟩ :=
    g4_bump_poisson_central_frequency_bound_uniform m hm
  refine ⟨C, hC, fun T β hT => ?_⟩
  let β₀ : ℝ := β - (round β : ℝ)
  have hβ₀ : |β₀| ≤ 1 / 2 := by
    simpa [β₀] using g4_abs_sub_round_le_half β
  have hperiod :
      g4BumpPoissonSeries T β = g4BumpPoissonSeries T β₀ := by
    have h := g4BumpPoissonSeries_int_periodic T β₀ (round β)
    have hβ : β₀ + (round β : ℝ) = β := by
      dsimp [β₀]
      ring
    rw [← hβ]
    exact h
  have hsum :
      (∑' n : ℤ, g4BumpPoissonInput T β n) =
        ∑' n : ℤ, g4BumpPoissonInput T β₀ n := by
    simpa [g4BumpPoissonSeries] using hperiod
  rw [hsum]
  simpa [β₀] using hcentral T β₀ hT hβ₀


/-- A single rapid-decay constant works uniformly for all scales,
frequencies, and lower bounds on the distance to the nearest integer. -/
theorem g4_bump_poisson_series_rapid_decay_uniform
    (m : ℕ) (hm : 1 < m) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T β L : ℝ), 1 ≤ T → 0 < L → L ≤ T →
        L ≤ T * |β - (round β : ℝ)| →
        ‖g4BumpPoissonSeries T β‖ ≤ C / L ^ m := by
  obtain ⟨Ctail, hCtail, htail⟩ :=
    g4_bump_poisson_central_frequency_bound_periodic_uniform m hm
  obtain ⟨Cdecay, hCdecay, hdecay⟩ :=
    g4_bump_fourier_rapid_decay m
  refine ⟨Ctail + Cdecay, add_pos hCtail hCdecay,
    fun T β L hT hL hLT hfreq => ?_⟩
  let x : ℝ := T * |β - (round β : ℝ)|
  have hxpos : 0 < x := by
    dsimp [x]
    exact lt_of_lt_of_le hL hfreq
  have hraw :
      ‖g4BumpFourier x‖ * x ^ m ≤ Cdecay := by
    simpa [x, g4BumpFourier_eq_schwartz,
      abs_of_pos hxpos, mul_comm] using
      hdecay (T * |β - (round β : ℝ)|)
  have hfourier :
      ‖g4BumpFourier x‖ ≤ Cdecay / L ^ m := by
    have hbound :
        ‖g4BumpFourier x‖ ≤ Cdecay / x ^ m :=
      (le_div_iff₀ (pow_pos hxpos m)).2 hraw
    have hpow : L ^ m ≤ x ^ m :=
      pow_le_pow_left₀ (le_of_lt hL) hfreq m
    exact le_trans hbound
      (div_le_div_of_nonneg_left (le_of_lt hCdecay)
        (pow_pos hL m) hpow)
  have htailT :
      ‖g4BumpPoissonSeries T β -
        g4BumpFourier (T * |β - (round β : ℝ)|)‖ ≤
        Ctail / T ^ m := by
    simpa [g4BumpPoissonSeries] using htail T β hT
  have htail' :
      ‖g4BumpPoissonSeries T β - g4BumpFourier x‖ ≤
        Ctail / L ^ m := by
    have hpow : L ^ m ≤ T ^ m :=
      pow_le_pow_left₀ (le_of_lt hL) hLT m
    have hscaled := le_trans htailT
      (div_le_div_of_nonneg_left (le_of_lt hCtail)
        (pow_pos hL m) hpow)
    simpa [x] using hscaled
  calc
    ‖g4BumpPoissonSeries T β‖ ≤
        ‖g4BumpPoissonSeries T β - g4BumpFourier x‖ +
          ‖g4BumpFourier x‖ := by
            calc
              _ = ‖(g4BumpPoissonSeries T β -
                    g4BumpFourier x) + g4BumpFourier x‖ := by
                      congr 1
                      abel
              _ ≤ _ := norm_add_le _ _
    _ ≤ Ctail / L ^ m + Cdecay / L ^ m :=
      add_le_add htail' hfourier
    _ = (Ctail + Cdecay) / L ^ m := by
      rw [add_div]


/-- Uniform amplitude decay for the periodized Poisson series.
The near-central range is bounded by the Fourier L¹ estimate and the
Poisson error; away from the center, the rapid-decay estimate applies. -/
theorem g4_bump_poisson_series_amplitude_bound
    (m : ℕ) (hm : 1 < m) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T β : ℝ), 1 ≤ T →
        ‖g4BumpPoissonSeries T β‖ ≤
          C / (1 + T * |β - (round β : ℝ)|) ^ m +
            C / T ^ m := by
  obtain ⟨Ctail, hCtail, hcentral⟩ :=
    g4_bump_poisson_central_frequency_bound_periodic_uniform m hm
  obtain ⟨Cfar, hCfar, hfar⟩ :=
    g4_bump_poisson_series_rapid_decay_uniform m hm
  let C : ℝ :=
    (2 : ℝ) ^ m * (25 / 7 : ℝ) + Ctail + Cfar * (4 : ℝ) ^ m
  have hCpos : 0 < C := by
    dsimp [C]
    positivity
  have hterm₁ : 0 ≤ (2 : ℝ) ^ m * (25 / 7 : ℝ) := by positivity
  have hterm₃ : 0 ≤ Cfar * (4 : ℝ) ^ m := by positivity
  have hC₁ : (2 : ℝ) ^ m * (25 / 7 : ℝ) ≤ C := by
    dsimp [C]
    linarith
  have hCtail' : Ctail ≤ C := by
    dsimp [C]
    linarith
  have hCfar' : Cfar * (4 : ℝ) ^ m ≤ C := by
    dsimp [C]
    linarith
  refine ⟨C, hCpos, fun T β hT => ?_⟩
  let u : ℝ := T * |β - (round β : ℝ)|
  have hT0 : 0 ≤ T := by linarith
  have hu0 : 0 ≤ u := by
    dsimp [u]
    exact mul_nonneg hT0 (abs_nonneg _)
  have hden : 0 < 1 + u := by linarith
  by_cases hu : u ≤ 1
  · have hdenle : 1 + u ≤ 2 := by linarith
    have hpow : (1 + u) ^ m ≤ (2 : ℝ) ^ m :=
      pow_le_pow_left₀ (by linarith) hdenle m
    have hmain : (25 / 7 : ℝ) ≤ C / (1 + u) ^ m := by
      apply (le_div_iff₀ (pow_pos hden m)).2
      calc
        (25 / 7 : ℝ) * (1 + u) ^ m ≤
            (25 / 7 : ℝ) * (2 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = (2 : ℝ) ^ m * (25 / 7 : ℝ) := by ring
        _ ≤ C := hC₁
    have hcenter :
        ‖g4BumpPoissonSeries T β -
          g4BumpFourier u‖ ≤ Ctail / T ^ m := by
      simpa [g4BumpPoissonSeries, u] using hcentral T β hT
    have hFourier : ‖g4BumpFourier u‖ ≤ 25 / 7 :=
      g4BumpFourier_norm_le u
    have hnear :
        ‖g4BumpPoissonSeries T β‖ ≤
          25 / 7 + Ctail / T ^ m := by
      calc
        ‖g4BumpPoissonSeries T β‖ =
            ‖(g4BumpPoissonSeries T β - g4BumpFourier u) +
                g4BumpFourier u‖ := by
          congr 1
          abel
        _ ≤
            ‖g4BumpPoissonSeries T β - g4BumpFourier u‖ +
              ‖g4BumpFourier u‖ :=
          norm_add_le _ _
        _ ≤ Ctail / T ^ m + 25 / 7 :=
          add_le_add hcenter hFourier
        _ = 25 / 7 + Ctail / T ^ m := by ring
    have htail : Ctail / T ^ m ≤ C / T ^ m :=
      div_le_div_of_nonneg_right hCtail' (pow_nonneg hT0 m)
    calc
      ‖g4BumpPoissonSeries T β‖ ≤
          25 / 7 + Ctail / T ^ m := hnear
      _ ≤ C / (1 + u) ^ m + C / T ^ m :=
        add_le_add hmain htail
  · have huone : 1 < u := lt_of_not_ge hu
    have hdist : |β - (round β : ℝ)| ≤ 1 / 2 :=
      g4_abs_sub_round_le_half β
    have huT : u ≤ T / 2 := by
      dsimp [u]
      calc
        T * |β - (round β : ℝ)| ≤ T * (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hdist hT0
        _ = T / 2 := by ring
    let L : ℝ := u / 2
    have hL : 0 < L := by
      dsimp [L]
      linarith
    have hLT : L ≤ T := by
      dsimp [L]
      linarith
    have hLu : L ≤ u := by
      dsimp [L]
      linarith
    have hfarBound :
        ‖g4BumpPoissonSeries T β‖ ≤ Cfar / L ^ m :=
      hfar T β L hT hL hLT (by dsimp [L]; linarith)
    have hdenle : 1 + u ≤ 4 * L := by
      dsimp [L]
      linarith
    have hpow : (1 + u) ^ m ≤ (4 * L) ^ m :=
      pow_le_pow_left₀ (by linarith) hdenle m
    have hfactor : (4 * L) ^ m = (4 : ℝ) ^ m * L ^ m := by
      rw [mul_pow]
    have hcross : Cfar * (1 + u) ^ m ≤ C * L ^ m := by
      calc
        Cfar * (1 + u) ^ m ≤ Cfar * (4 * L) ^ m :=
          mul_le_mul_of_nonneg_left hpow (le_of_lt hCfar)
        _ = Cfar * ((4 : ℝ) ^ m * L ^ m) := by rw [hfactor]
        _ = (Cfar * (4 : ℝ) ^ m) * L ^ m := by ring
        _ ≤ C * L ^ m :=
          mul_le_mul_of_nonneg_right hCfar' (pow_nonneg (le_of_lt hL) m)
    have hratio :
        Cfar / L ^ m ≤ C / (1 + u) ^ m :=
      (div_le_div_iff₀ (pow_pos hL m) (pow_pos hden m)).2 hcross
    calc
      ‖g4BumpPoissonSeries T β‖ ≤ Cfar / L ^ m := hfarBound
      _ ≤ C / (1 + u) ^ m := hratio
      _ ≤ C / (1 + u) ^ m + C / T ^ m :=
        le_add_of_nonneg_right (by positivity)


/-- The Poisson contribution attached to a reduced rational a/q,
with the sign convention appearing in the Fourier expansion of b_R. -/
noncomputable def g4FareyPoissonTerm
    (η N R α : ℝ) (p : ℕ × ℕ) : ℂ :=
  g4BumpPoissonSeries (η * N * (p.2 : ℝ) / R)
    ((p.1 : ℝ) / (p.2 : ℝ) - α)

/-- The Farey Poisson term uses the note's frequency convention
α - a/q; the equality follows from evenness of the periodized
kernel. -/
theorem g4FareyPoissonTerm_eq_note_frequency
    (η N R α : ℝ) (a q : ℕ) :
    g4FareyPoissonTerm η N R α (a, q) =
      g4BumpPoissonSeries
        (η * N * (q : ℝ) / R)
        (α - (a : ℝ) / (q : ℝ)) := by
  simpa [g4FareyPoissonTerm] using
    (g4BumpPoissonSeries_even
      (η * N * (q : ℝ) / R)
      (α - (a : ℝ) / (q : ℝ)))

/-- The finite Fourier-side sum over all reduced fractions with
denominator at most R. This is the expression to be estimated on
the major and minor arcs. -/
noncomputable def g4FareyPoissonSum
    (R : ℕ) (η N α : ℝ) : ℂ :=
  ∑ p ∈ g4FareyPairs R, g4FareyPoissonTerm η N (R : ℝ) α p

/-- The number of reduced Farey fractions with denominator at most R
is bounded by the size of the enclosing integer rectangle. -/
theorem g4FareyPairs_card_le (R : ℕ) :
    (g4FareyPairs R).card ≤ (R + 1) ^ 2 := by
  calc
    (g4FareyPairs R).card ≤
        ((Finset.range (R + 1)).product (Finset.range (R + 1))).card :=
      Finset.card_le_card (by
        intro p hp
        exact (Finset.mem_filter.mp hp).1)
    _ = (R + 1) ^ 2 := by
      simp [Finset.card_product, Finset.card_range, pow_two]

/-- A convenient real-valued version of the Farey-cardinality bound:
for R ≥ 1 there are at most 4R² fractions in the finite sum. -/
theorem g4FareyPairs_card_le_four_R_sq {R : ℕ} (hR : 1 ≤ R) :
    ((g4FareyPairs R).card : ℝ) ≤ 4 * (R : ℝ) ^ 2 := by
  have hcard := g4FareyPairs_card_le R
  have hcard' :
      ((g4FareyPairs R).card : ℝ) ≤ ((R : ℝ) + 1) ^ 2 := by
    exact_mod_cast hcard
  have hR' : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  calc
    ((g4FareyPairs R).card : ℝ) ≤ ((R : ℝ) + 1) ^ 2 := hcard'
    _ ≤ (2 * (R : ℝ)) ^ 2 := by nlinarith
    _ = 4 * (R : ℝ) ^ 2 := by ring


/-- The uniform Poisson rapid-decay estimate applied to one reduced
rational contribution in the finite Farey sum. -/
theorem g4FareyPoissonTerm_rapid_decay
    (m : ℕ) (hm : 1 < m) (η N R α L : ℝ)
    (p : ℕ × ℕ)
    (hT : 1 ≤ η * N * (p.2 : ℝ) / R)
    (hL : 0 < L)
    (hLT : L ≤ η * N * (p.2 : ℝ) / R)
    (hfreq :
      L ≤ (η * N * (p.2 : ℝ) / R) *
        |((p.1 : ℝ) / (p.2 : ℝ) - α) -
          round ((p.1 : ℝ) / (p.2 : ℝ) - α)|) :
    ∃ C : ℝ, 0 < C ∧
      ‖g4FareyPoissonTerm η N R α p‖ ≤ C / L ^ m := by
  obtain ⟨C, hC, hbound⟩ :=
    g4_bump_poisson_series_rapid_decay_uniform m hm
  have h := hbound
    (η * N * (p.2 : ℝ) / R)
    ((p.1 : ℝ) / (p.2 : ℝ) - α) L hT hL hLT hfreq
  exact ⟨C, hC, by
    simpa [g4FareyPoissonTerm] using h⟩


/-- Every noncentral rational contribution on a major arc has rapid
decay at the common Farey scale 9ηN/(10R²). -/
theorem g4_major_arc_noncentral_poisson_term_bound
    (m : ℕ) (hm : 1 < m)
    (η N R α β : ℝ)
    {a q a₀ q₀ : ℕ}
    (hq : 0 < q) (hq₀ : 0 < q₀)
    (ha : a < q) (ha₀ : a₀ < q₀)
    (hcop : Nat.Coprime a q) (hcop₀ : Nat.Coprime a₀ q₀)
    (hpair : (a, q) ≠ (a₀, q₀))
    (hη : 0 < η) (hηle : η ≤ 1)
    (hR : 1 ≤ R) (hsize : 10 * R ^ 2 ≤ η * N)
    (hqR : (q : ℝ) ≤ R) (hq₀R : (q₀ : ℝ) ≤ R)
    (hβ : |β| ≤ R / ((q₀ : ℝ) * N))
    (hα : α = (a₀ : ℝ) / (q₀ : ℝ) + β) :
    ∃ C : ℝ, 0 < C ∧
      ‖g4FareyPoissonTerm η N R α (a, q)‖ ≤
        C / (((9 / 10 : ℝ) * (η * N / R ^ 2)) ^ m) := by
  let T : ℝ := η * N * (q : ℝ) / R
  let L : ℝ := (9 / 10 : ℝ) * (η * N / R ^ 2)
  let δ : ℝ := (a : ℝ) / (q : ℝ) - α
  have hRpos : 0 < R := by linarith
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast hq
  have hqge : 1 ≤ (q : ℝ) := by
    exact_mod_cast (show 1 ≤ q by omega)
  have hq₀pos : 0 < (q₀ : ℝ) := by exact_mod_cast hq₀
  have hNpos : 0 < N := by nlinarith [hsize, hR, hη]
  have hηNpos : 0 < η * N := mul_pos hη hNpos
  have hT : 1 ≤ T := by
    apply (show 1 ≤ η * N * (q : ℝ) / R from ?_)
    apply (le_div_iff₀ hRpos).2
    have hsizeq :=
      mul_le_mul_of_nonneg_right hsize (le_of_lt hqpos)
    nlinarith [hsizeq, hR, hqge]
  have hL : 0 < L := by
    dsimp [L]
    exact mul_pos (by norm_num) (div_pos hηNpos (sq_pos_of_pos hRpos))
  have hqRlarge : (9 / 10 : ℝ) ≤ (q : ℝ) * R := by
    have hqRmul : 1 ≤ (q : ℝ) * R := by
      calc
        (1 : ℝ) = 1 * 1 := by ring
        _ ≤ (q : ℝ) * R :=
          mul_le_mul hqge hR (by norm_num) (le_of_lt hqpos)
    linarith
  have hscale_nonneg : 0 ≤ η * N / R ^ 2 :=
    div_nonneg (le_of_lt hηNpos) (sq_nonneg R)
  have hLT : L ≤ T := by
    dsimp [L, T]
    calc
      (9 / 10 : ℝ) * (η * N / R ^ 2) ≤
          (η * N / R ^ 2) * ((q : ℝ) * R) :=
        (by
          simpa only [mul_comm] using
            mul_le_mul_of_nonneg_left hqRlarge hscale_nonneg)
      _ = η * N * (q : ℝ) / R := by
        field_simp [ne_of_gt hRpos]
        <;> ring
  have hgap :=
    g4_major_arc_noncentral_scaled_frequency_lower_bound
      hq hq₀ ha ha₀ hcop hcop₀ hpair η N R β
      hη hηle hR hsize hqR hq₀R hβ
  have hcircle :
      ‖((((a₀ : ℝ) / (q₀ : ℝ) -
          (a : ℝ) / (q : ℝ) + β) : ℝ) : UnitAddCircle)‖ =
        ‖(δ : UnitAddCircle)‖ := by
    have harg :
        (a₀ : ℝ) / (q₀ : ℝ) -
          (a : ℝ) / (q : ℝ) + β = -δ := by
      dsimp [δ]
      rw [hα]
      ring
    rw [harg, AddCircle.coe_neg, norm_neg]
  have hfreq : L ≤ T * |δ - round δ| := by
    calc
      L ≤ (η * N * (q : ℝ) / R) *
          ‖((((a₀ : ℝ) / (q₀ : ℝ) -
            (a : ℝ) / (q : ℝ) + β) : ℝ) : UnitAddCircle)‖ := by
        simpa [L, T] using hgap
      _ = T * ‖(δ : UnitAddCircle)‖ := by rw [hcircle]
      _ = T * |δ - round δ| := by rw [UnitAddCircle.norm_eq]
  exact g4FareyPoissonTerm_rapid_decay m hm η N R α L (a, q)
    (by simpa [T] using hT) hL (by simpa [T] using hLT)
    (by simpa [T, δ] using hfreq)


/-- Every noncentral rational contribution on a minor arc has rapid
decay at the common Farey scale ηN/(2R²), once a nearest fraction is
chosen. -/
theorem g4_minor_arc_noncentral_poisson_term_bound
    (m : ℕ) (hm : 1 < m)
    (η N R α : ℝ)
    {a q a₀ q₀ : ℕ}
    (hq : 0 < q) (hq₀ : 0 < q₀)
    (ha : a < q) (ha₀ : a₀ < q₀)
    (hcop : Nat.Coprime a q) (hcop₀ : Nat.Coprime a₀ q₀)
    (hpair : (a, q) ≠ (a₀, q₀))
    (hη : 0 < η) (hN : 0 < N) (hR : 1 ≤ R)
    (hsize : 10 * R ^ 2 ≤ η * N)
    (hqR : (q : ℝ) ≤ R) (hq₀R : (q₀ : ℝ) ≤ R)
    (hnearest :
      ‖((((a₀ : ℝ) / (q₀ : ℝ) - α) : ℝ) : UnitAddCircle)‖ ≤
        ‖((((a : ℝ) / (q : ℝ) - α) : ℝ) : UnitAddCircle)‖) :
    ∃ C : ℝ, 0 < C ∧
      ‖g4FareyPoissonTerm η N R α (a, q)‖ ≤
        C / (((1 / 2 : ℝ) * (η * N / R ^ 2)) ^ m) := by
  let T : ℝ := η * N * (q : ℝ) / R
  let L : ℝ := (1 / 2 : ℝ) * (η * N / R ^ 2)
  let δ : ℝ := (a : ℝ) / (q : ℝ) - α
  have hRpos : 0 < R := by linarith
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast hq
  have hqge : 1 ≤ (q : ℝ) := by
    exact_mod_cast (show 1 ≤ q by omega)
  have hq₀pos : 0 < (q₀ : ℝ) := by exact_mod_cast hq₀
  have hNpos : 0 < N := by nlinarith [hsize, hR, hη]
  have hηNpos : 0 < η * N := mul_pos hη hNpos
  have hT : 1 ≤ T := by
    apply (show 1 ≤ η * N * (q : ℝ) / R from ?_)
    apply (le_div_iff₀ hRpos).2
    have hsizeq := mul_le_mul_of_nonneg_right
      hsize
      (le_of_lt hqpos)
    nlinarith [hsizeq, hR, hqge]
  have hL : 0 < L := by
    dsimp [L]
    positivity
  have hqRlarge : (1 / 2 : ℝ) ≤ (q : ℝ) * R := by
    have hqRmul : 1 ≤ (q : ℝ) * R := by
      calc
        (1 : ℝ) = 1 * 1 := by ring
        _ ≤ (q : ℝ) * R :=
          mul_le_mul hqge hR (by norm_num) (le_of_lt hqpos)
    linarith
  have hscale_nonneg : 0 ≤ η * N / R ^ 2 := by positivity
  have hLT : L ≤ T := by
    dsimp [L, T]
    calc
      (1 / 2 : ℝ) * (η * N / R ^ 2) ≤
          (η * N / R ^ 2) * ((q : ℝ) * R) :=
        (by
          simpa only [mul_comm] using
            mul_le_mul_of_nonneg_left hqRlarge hscale_nonneg)
      _ = η * N * (q : ℝ) / R := by
        field_simp [ne_of_gt hRpos]
        <;> ring
  have hgap :=
    g4_minor_arc_noncentral_scaled_frequency_lower_bound
      hq hq₀ ha ha₀ hcop hcop₀ hpair η N R hη hN hR hqR hq₀R α hnearest
  have hfreq : L ≤ T * |δ - round δ| := by
    calc
      L ≤ (η * N * (q : ℝ) / R) *
          ‖((((a : ℝ) / (q : ℝ) - α) : ℝ) : UnitAddCircle)‖ := by
        simpa [L, T] using hgap
      _ = T * ‖(δ : UnitAddCircle)‖ := by
        simp [T, δ]
      _ = T * |δ - round δ| := by rw [UnitAddCircle.norm_eq]
  exact g4FareyPoissonTerm_rapid_decay m hm η N R α L (a, q)
    (by simpa [T] using hT) hL (by simpa [T] using hLT)
    (by simpa [T, δ] using hfreq)


/-! ### Arithmetic Ramanujan-sum bridge

The original note defines the arithmetic coefficient by summing the
additive characters over reduced residue classes. We represent those
classes by their canonical natural representatives satisfying a < q.
-/

/-- The Ramanujan sum, represented by the canonical reduced residues
0 ≤ a < q and the additive character e(an/q). -/
noncomputable def g4RamanujanSum (q : ℕ) (n : ℤ) : ℂ :=
  ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
    g4BumpCharacter ((a : ℝ) / (q : ℝ)) (n : ℝ)

/-- The arithmetic coefficient b_R(n) from Research Note 0001.
The denominator cutoff is the natural number R; the summation
range 1 ≤ q ≤ R excludes the zero modulus. -/
noncomputable def g4ArithmeticWeight
    (η N : ℝ) (R : ℕ) (n : ℤ) : ℂ :=
  ∑ q ∈ Finset.Icc 1 R,
    g4RamanujanSum q n *
      Complex.ofReal
        (g4BumpScale (η * N * (q : ℝ) / (R : ℝ)) (n : ℝ))

/-- The Fourier-side summand of the arithmetic coefficient. The
negative frequency in the character is essential: it matches
e(-αn) in the Fourier transform. -/
noncomputable def g4ArithmeticFourierInput
    (η N : ℝ) (R : ℕ) (α : ℝ) (n : ℤ) : ℂ :=
  g4ArithmeticWeight η N R n *
    g4BumpCharacter (-α) (n : ℝ)

/-- Each reduced-residue contribution in the arithmetic Fourier
expansion is exactly the corresponding periodized Poisson input.
This is the local identity that fixes the sign convention. -/
theorem g4FareyPoissonTerm_eq_tsum
    (η N R α : ℝ) (a q : ℕ) :
    g4FareyPoissonTerm η N R α (a, q) =
      ∑' n : ℤ,
        g4BumpCharacter
          ((a : ℝ) / (q : ℝ) - α) (n : ℝ) *
        Complex.ofReal
          (g4BumpScale (η * N * (q : ℝ) / R) (n : ℝ)) := by
  simp [g4FareyPoissonTerm, g4BumpPoissonSeries,
    g4BumpPoissonInput]



/-- Moving a smooth-kernel factor between two additive characters
does not change the combined frequency. -/
theorem g4BumpCharacter_mul_factor_mul
    (β γ t : ℝ) (c : ℂ) :
    g4BumpCharacter β t * c * g4BumpCharacter γ t =
      g4BumpCharacter (β + γ) t * c := by
  calc
    g4BumpCharacter β t * c * g4BumpCharacter γ t =
        (g4BumpCharacter β t * g4BumpCharacter γ t) * c := by
          ac_rfl
    _ = g4BumpCharacter (β + γ) t * c := by
          rw [g4BumpCharacter_add]

/-- Expanding the Ramanujan sums in b_R and multiplying by e(-αn)
produces exactly the finite sum of shifted arithmetic frequencies.
The shift is a/q - α, not α - a/q. -/
theorem g4ArithmeticFourierInput_eq_reduced_residue_sum
    (η N α : ℝ) (R : ℕ) (n : ℤ) :
    g4ArithmeticFourierInput η N R α n =
      ∑ q ∈ Finset.Icc 1 R,
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          g4BumpCharacter
            ((a : ℝ) / (q : ℝ) - α) (n : ℝ) *
          Complex.ofReal
            (g4BumpScale (η * N * (q : ℝ) / (R : ℝ)) (n : ℝ)) := by
  simp only [g4ArithmeticFourierInput, g4ArithmeticWeight,
    g4RamanujanSum]
  simp_rw [Finset.sum_mul]
  simp_rw [g4BumpCharacter_mul_factor_mul]
  simp [sub_eq_add_neg]


/-- For each arithmetic denominator and reduced residue, the
integer-frequency sum is exactly the corresponding Farey Poisson
term, with the natural cutoff coerced to the real scale parameter. -/
theorem g4ArithmeticResidue_tsum_eq_farey_term
    (η N α : ℝ) (R : ℕ) (a q : ℕ) :
    (∑' n : ℤ,
      g4BumpCharacter
        ((a : ℝ) / (q : ℝ) - α) (n : ℝ) *
      Complex.ofReal
        (g4BumpScale
          (η * N * (q : ℝ) / (R : ℝ)) (n : ℝ))) =
      g4FareyPoissonTerm η N (R : ℝ) α (a, q) := by
  symm
  exact g4FareyPoissonTerm_eq_tsum η N (R : ℝ) α a q

/-- Under the positivity assumptions of the note, every arithmetic
kernel scale T_q is positive for an allowed denominator. -/
theorem g4ArithmeticScale_pos
    {η N : ℝ} (hη : 0 < η) (hN : 0 < N)
    {R q : ℕ} (hq : q ∈ Finset.Icc 1 R) :
    0 < η * N * (q : ℝ) / (R : ℝ) := by
  have hq' := Finset.mem_Icc.mp hq
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast hq'.1
  have hRnat : 0 < R := lt_of_lt_of_le (by omega) hq'.2
  have hRpos : 0 < (R : ℝ) := by exact_mod_cast hRnat
  positivity


/-- The integer samples of the modulated, scaled fourth-order kernel
are summable. This follows from its Schwartz regularity and the
standard decay estimate for Schwartz functions. -/
theorem g4BumpPoissonInput_int_summable
    (T β : ℝ) (hT : 0 < T) :
    Summable (fun n : ℤ => g4BumpPoissonInput T β (n : ℝ)) := by
  let f := g4BumpPoissonSchwartz T β hT
  have hdecay :
      (f : ℝ → ℂ) =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) :=
    f.isBigO_cocompact_rpow (-2)
  have hs : Summable (fun n : ℤ => (f : ℝ → ℂ) n) :=
    summable_of_isBigO
      (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2))
      (hdecay.comp_tendsto Int.tendsto_coe_cofinite)
  simpa [f, g4BumpPoissonSchwartz, g4BumpPoissonInput] using hs

/-- The Ramanujan sum is explicitly the finite sum over canonical
reduced residue representatives. -/
theorem g4RamanujanSum_eq_reduced_residue_sum
    (q : ℕ) (n : ℤ) :
    g4RamanujanSum q n =
      ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        g4BumpCharacter ((a : ℝ) / (q : ℝ)) (n : ℝ) := by
  rfl

end Goldbach.Notes.Note0001

/-- A uniform pointwise bound controls the norm of a finite sum by
the number of summands times the common bound. This is the first
aggregation lemma needed to pass from individual noncentral Farey
Poisson terms to the complete major/minor-arc contribution. -/
theorem g4_norm_sum_le_card_mul_of_forall
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℂ)
    (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ i ∈ s, ‖f i‖ ≤ B) :
    ‖∑ i ∈ s, f i‖ ≤ (s.card : ℝ) * B := by
  calc
    ‖∑ i ∈ s, f i‖ ≤ ∑ i ∈ s, ‖f i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ s, B := by
      apply Finset.sum_le_sum
      intro i hi
      exact hbound i hi
    _ = (s.card : ℝ) * B := by simp


/-- The finite set of Farey pairs other than a chosen central fraction. -/
def g4FareyNoncentralPairs (R a₀ q₀ : ℕ) : Finset (ℕ × ℕ) :=
  (Goldbach.Notes.Note0001.g4FareyPairs R).filter
    (fun p => p ≠ (a₀, q₀))

/-- The noncentral part of the Fourier-side Farey Poisson sum. -/
noncomputable def g4FareyNoncentralPoissonSum
    (R : ℕ) (η N α : ℝ) (a₀ q₀ : ℕ) : ℂ :=
  ∑ p ∈ g4FareyNoncentralPairs R a₀ q₀,
    Goldbach.Notes.Note0001.g4FareyPoissonTerm η N (R : ℝ) α p

/-- A single rapid-decay constant works for every noncentral Farey
fraction on a fixed major arc. Unlike the pointwise existential
estimate, this exposes one constant that can be used in a finite sum. -/
theorem g4_major_arc_noncentral_poisson_term_bound_uniform
    (m : ℕ) (hm : 1 < m)
    (η N R α β : ℝ) (a₀ q₀ : ℕ)
    (hq₀ : 0 < q₀) (ha₀ : a₀ < q₀)
    (hcop₀ : Nat.Coprime a₀ q₀)
    (hη : 0 < η) (hηle : η ≤ 1)
    (hR : 1 ≤ R) (hsize : 10 * R ^ 2 ≤ η * N)
    (hq₀R : (q₀ : ℝ) ≤ R)
    (hβ : |β| ≤ R / ((q₀ : ℝ) * N))
    (hα : α = (a₀ : ℝ) / (q₀ : ℝ) + β) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a q : ℕ), 0 < q → a < q → Nat.Coprime a q →
        (q : ℝ) ≤ R → (a, q) ≠ (a₀, q₀) →
        ‖Goldbach.Notes.Note0001.g4FareyPoissonTerm
            η N R α (a, q)‖ ≤
          C / (((9 / 10 : ℝ) * (η * N / R ^ 2)) ^ m) := by
  obtain ⟨C, hC, hrapid⟩ :=
    Goldbach.Notes.Note0001.g4_bump_poisson_series_rapid_decay_uniform m hm
  refine ⟨C, hC, ?_⟩
  intro a q hq ha hcop hqR hpair
  let T : ℝ := η * N * (q : ℝ) / R
  let L : ℝ := (9 / 10 : ℝ) * (η * N / R ^ 2)
  let δ : ℝ := (a : ℝ) / (q : ℝ) - α
  have hRpos : 0 < R := by linarith
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast hq
  have hqge : 1 ≤ (q : ℝ) := by
    exact_mod_cast (show 1 ≤ q by omega)
  have hq₀pos : 0 < (q₀ : ℝ) := by exact_mod_cast hq₀
  have hNpos : 0 < N := by nlinarith [hsize, hR, hη]
  have hηNpos : 0 < η * N := mul_pos hη hNpos
  have hT : 1 ≤ T := by
    apply (show 1 ≤ η * N * (q : ℝ) / R from ?_)
    apply (le_div_iff₀ hRpos).2
    have hsizeq :=
      mul_le_mul_of_nonneg_right hsize (le_of_lt hqpos)
    nlinarith [hsizeq, hR, hqge]
  have hL : 0 < L := by
    dsimp [L]
    exact mul_pos (by norm_num) (div_pos hηNpos (sq_pos_of_pos hRpos))
  have hqRlarge : (9 / 10 : ℝ) ≤ (q : ℝ) * R := by
    have hqRmul : 1 ≤ (q : ℝ) * R := by
      calc
        (1 : ℝ) = 1 * 1 := by ring
        _ ≤ (q : ℝ) * R :=
          mul_le_mul hqge hR (by norm_num) (le_of_lt hqpos)
    linarith
  have hscale_nonneg : 0 ≤ η * N / R ^ 2 :=
    div_nonneg (le_of_lt hηNpos) (sq_nonneg R)
  have hLT : L ≤ T := by
    dsimp [L, T]
    calc
      (9 / 10 : ℝ) * (η * N / R ^ 2) ≤
          (η * N / R ^ 2) * ((q : ℝ) * R) :=
        (by
          simpa only [mul_comm] using
            mul_le_mul_of_nonneg_left hqRlarge hscale_nonneg)
      _ = η * N * (q : ℝ) / R := by
        field_simp [ne_of_gt hRpos]
        <;> ring
  have hgap :=
    Goldbach.Notes.Note0001.g4_major_arc_noncentral_scaled_frequency_lower_bound
      hq hq₀ ha ha₀ hcop hcop₀ hpair η N R β
      hη hηle hR hsize hqR hq₀R hβ
  have hcircle :
      ‖((((a₀ : ℝ) / (q₀ : ℝ) -
          (a : ℝ) / (q : ℝ) + β) : ℝ) : UnitAddCircle)‖ =
        ‖(δ : UnitAddCircle)‖ := by
    have harg :
        (a₀ : ℝ) / (q₀ : ℝ) -
          (a : ℝ) / (q : ℝ) + β = -δ := by
      dsimp [δ]
      rw [hα]
      ring
    rw [harg, AddCircle.coe_neg, norm_neg]
  have hfreq : L ≤ T * |δ - round δ| := by
    calc
      L ≤ (η * N * (q : ℝ) / R) *
          ‖((((a₀ : ℝ) / (q₀ : ℝ) -
            (a : ℝ) / (q : ℝ) + β) : ℝ) : UnitAddCircle)‖ := by
        simpa [L, T] using hgap
      _ = T * ‖(δ : UnitAddCircle)‖ := by rw [hcircle]
      _ = T * |δ - round δ| := by rw [UnitAddCircle.norm_eq]
  have hpoint := hrapid T δ L hT hL (by simpa [T] using hLT)
    (by simpa [T, δ] using hfreq)
  simpa [Goldbach.Notes.Note0001.g4FareyPoissonTerm, T, δ, L] using hpoint


/-- The complete noncentral major-arc Farey contribution is bounded
by the number of Farey fractions times one common rapid-decay bound.
The central fraction is deliberately excluded. -/
theorem g4_major_arc_noncentral_poisson_sum_bound
    (m : ℕ) (hm : 1 < m)
    (η N α β : ℝ) (R : ℕ) (a₀ q₀ : ℕ)
    (hq₀ : 0 < q₀) (ha₀ : a₀ < q₀)
    (hcop₀ : Nat.Coprime a₀ q₀)
    (hη : 0 < η) (hηle : η ≤ 1)
    (hR : 1 ≤ R)
    (hsize : 10 * (R : ℝ) ^ 2 ≤ η * N)
    (hq₀R : (q₀ : ℝ) ≤ R)
    (hβ : |β| ≤ (R : ℝ) / ((q₀ : ℝ) * N))
    (hα : α = (a₀ : ℝ) / (q₀ : ℝ) + β) :
    ∃ C : ℝ, 0 < C ∧
      ‖g4FareyNoncentralPoissonSum R η N α a₀ q₀‖ ≤
        4 * (R : ℝ) ^ 2 *
          (C / (((9 / 10 : ℝ) *
            (η * N / (R : ℝ) ^ 2)) ^ m)) := by
  obtain ⟨C, hC, huniform⟩ :=
    g4_major_arc_noncentral_poisson_term_bound_uniform
      m hm η N (R : ℝ) α β a₀ q₀ hq₀ ha₀ hcop₀
      hη hηle (by exact_mod_cast hR) hsize hq₀R hβ hα
  let L : ℝ := (9 / 10 : ℝ) * (η * N / (R : ℝ) ^ 2)
  have hR' : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hRpos : 0 < (R : ℝ) := lt_of_lt_of_le (by norm_num) hR'
  have hNpos : 0 < N := by nlinarith [hsize, hR', hη]
  have hηNpos : 0 < η * N := mul_pos hη hNpos
  have hL : 0 < L := by
    dsimp [L]
    exact mul_pos (by norm_num) (div_pos hηNpos (sq_pos_of_pos hRpos))
  have hpoint :
      ∀ p ∈ g4FareyNoncentralPairs R a₀ q₀,
        ‖Goldbach.Notes.Note0001.g4FareyPoissonTerm
          η N (R : ℝ) α p‖ ≤ C / L ^ m := by
    intro p hp
    have hpfilter :
        p ∈ (Goldbach.Notes.Note0001.g4FareyPairs R).filter
          (fun p => p ≠ (a₀, q₀)) := by
      change p ∈ g4FareyNoncentralPairs R a₀ q₀ at hp
      exact hp
    have hfilter := Finset.mem_filter.mp hpfilter
    have hbase := hfilter.1
    have hpair := hfilter.2
    change p ∈
      ((Finset.range (R + 1)).product (Finset.range (R + 1))).filter
        (fun p => 0 < p.2 ∧ p.1 < p.2 ∧ Nat.Coprime p.1 p.2) at hbase
    rcases Finset.mem_filter.mp hbase with ⟨hprod, hcond⟩
    rcases Finset.mem_product.mp hprod with ⟨hnum, hden⟩
    rcases hcond with ⟨hqpos, hap, hcop⟩
    have hqNat : p.2 ≤ R := by
      have hqRange := Finset.mem_range.mp hden
      omega
    have hqR : (p.2 : ℝ) ≤ (R : ℝ) := by
      exact_mod_cast hqNat
    have hterm := huniform p.1 p.2 hqpos hap hcop hqR hpair
    simpa [L] using hterm
  have hsum :=
    g4_norm_sum_le_card_mul_of_forall
      (g4FareyNoncentralPairs R a₀ q₀)
      (fun p =>
        Goldbach.Notes.Note0001.g4FareyPoissonTerm
          η N (R : ℝ) α p)
      (C / L ^ m)
      (le_of_lt (by positivity))
      hpoint
  have hsubset :
      g4FareyNoncentralPairs R a₀ q₀ ⊆
        Goldbach.Notes.Note0001.g4FareyPairs R := by
    intro p hp
    change p ∈ (Goldbach.Notes.Note0001.g4FareyPairs R).filter
      (fun p => p ≠ (a₀, q₀)) at hp
    exact (Finset.mem_filter.mp hp).1
  have hcardNat :=
    Finset.card_le_card hsubset
  have hcardReal :
      ((g4FareyNoncentralPairs R a₀ q₀).card : ℝ) ≤
        ((Goldbach.Notes.Note0001.g4FareyPairs R).card : ℝ) := by
    exact_mod_cast hcardNat
  have hcard :
      ((g4FareyNoncentralPairs R a₀ q₀).card : ℝ) ≤
        4 * (R : ℝ) ^ 2 :=
    le_trans hcardReal
      (Goldbach.Notes.Note0001.g4FareyPairs_card_le_four_R_sq hR)
  refine ⟨C, hC, ?_⟩
  change
    ‖∑ p ∈ g4FareyNoncentralPairs R a₀ q₀,
        Goldbach.Notes.Note0001.g4FareyPoissonTerm η N (R : ℝ) α p‖ ≤
      4 * (R : ℝ) ^ 2 * (C / L ^ m)
  calc
    ‖∑ p ∈ g4FareyNoncentralPairs R a₀ q₀,
        Goldbach.Notes.Note0001.g4FareyPoissonTerm η N (R : ℝ) α p‖ ≤
        ((g4FareyNoncentralPairs R a₀ q₀).card : ℝ) * (C / L ^ m) :=
      hsum
    _ ≤ 4 * (R : ℝ) ^ 2 * (C / L ^ m) :=
      mul_le_mul_of_nonneg_right hcard (le_of_lt (by positivity))


/-- One common rapid-decay constant controls every noncentral Farey
term on a minor arc, provided the selected central fraction is nearest
among all reduced fractions with denominator at most R. -/
theorem g4_minor_arc_noncentral_poisson_term_bound_uniform
    (m : ℕ) (hm : 1 < m)
    (η N R α : ℝ) (a₀ q₀ : ℕ)
    (hq₀ : 0 < q₀) (ha₀ : a₀ < q₀)
    (hcop₀ : Nat.Coprime a₀ q₀)
    (hη : 0 < η) (hN : 0 < N) (hR : 1 ≤ R)
    (hsize : 10 * R ^ 2 ≤ η * N)
    (hq₀R : (q₀ : ℝ) ≤ R)
    (hnearest :
      ∀ {a q : ℕ}, 0 < q → (q : ℝ) ≤ R →
        a < q → Nat.Coprime a q →
        ‖((((a₀ : ℝ) / (q₀ : ℝ) - α) : ℝ) : UnitAddCircle)‖ ≤
          ‖((((a : ℝ) / (q : ℝ) - α) : ℝ) : UnitAddCircle)‖) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a q : ℕ), 0 < q → a < q → Nat.Coprime a q →
        (q : ℝ) ≤ R → (a, q) ≠ (a₀, q₀) →
        ‖Goldbach.Notes.Note0001.g4FareyPoissonTerm
            η N R α (a, q)‖ ≤
          C / (((1 / 2 : ℝ) * (η * N / R ^ 2)) ^ m) := by
  obtain ⟨C, hC, hrapid⟩ :=
    Goldbach.Notes.Note0001.g4_bump_poisson_series_rapid_decay_uniform m hm
  refine ⟨C, hC, ?_⟩
  intro a q hq ha hcop hqR hpair
  let T : ℝ := η * N * (q : ℝ) / R
  let L : ℝ := (1 / 2 : ℝ) * (η * N / R ^ 2)
  let δ : ℝ := (a : ℝ) / (q : ℝ) - α
  have hRpos : 0 < R := by linarith
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast hq
  have hqge : 1 ≤ (q : ℝ) := by
    exact_mod_cast (show 1 ≤ q by omega)
  have hq₀pos : 0 < (q₀ : ℝ) := by exact_mod_cast hq₀
  have hηNpos : 0 < η * N := mul_pos hη hN
  have hT : 1 ≤ T := by
    apply (show 1 ≤ η * N * (q : ℝ) / R from ?_)
    apply (le_div_iff₀ hRpos).2
    have hsizeq :=
      mul_le_mul_of_nonneg_right hsize (le_of_lt hqpos)
    nlinarith [hsizeq, hR, hqge]
  have hL : 0 < L := by
    dsimp [L]
    exact mul_pos (by norm_num) (div_pos hηNpos (sq_pos_of_pos hRpos))
  have hqRlarge : (1 / 2 : ℝ) ≤ (q : ℝ) * R := by
    have hqRmul : 1 ≤ (q : ℝ) * R := by
      calc
        (1 : ℝ) = 1 * 1 := by ring
        _ ≤ (q : ℝ) * R :=
          mul_le_mul hqge hR (by norm_num) (le_of_lt hqpos)
    linarith
  have hscale_nonneg : 0 ≤ η * N / R ^ 2 :=
    div_nonneg (le_of_lt hηNpos) (sq_nonneg R)
  have hLT : L ≤ T := by
    dsimp [L, T]
    calc
      (1 / 2 : ℝ) * (η * N / R ^ 2) ≤
          (η * N / R ^ 2) * ((q : ℝ) * R) :=
        (by
          simpa only [mul_comm] using
            mul_le_mul_of_nonneg_left hqRlarge hscale_nonneg)
      _ = η * N * (q : ℝ) / R := by
        field_simp [ne_of_gt hRpos]
        <;> ring
  have hgap :=
    Goldbach.Notes.Note0001.g4_minor_arc_noncentral_scaled_frequency_lower_bound
      hq hq₀ ha ha₀ hcop hcop₀ hpair η N R
      hη hN hR hqR hq₀R α (hnearest hq hqR ha hcop)
  have hfreq : L ≤ T * |δ - round δ| := by
    calc
      L ≤ (η * N * (q : ℝ) / R) *
          ‖((((a : ℝ) / (q : ℝ) - α) : ℝ) : UnitAddCircle)‖ := by
        simpa [L, T] using hgap
      _ = T * ‖(δ : UnitAddCircle)‖ := by simp [T, δ]
      _ = T * |δ - round δ| := by rw [UnitAddCircle.norm_eq]
  have hpoint := hrapid T δ L hT hL (by simpa [T] using hLT)
    (by simpa [T, δ] using hfreq)
  simpa [Goldbach.Notes.Note0001.g4FareyPoissonTerm, T, δ, L] using hpoint


/-- The complete noncentral minor-arc Farey contribution is bounded
by the Farey cardinality times one uniform rapid-decay bound. The
nearest central fraction is excluded from this sum. -/
theorem g4_minor_arc_noncentral_poisson_sum_bound
    (m : ℕ) (hm : 1 < m)
    (η N α : ℝ) (R : ℕ) (a₀ q₀ : ℕ)
    (hq₀ : 0 < q₀) (ha₀ : a₀ < q₀)
    (hcop₀ : Nat.Coprime a₀ q₀)
    (hη : 0 < η) (hN : 0 < N) (hR : 1 ≤ R)
    (hsize : 10 * (R : ℝ) ^ 2 ≤ η * N)
    (hq₀R : (q₀ : ℝ) ≤ R)
    (hnearest :
      ∀ {a q : ℕ}, 0 < q → (q : ℝ) ≤ (R : ℝ) →
        a < q → Nat.Coprime a q →
        ‖((((a₀ : ℝ) / (q₀ : ℝ) - α) : ℝ) : UnitAddCircle)‖ ≤
          ‖((((a : ℝ) / (q : ℝ) - α) : ℝ) : UnitAddCircle)‖) :
    ∃ C : ℝ, 0 < C ∧
      ‖g4FareyNoncentralPoissonSum R η N α a₀ q₀‖ ≤
        4 * (R : ℝ) ^ 2 *
          (C / (((1 / 2 : ℝ) *
            (η * N / (R : ℝ) ^ 2)) ^ m)) := by
  obtain ⟨C, hC, huniform⟩ :=
    g4_minor_arc_noncentral_poisson_term_bound_uniform
      m hm η N (R : ℝ) α a₀ q₀ hq₀ ha₀ hcop₀ hη hN
      (by exact_mod_cast hR) hsize hq₀R hnearest
  let L : ℝ := (1 / 2 : ℝ) * (η * N / (R : ℝ) ^ 2)
  have hR' : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hRpos : 0 < (R : ℝ) := lt_of_lt_of_le (by norm_num) hR'
  have hηNpos : 0 < η * N := mul_pos hη hN
  have hL : 0 < L := by
    dsimp [L]
    exact mul_pos (by norm_num) (div_pos hηNpos (sq_pos_of_pos hRpos))
  have hpoint :
      ∀ p ∈ g4FareyNoncentralPairs R a₀ q₀,
        ‖Goldbach.Notes.Note0001.g4FareyPoissonTerm
          η N (R : ℝ) α p‖ ≤ C / L ^ m := by
    intro p hp
    have hpfilter :
        p ∈ (Goldbach.Notes.Note0001.g4FareyPairs R).filter
          (fun p => p ≠ (a₀, q₀)) := by
      change p ∈ g4FareyNoncentralPairs R a₀ q₀ at hp
      exact hp
    have hfilter := Finset.mem_filter.mp hpfilter
    have hbase := hfilter.1
    have hpair := hfilter.2
    change p ∈
      ((Finset.range (R + 1)).product (Finset.range (R + 1))).filter
        (fun p => 0 < p.2 ∧ p.1 < p.2 ∧ Nat.Coprime p.1 p.2) at hbase
    rcases Finset.mem_filter.mp hbase with ⟨hprod, hcond⟩
    rcases Finset.mem_product.mp hprod with ⟨hnum, hden⟩
    rcases hcond with ⟨hqpos, hap, hcop⟩
    have hqNat : p.2 ≤ R := by
      have hqRange := Finset.mem_range.mp hden
      omega
    have hqR : (p.2 : ℝ) ≤ (R : ℝ) := by
      exact_mod_cast hqNat
    have hterm := huniform p.1 p.2 hqpos hap hcop hqR hpair
    simpa [L] using hterm
  have hsum :=
    g4_norm_sum_le_card_mul_of_forall
      (g4FareyNoncentralPairs R a₀ q₀)
      (fun p =>
        Goldbach.Notes.Note0001.g4FareyPoissonTerm
          η N (R : ℝ) α p)
      (C / L ^ m)
      (le_of_lt (by positivity))
      hpoint
  have hsubset :
      g4FareyNoncentralPairs R a₀ q₀ ⊆
        Goldbach.Notes.Note0001.g4FareyPairs R := by
    intro p hp
    change p ∈ (Goldbach.Notes.Note0001.g4FareyPairs R).filter
      (fun p => p ≠ (a₀, q₀)) at hp
    exact (Finset.mem_filter.mp hp).1
  have hcardNat :=
    Finset.card_le_card hsubset
  have hcardReal :
      ((g4FareyNoncentralPairs R a₀ q₀).card : ℝ) ≤
        ((Goldbach.Notes.Note0001.g4FareyPairs R).card : ℝ) := by
    exact_mod_cast hcardNat
  have hcard :
      ((g4FareyNoncentralPairs R a₀ q₀).card : ℝ) ≤
        4 * (R : ℝ) ^ 2 :=
    le_trans hcardReal
      (Goldbach.Notes.Note0001.g4FareyPairs_card_le_four_R_sq hR)
  refine ⟨C, hC, ?_⟩
  change
    ‖∑ p ∈ g4FareyNoncentralPairs R a₀ q₀,
        Goldbach.Notes.Note0001.g4FareyPoissonTerm η N (R : ℝ) α p‖ ≤
      4 * (R : ℝ) ^ 2 * (C / L ^ m)
  calc
    ‖∑ p ∈ g4FareyNoncentralPairs R a₀ q₀,
        Goldbach.Notes.Note0001.g4FareyPoissonTerm η N (R : ℝ) α p‖ ≤
        ((g4FareyNoncentralPairs R a₀ q₀).card : ℝ) * (C / L ^ m) :=
      hsum
    _ ≤ 4 * (R : ℝ) ^ 2 * (C / L ^ m) :=
      mul_le_mul_of_nonneg_right hcard (le_of_lt (by positivity))


/-- A reduced numerator-denominator pair with denominator at most R
belongs to the finite Farey set used by the Poisson sum. -/
theorem g4FareyPairs_mem_of_reduced
    {R a q : ℕ}
    (hq : 0 < q) (ha : a < q)
    (hcop : Nat.Coprime a q) (hqR : q ≤ R) :
    (a, q) ∈ Goldbach.Notes.Note0001.g4FareyPairs R := by
  apply Finset.mem_filter.mpr
  constructor
  · apply Finset.mem_product.mpr
    constructor
    · simp only [Finset.mem_range]
      omega
    · simp only [Finset.mem_range]
      omega
  · exact ⟨hq, ha, hcop⟩


/-- Every denominator/residue index in the arithmetic expansion
is one of the reduced Farey pairs used by the Poisson-side sum. -/
theorem g4ArithmeticResidue_mem_farey
    {R q a : ℕ}
    (hq : q ∈ Finset.Icc 1 R)
    (ha : a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q)) :
    (a, q) ∈ Goldbach.Notes.Note0001.g4FareyPairs R := by
  have hq' := Finset.mem_Icc.mp hq
  have ha' := Finset.mem_filter.mp ha
  exact g4FareyPairs_mem_of_reduced
    (by omega)
    (Finset.mem_range.mp ha'.1)
    ha'.2
    hq'.2


/-- Reindex the complete finite collection of arithmetic
denominator/residue Poisson contributions by the canonical Farey
pair set. This is the finite combinatorial bridge between the
Ramanujan expansion and the Farey-side expression. -/
theorem g4ArithmeticFareyPoissonSum_eq
    (η N α : ℝ) (R : ℕ) :
    (∑ q ∈ Finset.Icc 1 R,
      ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        ∑' n : ℤ,
          Goldbach.Notes.Note0001.g4BumpCharacter
            ((a : ℝ) / (q : ℝ) - α) (n : ℝ) *
          Complex.ofReal
            (Goldbach.Notes.Note0001.g4BumpScale
              (η * N * (q : ℝ) / (R : ℝ)) (n : ℝ))) =
      Goldbach.Notes.Note0001.g4FareyPoissonSum R η N α := by
  classical
  rw [Finset.sum_sigma']
  refine Finset.sum_bij
    (fun x _ => (x.2, x.1)) ?_ ?_ ?_ ?_
  · intro x hx
    exact g4ArithmeticResidue_mem_farey
      (Finset.mem_sigma.mp hx).1
      (Finset.mem_sigma.mp hx).2
  · intro x hx y hy hxy
    cases x with
    | mk q a =>
      cases y with
      | mk q' a' =>
        simp only [Prod.mk.injEq] at hxy
        rcases hxy with ⟨ha, hq⟩
        subst q'
        subst a'
        rfl
  · intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hrect := Finset.mem_product.mp hp'.1
    have hq : p.2 ∈ Finset.Icc 1 R := by
      apply Finset.mem_Icc.mpr
      constructor
      · omega
      · have hqR := Finset.mem_range.mp hrect.2
        omega
    have ha : p.1 ∈ (Finset.range p.2).filter
        (fun a => Nat.Coprime a p.2) := by
      apply Finset.mem_filter.mpr
      constructor
      · exact Finset.mem_range.mpr hp'.2.2.1
      · exact hp'.2.2.2
    refine ⟨⟨p.2, p.1⟩, Finset.mem_sigma.mpr ⟨hq, ha⟩, ?_⟩
    rfl
  · intro x hx
    exact (Goldbach.Notes.Note0001.g4ArithmeticResidue_tsum_eq_farey_term
      η N α R x.2 x.1)


/-- The complete arithmetic Fourier input has the exact Farey-side
Poisson representation. The only infinite/finite interchange is
justified by Schwartz decay of each modulated kernel. -/
theorem g4ArithmeticFourierInput_tsum_eq_fareyPoissonSum
    {η N : ℝ} (hη : 0 < η) (hN : 0 < N)
    (R : ℕ) (α : ℝ) :
    (∑' n : ℤ,
      Goldbach.Notes.Note0001.g4ArithmeticFourierInput η N R α n) =
      Goldbach.Notes.Note0001.g4FareyPoissonSum R η N α := by
  classical
  have hterm :
      ∀ q ∈ Finset.Icc 1 R,
        ∀ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          Summable (fun n : ℤ =>
            Goldbach.Notes.Note0001.g4BumpCharacter
                ((a : ℝ) / (q : ℝ) - α) (n : ℝ) *
              Complex.ofReal
                (Goldbach.Notes.Note0001.g4BumpScale
                  (η * N * (q : ℝ) / (R : ℝ)) (n : ℝ))) := by
    intro q hq a ha
    have hT :
        0 < η * N * (q : ℝ) / (R : ℝ) :=
      Goldbach.Notes.Note0001.g4ArithmeticScale_pos hη hN hq
    simpa [Goldbach.Notes.Note0001.g4BumpPoissonInput] using
      Goldbach.Notes.Note0001.g4BumpPoissonInput_int_summable
        (η * N * (q : ℝ) / (R : ℝ))
        ((a : ℝ) / (q : ℝ) - α) hT
  have hsumResidues (q : ℕ) (hq : q ∈ Finset.Icc 1 R) :
      Summable (fun n : ℤ =>
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          Goldbach.Notes.Note0001.g4BumpCharacter
              ((a : ℝ) / (q : ℝ) - α) (n : ℝ) *
            Complex.ofReal
              (Goldbach.Notes.Note0001.g4BumpScale
                (η * N * (q : ℝ) / (R : ℝ)) (n : ℝ))) := by
    have hfinite :
        ∀ s : Finset ℕ,
          (∀ a ∈ s,
            Summable (fun n : ℤ =>
              Goldbach.Notes.Note0001.g4BumpCharacter
                  ((a : ℝ) / (q : ℝ) - α) (n : ℝ) *
                Complex.ofReal
                  (Goldbach.Notes.Note0001.g4BumpScale
                    (η * N * (q : ℝ) / (R : ℝ)) (n : ℝ)))) →
          Summable (fun n : ℤ =>
            ∑ a ∈ s,
              Goldbach.Notes.Note0001.g4BumpCharacter
                  ((a : ℝ) / (q : ℝ) - α) (n : ℝ) *
                Complex.ofReal
                  (Goldbach.Notes.Note0001.g4BumpScale
                    (η * N * (q : ℝ) / (R : ℝ)) (n : ℝ))) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          intro _
          simp
      | @insert a s ha ih =>
          intro hs
          simp only [Finset.sum_insert ha]
          exact (hs a (Finset.mem_insert_self a s)).add
            (ih (by
              intro b hb
              exact hs b (Finset.mem_insert_of_mem hb)))
    exact hfinite _ (by
      intro a ha
      exact hterm q hq a ha)
  calc
    (∑' n : ℤ,
        Goldbach.Notes.Note0001.g4ArithmeticFourierInput η N R α n) =
      ∑' n : ℤ,
        ∑ q ∈ Finset.Icc 1 R,
          ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            Goldbach.Notes.Note0001.g4BumpCharacter
                ((a : ℝ) / (q : ℝ) - α) (n : ℝ) *
              Complex.ofReal
                (Goldbach.Notes.Note0001.g4BumpScale
                  (η * N * (q : ℝ) / (R : ℝ)) (n : ℝ)) := by
        apply tsum_congr
        intro n
        exact Goldbach.Notes.Note0001.g4ArithmeticFourierInput_eq_reduced_residue_sum
          η N α R n
    _ = ∑ q ∈ Finset.Icc 1 R,
          ∑' n : ℤ,
            ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
              Goldbach.Notes.Note0001.g4BumpCharacter
                  ((a : ℝ) / (q : ℝ) - α) (n : ℝ) *
                Complex.ofReal
                  (Goldbach.Notes.Note0001.g4BumpScale
                    (η * N * (q : ℝ) / (R : ℝ)) (n : ℝ)) := by
        rw [Summable.tsum_finsetSum (by
          intro q hq
          exact hsumResidues q hq)]
    _ = ∑ q ∈ Finset.Icc 1 R,
          ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            ∑' n : ℤ,
              Goldbach.Notes.Note0001.g4BumpCharacter
                  ((a : ℝ) / (q : ℝ) - α) (n : ℝ) *
                Complex.ofReal
                  (Goldbach.Notes.Note0001.g4BumpScale
                    (η * N * (q : ℝ) / (R : ℝ)) (n : ℝ)) := by
        apply Finset.sum_congr rfl
        intro q hq
        exact Summable.tsum_finsetSum (by
          intro a ha
          exact hterm q hq a ha)
    _ = Goldbach.Notes.Note0001.g4FareyPoissonSum R η N α :=
      g4ArithmeticFareyPoissonSum_eq η N α R


/-- The noncentral Farey set is the Farey set with its chosen central
fraction erased. -/
theorem g4FareyNoncentralPairs_eq_erase
    (R a₀ q₀ : ℕ) :
    g4FareyNoncentralPairs R a₀ q₀ =
      (Goldbach.Notes.Note0001.g4FareyPairs R).erase (a₀, q₀) := by
  ext p
  simp [g4FareyNoncentralPairs, and_comm]


/-- Exact decomposition of the full Fourier-side Farey sum into the
chosen central rational contribution and all remaining fractions. -/
theorem g4FareyPoissonSum_eq_central_add_noncentral
    (R : ℕ) (η N α : ℝ) (a₀ q₀ : ℕ)
    (hcenter : (a₀, q₀) ∈ Goldbach.Notes.Note0001.g4FareyPairs R) :
    Goldbach.Notes.Note0001.g4FareyPoissonSum R η N α =
      Goldbach.Notes.Note0001.g4FareyPoissonTerm
          η N (R : ℝ) α (a₀, q₀) +
        g4FareyNoncentralPoissonSum R η N α a₀ q₀ := by
  classical
  have hnon := g4FareyNoncentralPairs_eq_erase R a₀ q₀
  unfold Goldbach.Notes.Note0001.g4FareyPoissonSum
    g4FareyNoncentralPoissonSum
  rw [hnon]
  calc
    (∑ p ∈ Goldbach.Notes.Note0001.g4FareyPairs R,
        Goldbach.Notes.Note0001.g4FareyPoissonTerm
          η N (R : ℝ) α p) =
      (∑ p ∈ (Goldbach.Notes.Note0001.g4FareyPairs R).erase (a₀, q₀),
        Goldbach.Notes.Note0001.g4FareyPoissonTerm
          η N (R : ℝ) α p) +
        Goldbach.Notes.Note0001.g4FareyPoissonTerm
          η N (R : ℝ) α (a₀, q₀) := by
            exact (Finset.sum_erase_add
              (Goldbach.Notes.Note0001.g4FareyPairs R)
              (fun p =>
                Goldbach.Notes.Note0001.g4FareyPoissonTerm
                  η N (R : ℝ) α p)
              hcenter).symm
    _ = Goldbach.Notes.Note0001.g4FareyPoissonTerm
          η N (R : ℝ) α (a₀, q₀) +
        (∑ p ∈ (Goldbach.Notes.Note0001.g4FareyPairs R).erase (a₀, q₀),
          Goldbach.Notes.Note0001.g4FareyPoissonTerm
            η N (R : ℝ) α p) := by
          abel


/-- The original major-arc estimate for the arithmetic Fourier
transform. The central rational contributes its fourth-order
small-frequency error; the central Poisson tail and every noncentral
Farey contribution are absorbed into the rapid-decay term. -/
theorem g4_major_arc_arithmetic_fourier_bound
    (m : ℕ) (hm : 1 < m)
    (η N α β : ℝ) (R : ℕ) (a₀ q₀ : ℕ)
    (hq₀ : 0 < q₀) (ha₀ : a₀ < q₀)
    (hcop₀ : Nat.Coprime a₀ q₀)
    (hη : 0 < η) (hηle : η ≤ 1)
    (hR : 1 ≤ R)
    (hsize : 10 * (R : ℝ) ^ 2 ≤ η * N)
    (hq₀R : (q₀ : ℝ) ≤ R)
    (hβ : |β| ≤ (R : ℝ) / ((q₀ : ℝ) * N))
    (hα : α = (a₀ : ℝ) / (q₀ : ℝ) + β) :
    ∃ Cquartic Ctail : ℝ, 0 ≤ Cquartic ∧ 0 < Ctail ∧
      ‖(∑' n : ℤ,
          Goldbach.Notes.Note0001.g4ArithmeticFourierInput η N R α n) - 1‖
        ≤ Cquartic * η ^ 4 +
          4 * (R : ℝ) ^ 2 *
            (Ctail /
              (((9 / 10 : ℝ) *
                (η * N / (R : ℝ) ^ 2)) ^ m)) := by
  have hR' : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hRpos : 0 < (R : ℝ) := lt_of_lt_of_le (by norm_num) hR'
  have hNpos : 0 < N := by nlinarith [hsize, hR', hη]
  have hηNpos : 0 < η * N := mul_pos hη hNpos
  have hq₀pos : 0 < (q₀ : ℝ) := by exact_mod_cast hq₀
  have hq₀ge : (1 : ℝ) ≤ (q₀ : ℝ) := by
    exact_mod_cast (show 1 ≤ q₀ by omega)
  let T : ℝ := η * N * (q₀ : ℝ) / (R : ℝ)
  let L : ℝ := (9 / 10 : ℝ) * (η * N / (R : ℝ) ^ 2)
  have hTpos : 0 < T := by
    dsimp [T]
    exact div_pos (mul_pos hηNpos hq₀pos) hRpos
  have hT : 1 ≤ T := by
    change 1 ≤ η * N * (q₀ : ℝ) / (R : ℝ)
    apply (le_div_iff₀ hRpos).2
    have hsizeq :=
      mul_le_mul_of_nonneg_right hsize (le_of_lt hq₀pos)
    nlinarith [hsizeq, hR', hq₀ge]
  have hηN_le_N : η * N ≤ N := by
    simpa using mul_le_mul_of_nonneg_right hηle (le_of_lt hNpos)
  have hNlower : 10 * (R : ℝ) ^ 2 ≤ N :=
    le_trans hsize hηN_le_N
  have hq₀Nlower :
      10 * (R : ℝ) ≤ (q₀ : ℝ) * N := by
    have hmul :=
      mul_le_mul_of_nonneg_right hNlower (le_of_lt hq₀pos)
    nlinarith [hmul, hR', hq₀ge]
  have hratio :
      (R : ℝ) / ((q₀ : ℝ) * N) ≤ (1 / 10 : ℝ) := by
    apply (div_le_iff₀ (mul_pos hq₀pos hNpos)).2
    nlinarith [hq₀Nlower]
  have hβsmall : |β| ≤ (1 / 10 : ℝ) :=
    le_trans hβ hratio
  have hround : round (-β) = 0 := by
    apply (round_eq_zero_iff).2
    simp only [Set.mem_Ico]
    have hb := abs_le.mp hβsmall
    constructor <;> linarith
  have hfrequency :
      (a₀ : ℝ) / (q₀ : ℝ) - α = -β := by
    rw [hα]
    ring
  obtain ⟨Cquartic, hCquartic, hquartic⟩ :=
    Goldbach.Notes.Note0001.g4_major_arc_central_fourier_quartic_bound
      η N (R : ℝ) (q₀ : ℝ) β
      hη hηle hR' hsize hq₀pos hq₀R hβ
  obtain ⟨Ccentral, hCcentral, hcentral⟩ :=
    Goldbach.Notes.Note0001.g4_bump_poisson_central_frequency_bound_periodic_uniform
      m hm
  have hcentralPoisson :
      ‖Goldbach.Notes.Note0001.g4FareyPoissonTerm
          η N (R : ℝ) α (a₀, q₀) -
        Goldbach.Notes.Note0001.g4BumpFourier (T * |β|)‖
        ≤ Ccentral / T ^ m := by
    rw [← Goldbach.Notes.Note0001.g4ArithmeticResidue_tsum_eq_farey_term
      η N α R a₀ q₀]
    simpa [Goldbach.Notes.Note0001.g4BumpPoissonInput,
      hfrequency, hround, T] using hcentral T (-β) hT
  have hquarticT :
      ‖Goldbach.Notes.Note0001.g4BumpFourier (T * |β|) - 1‖
        ≤ Cquartic * η ^ 4 := by
    simpa [T] using hquartic
  have hcentralOne :
      ‖Goldbach.Notes.Note0001.g4FareyPoissonTerm
          η N (R : ℝ) α (a₀, q₀) - 1‖
        ≤ Cquartic * η ^ 4 + Ccentral / T ^ m := by
    calc
      ‖Goldbach.Notes.Note0001.g4FareyPoissonTerm
            η N (R : ℝ) α (a₀, q₀) - 1‖ =
          ‖(Goldbach.Notes.Note0001.g4FareyPoissonTerm
                η N (R : ℝ) α (a₀, q₀) -
              Goldbach.Notes.Note0001.g4BumpFourier (T * |β|)) +
            (Goldbach.Notes.Note0001.g4BumpFourier (T * |β|) - 1)‖ := by
              congr 1
              abel
      _ ≤
          ‖Goldbach.Notes.Note0001.g4FareyPoissonTerm
              η N (R : ℝ) α (a₀, q₀) -
            Goldbach.Notes.Note0001.g4BumpFourier (T * |β|)‖ +
          ‖Goldbach.Notes.Note0001.g4BumpFourier (T * |β|) - 1‖ :=
        norm_add_le _ _
      _ ≤ Cquartic * η ^ 4 + Ccentral / T ^ m :=
        by nlinarith [hquarticT, hcentralPoisson]
  obtain ⟨Cnoncentral, hCnoncentral, hnoncentral⟩ :=
    g4_major_arc_noncentral_poisson_sum_bound
      m hm η N α β R a₀ q₀
      hq₀ ha₀ hcop₀ hη hηle hR hsize hq₀R hβ hα
  have hLpos : 0 < L := by
    dsimp [L]
    exact mul_pos (by norm_num) (div_pos hηNpos (sq_pos_of_pos hRpos))
  have hq₀Rlarge : (9 / 10 : ℝ) ≤ (q₀ : ℝ) * (R : ℝ) := by
    have hq₀Rmul : (1 : ℝ) ≤ (q₀ : ℝ) * (R : ℝ) := by
      nlinarith [hq₀ge, hR']
    linarith
  have hscale_nonneg : 0 ≤ η * N / (R : ℝ) ^ 2 :=
    div_nonneg (le_of_lt hηNpos) (sq_nonneg (R : ℝ))
  have hLT : L ≤ T := by
    dsimp [L, T]
    calc
      (9 / 10 : ℝ) * (η * N / (R : ℝ) ^ 2) ≤
          (η * N / (R : ℝ) ^ 2) * ((q₀ : ℝ) * (R : ℝ)) :=
        (by
          simpa only [mul_comm] using
            mul_le_mul_of_nonneg_left hq₀Rlarge hscale_nonneg)
      _ = η * N * (q₀ : ℝ) / (R : ℝ) := by
        field_simp [ne_of_gt hRpos]
        <;> ring
  have hpow : L ^ m ≤ T ^ m :=
    pow_le_pow_left₀ (le_of_lt hLpos) hLT m
  have hcentralTail :
      Ccentral / T ^ m ≤
        4 * (R : ℝ) ^ 2 * (Ccentral / L ^ m) := by
    calc
      Ccentral / T ^ m ≤ Ccentral / L ^ m :=
        div_le_div_of_nonneg_left
          (le_of_lt hCcentral) (pow_pos hLpos m) hpow
      _ ≤ 4 * (R : ℝ) ^ 2 * (Ccentral / L ^ m) := by
        have hfactor : (1 : ℝ) ≤ 4 * (R : ℝ) ^ 2 := by
          nlinarith [hR']
        have hratio_nonneg : 0 ≤ Ccentral / L ^ m := by positivity
        simpa using (mul_le_mul_of_nonneg_right hfactor hratio_nonneg)
  have hcombined :
      Ccentral / T ^ m +
          4 * (R : ℝ) ^ 2 * (Cnoncentral / L ^ m)
        ≤
      4 * (R : ℝ) ^ 2 *
          ((Cnoncentral + Ccentral) / L ^ m) := by
    calc
      Ccentral / T ^ m +
          4 * (R : ℝ) ^ 2 * (Cnoncentral / L ^ m)
          ≤
        4 * (R : ℝ) ^ 2 * (Ccentral / L ^ m) +
          4 * (R : ℝ) ^ 2 * (Cnoncentral / L ^ m) :=
        add_le_add hcentralTail le_rfl
      _ = 4 * (R : ℝ) ^ 2 *
          ((Cnoncentral + Ccentral) / L ^ m) := by ring
  have hq₀Rnat : q₀ ≤ R := by exact_mod_cast hq₀R
  have hcenter :
      (a₀, q₀) ∈ Goldbach.Notes.Note0001.g4FareyPairs R :=
    g4FareyPairs_mem_of_reduced hq₀ ha₀ hcop₀ hq₀Rnat
  have hglobal :
      (∑' n : ℤ,
        Goldbach.Notes.Note0001.g4ArithmeticFourierInput η N R α n) =
        Goldbach.Notes.Note0001.g4FareyPoissonSum R η N α :=
    g4ArithmeticFourierInput_tsum_eq_fareyPoissonSum hη hNpos R α
  have hsplit :=
    g4FareyPoissonSum_eq_central_add_noncentral R η N α a₀ q₀ hcenter
  have hmajor :
      ‖(∑' n : ℤ,
          Goldbach.Notes.Note0001.g4ArithmeticFourierInput η N R α n) - 1‖
        ≤
      Cquartic * η ^ 4 +
        4 * (R : ℝ) ^ 2 *
          ((Cnoncentral + Ccentral) / L ^ m) := by
    rw [hglobal, hsplit]
    calc
      ‖(Goldbach.Notes.Note0001.g4FareyPoissonTerm
            η N (R : ℝ) α (a₀, q₀) +
          g4FareyNoncentralPoissonSum R η N α a₀ q₀) - 1‖
          ≤
        ‖Goldbach.Notes.Note0001.g4FareyPoissonTerm
            η N (R : ℝ) α (a₀, q₀) - 1‖ +
          ‖g4FareyNoncentralPoissonSum R η N α a₀ q₀‖ := by
            have heq :
                (Goldbach.Notes.Note0001.g4FareyPoissonTerm
                    η N (R : ℝ) α (a₀, q₀) +
                  g4FareyNoncentralPoissonSum R η N α a₀ q₀) - 1 =
                  (Goldbach.Notes.Note0001.g4FareyPoissonTerm
                    η N (R : ℝ) α (a₀, q₀) - 1) +
                  g4FareyNoncentralPoissonSum R η N α a₀ q₀ := by
              ring
            rw [heq]
            exact norm_add_le _ _
      _ ≤
        (Cquartic * η ^ 4 + Ccentral / T ^ m) +
          4 * (R : ℝ) ^ 2 * (Cnoncentral / L ^ m) :=
        add_le_add hcentralOne (by simpa [L] using hnoncentral)
      _ =
        Cquartic * η ^ 4 +
          (Ccentral / T ^ m +
            4 * (R : ℝ) ^ 2 * (Cnoncentral / L ^ m)) := by ring
      _ ≤
        Cquartic * η ^ 4 +
          4 * (R : ℝ) ^ 2 *
            ((Cnoncentral + Ccentral) / L ^ m) :=
        by
          linarith [hcombined]
  refine ⟨Cquartic, Cnoncentral + Ccentral, hCquartic,
    add_pos hCnoncentral hCcentral, ?_⟩
  simpa [L] using hmajor


/-- Uniform minor-arc-sized bound for the arithmetic Fourier input.
Choose a nearest reduced Farey fraction, bound its central Poisson term
by the global L¹ norm of the kernel Fourier transform plus its Poisson
tail, and aggregate all other fractions by rapid decay. -/
theorem g4_minor_arc_arithmetic_fourier_bound
    (m : ℕ) (hm : 1 < m)
    (η N α : ℝ) (R : ℕ)
    (hη : 0 < η) (hN : 0 < N) (hR : 1 ≤ R)
    (hsize : 10 * (R : ℝ) ^ 2 ≤ η * N) :
    ∃ C : ℝ, 0 < C ∧
      ‖(∑' n : ℤ,
          Goldbach.Notes.Note0001.g4ArithmeticFourierInput η N R α n)‖ ≤
        25 / 7 +
          4 * (R : ℝ) ^ 2 *
            (C / (((1 / 2 : ℝ) *
              (η * N / (R : ℝ) ^ 2)) ^ m)) := by
  classical
  obtain ⟨a₀, q₀, hq₀, hq₀Nat, ha₀, hcop₀, hnearest⟩ :=
    Goldbach.Notes.Note0001.g4_exists_nearest_farey_fraction
      (R := R) hR α
  have hR' : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hRpos : 0 < (R : ℝ) := lt_of_lt_of_le (by norm_num) hR'
  have hq₀pos : 0 < (q₀ : ℝ) := by exact_mod_cast hq₀
  have hq₀ge : (1 : ℝ) ≤ (q₀ : ℝ) := by
    exact_mod_cast (show 1 ≤ q₀ by omega)
  have hq₀R : (q₀ : ℝ) ≤ (R : ℝ) := by
    exact_mod_cast hq₀Nat
  have hηNpos : 0 < η * N := mul_pos hη hN
  let T : ℝ := η * N * (q₀ : ℝ) / (R : ℝ)
  let L : ℝ := (1 / 2 : ℝ) * (η * N / (R : ℝ) ^ 2)
  let δ : ℝ := (a₀ : ℝ) / (q₀ : ℝ) - α
  have hTpos : 0 < T := by
    dsimp [T]
    exact div_pos (mul_pos hηNpos hq₀pos) hRpos
  have hT : 1 ≤ T := by
    dsimp [T]
    apply (le_div_iff₀ hRpos).2
    have hsizeq :=
      mul_le_mul_of_nonneg_right hsize (le_of_lt hq₀pos)
    nlinarith [hsizeq, hR', hq₀ge]
  obtain ⟨Ccentral, hCcentral, hcentral⟩ :=
    Goldbach.Notes.Note0001.g4_bump_poisson_central_frequency_bound_periodic_uniform
      m hm
  have hcentralPoisson :
      ‖Goldbach.Notes.Note0001.g4FareyPoissonTerm
          η N (R : ℝ) α (a₀, q₀) -
        Goldbach.Notes.Note0001.g4BumpFourier
          (T * |δ - (round δ : ℝ)|)‖ ≤ Ccentral / T ^ m := by
    rw [← Goldbach.Notes.Note0001.g4ArithmeticResidue_tsum_eq_farey_term
      η N α R a₀ q₀]
    simpa [Goldbach.Notes.Note0001.g4BumpPoissonInput, T, δ] using
      hcentral T δ hT
  have hfourier :
      ‖Goldbach.Notes.Note0001.g4BumpFourier
          (T * |δ - (round δ : ℝ)|)‖ ≤ 25 / 7 :=
    Goldbach.Notes.Note0001.g4BumpFourier_norm_le _
  have hcentralNorm :
      ‖Goldbach.Notes.Note0001.g4FareyPoissonTerm
          η N (R : ℝ) α (a₀, q₀)‖ ≤
        25 / 7 + Ccentral / T ^ m := by
    calc
      ‖Goldbach.Notes.Note0001.g4FareyPoissonTerm
            η N (R : ℝ) α (a₀, q₀)‖ =
          ‖(Goldbach.Notes.Note0001.g4FareyPoissonTerm
                η N (R : ℝ) α (a₀, q₀) -
              Goldbach.Notes.Note0001.g4BumpFourier
                (T * |δ - (round δ : ℝ)|)) +
            Goldbach.Notes.Note0001.g4BumpFourier
              (T * |δ - (round δ : ℝ)|)‖ := by
                congr 1
                abel
      _ ≤
          ‖Goldbach.Notes.Note0001.g4FareyPoissonTerm
              η N (R : ℝ) α (a₀, q₀) -
            Goldbach.Notes.Note0001.g4BumpFourier
              (T * |δ - (round δ : ℝ)|)‖ +
          ‖Goldbach.Notes.Note0001.g4BumpFourier
              (T * |δ - (round δ : ℝ)|)‖ :=
        norm_add_le _ _
      _ ≤ Ccentral / T ^ m + 25 / 7 := by
        nlinarith [hcentralPoisson, hfourier]
      _ = 25 / 7 + Ccentral / T ^ m := by ring
  have hnearestReal :
      ∀ {a q : ℕ}, 0 < q → (q : ℝ) ≤ (R : ℝ) →
        a < q → Nat.Coprime a q →
        ‖((((a₀ : ℝ) / (q₀ : ℝ) - α) : ℝ) : UnitAddCircle)‖ ≤
          ‖((((a : ℝ) / (q : ℝ) - α) : ℝ) : UnitAddCircle)‖ := by
    intro a q hq hqR ha hcop
    apply hnearest hq
    · exact_mod_cast hqR
    · exact ha
    · exact hcop
  obtain ⟨Cnoncentral, hCnoncentral, hnoncentral⟩ :=
    g4_minor_arc_noncentral_poisson_sum_bound
      m hm η N α R a₀ q₀
      hq₀ ha₀ hcop₀ hη hN hR hsize hq₀R hnearestReal
  have hLpos : 0 < L := by
    dsimp [L]
    exact mul_pos (by norm_num) (div_pos hηNpos (sq_pos_of_pos hRpos))
  have hq₀Rlarge : (1 / 2 : ℝ) ≤ (q₀ : ℝ) * (R : ℝ) := by
    nlinarith [hq₀ge, hR']
  have hscale_nonneg : 0 ≤ η * N / (R : ℝ) ^ 2 :=
    div_nonneg (le_of_lt hηNpos) (sq_nonneg (R : ℝ))
  have hLT : L ≤ T := by
    dsimp [L, T]
    calc
      (1 / 2 : ℝ) * (η * N / (R : ℝ) ^ 2) ≤
          (η * N / (R : ℝ) ^ 2) *
            ((q₀ : ℝ) * (R : ℝ)) :=
        (by
          simpa only [mul_comm] using
            mul_le_mul_of_nonneg_left hq₀Rlarge hscale_nonneg)
      _ = η * N * (q₀ : ℝ) / (R : ℝ) := by
        field_simp [ne_of_gt hRpos]
        <;> ring
  have hpow : L ^ m ≤ T ^ m :=
    pow_le_pow_left₀ (le_of_lt hLpos) hLT m
  have hcentralTail :
      Ccentral / T ^ m ≤
        4 * (R : ℝ) ^ 2 * (Ccentral / L ^ m) := by
    calc
      Ccentral / T ^ m ≤ Ccentral / L ^ m :=
        div_le_div_of_nonneg_left
          (le_of_lt hCcentral) (pow_pos hLpos m) hpow
      _ ≤ 4 * (R : ℝ) ^ 2 * (Ccentral / L ^ m) := by
        have hfactor : (1 : ℝ) ≤ 4 * (R : ℝ) ^ 2 := by
          nlinarith [hR']
        have hratio_nonneg : 0 ≤ Ccentral / L ^ m := by positivity
        simpa using
          (mul_le_mul_of_nonneg_right hfactor hratio_nonneg)
  have hcombined :
      Ccentral / T ^ m +
          4 * (R : ℝ) ^ 2 * (Cnoncentral / L ^ m)
        ≤
      4 * (R : ℝ) ^ 2 *
          ((Cnoncentral + Ccentral) / L ^ m) := by
    calc
      Ccentral / T ^ m +
          4 * (R : ℝ) ^ 2 * (Cnoncentral / L ^ m)
          ≤
        4 * (R : ℝ) ^ 2 * (Ccentral / L ^ m) +
          4 * (R : ℝ) ^ 2 * (Cnoncentral / L ^ m) :=
        add_le_add hcentralTail le_rfl
      _ = 4 * (R : ℝ) ^ 2 *
          ((Cnoncentral + Ccentral) / L ^ m) := by ring
  have hcenter :
      (a₀, q₀) ∈ Goldbach.Notes.Note0001.g4FareyPairs R :=
    g4FareyPairs_mem_of_reduced hq₀ ha₀ hcop₀ hq₀Nat
  have hglobal :
      (∑' n : ℤ,
        Goldbach.Notes.Note0001.g4ArithmeticFourierInput η N R α n) =
        Goldbach.Notes.Note0001.g4FareyPoissonSum R η N α :=
    g4ArithmeticFourierInput_tsum_eq_fareyPoissonSum hη hN R α
  have hsplit :=
    g4FareyPoissonSum_eq_central_add_noncentral R η N α a₀ q₀ hcenter
  have hnoncentralBound :
      ‖g4FareyNoncentralPoissonSum R η N α a₀ q₀‖ ≤
        4 * (R : ℝ) ^ 2 * (Cnoncentral / L ^ m) := by
    simpa [L] using hnoncentral
  have hminor :
      ‖(∑' n : ℤ,
          Goldbach.Notes.Note0001.g4ArithmeticFourierInput η N R α n)‖ ≤
        25 / 7 +
          4 * (R : ℝ) ^ 2 *
            ((Cnoncentral + Ccentral) / L ^ m) := by
    rw [hglobal, hsplit]
    calc
      ‖Goldbach.Notes.Note0001.g4FareyPoissonTerm
            η N (R : ℝ) α (a₀, q₀) +
          g4FareyNoncentralPoissonSum R η N α a₀ q₀‖ ≤
        ‖Goldbach.Notes.Note0001.g4FareyPoissonTerm
            η N (R : ℝ) α (a₀, q₀)‖ +
          ‖g4FareyNoncentralPoissonSum R η N α a₀ q₀‖ :=
            norm_add_le _ _
      _ ≤ (25 / 7 + Ccentral / T ^ m) +
          4 * (R : ℝ) ^ 2 * (Cnoncentral / L ^ m) := by
            nlinarith [hcentralNorm, hnoncentralBound]
      _ = 25 / 7 +
          (Ccentral / T ^ m +
            4 * (R : ℝ) ^ 2 * (Cnoncentral / L ^ m)) := by ring
      _ ≤ 25 / 7 +
          4 * (R : ℝ) ^ 2 *
            ((Cnoncentral + Ccentral) / L ^ m) := by
              linarith [hcombined]
  refine ⟨Cnoncentral + Ccentral,
    add_pos hCnoncentral hCcentral, ?_⟩
  simpa [L] using hminor


/-! ### Explicit major and minor arcs on a real lift of the circle -/

/-- The inverse image on ℝ of the major arcs on 𝕋: a point is in a
major arc when it is within R/(qN), modulo an integer, of a reduced
fraction a/q with 1 ≤ q ≤ R. -/
def g4MajorArcLift (R : ℕ) (N α : ℝ) : Prop :=
  ∃ (a q : ℕ) (k : ℤ),
    0 < q ∧ q ≤ R ∧ a < q ∧ Nat.Coprime a q ∧
      |α - (a : ℝ) / (q : ℝ) - (k : ℝ)| ≤
        (R : ℝ) / ((q : ℝ) * N)

/-- The minor arcs are the complement of the major arcs. -/
def g4MinorArcLift (R : ℕ) (N α : ℝ) : Prop :=
  ¬ g4MajorArcLift R N α

/-- The arithmetic Fourier input is one-periodic in α, because every
frequency is sampled at an integer n. -/
theorem g4_arithmetic_fourier_input_int_periodic
    (η N α : ℝ) (R : ℕ) (z n : ℤ) :
    Goldbach.Notes.Note0001.g4ArithmeticFourierInput
        η N (R : ℕ) (α + (z : ℝ)) n =
      Goldbach.Notes.Note0001.g4ArithmeticFourierInput
        η N R α n := by
  unfold Goldbach.Notes.Note0001.g4ArithmeticFourierInput
  have hfreq :
      -(α + (z : ℝ)) = -α + ((-z : ℤ) : ℝ) := by
    push_cast
    ring
  rw [hfreq,
    Goldbach.Notes.Note0001.g4BumpCharacter_int_periodic (-α) (-z) n]

/-- Consequently the full arithmetic Fourier sum is one-periodic in
the real representative of the torus variable. -/
theorem g4_arithmetic_fourier_input_tsum_int_periodic
    (η N α : ℝ) (R : ℕ) (z : ℤ) :
    (∑' n : ℤ,
      Goldbach.Notes.Note0001.g4ArithmeticFourierInput
        η N R (α + (z : ℝ)) n) =
    ∑' n : ℤ,
      Goldbach.Notes.Note0001.g4ArithmeticFourierInput
        η N R α n := by
  apply tsum_congr
  intro n
  exact g4_arithmetic_fourier_input_int_periodic η N α R z n

/-- The major-arc estimate in the note, now stated for membership in
the explicitly defined major arcs rather than only for a chosen
center and local coordinate. -/
theorem g4_major_arc_lift_arithmetic_fourier_bound
    (m : ℕ) (hm : 1 < m)
    (η N α : ℝ) (R : ℕ)
    (hη : 0 < η) (hηle : η ≤ 1) (hR : 1 ≤ R)
    (hsize : 10 * (R : ℝ) ^ 2 ≤ η * N)
    (hmem : g4MajorArcLift R N α) :
    ∃ Cquartic Ctail : ℝ, 0 ≤ Cquartic ∧ 0 < Ctail ∧
      ‖(∑' n : ℤ,
          Goldbach.Notes.Note0001.g4ArithmeticFourierInput η N R α n) - 1‖
        ≤ Cquartic * η ^ 4 +
          4 * (R : ℝ) ^ 2 *
            (Ctail /
              (((9 / 10 : ℝ) *
                (η * N / (R : ℝ) ^ 2)) ^ m)) := by
  rcases hmem with
    ⟨a₀, q₀, k, hq₀, hq₀Rnat, ha₀, hcop₀, hβdist⟩
  let α₀ : ℝ := α - (k : ℝ)
  let β : ℝ := α₀ - (a₀ : ℝ) / (q₀ : ℝ)
  have hβeq : β = α - (a₀ : ℝ) / (q₀ : ℝ) - (k : ℝ) := by
    dsimp [β, α₀]
    ring
  have hβ : |β| ≤ (R : ℝ) / ((q₀ : ℝ) * N) := by
    rw [hβeq]
    exact hβdist
  have hαrepr :
      α₀ = (a₀ : ℝ) / (q₀ : ℝ) + β := by
    dsimp [α₀, β]
    ring
  have hq₀R : (q₀ : ℝ) ≤ (R : ℝ) := by
    exact_mod_cast hq₀Rnat
  obtain ⟨Cquartic, Ctail, hCquartic, hCtail, hbound⟩ :=
    g4_major_arc_arithmetic_fourier_bound
      m hm η N α₀ β R a₀ q₀
      hq₀ ha₀ hcop₀ hη hηle hR hsize hq₀R hβ hαrepr
  have hα₀ : α₀ + (k : ℝ) = α := by
    dsimp [α₀]
    ring
  have hsum :
      (∑' n : ℤ,
        Goldbach.Notes.Note0001.g4ArithmeticFourierInput η N R α n) =
      (∑' n : ℤ,
        Goldbach.Notes.Note0001.g4ArithmeticFourierInput η N R α₀ n) := by
    apply tsum_congr
    intro n
    rw [← hα₀]
    exact g4_arithmetic_fourier_input_int_periodic η N α₀ R k n
  refine ⟨Cquartic, Ctail, hCquartic, hCtail, ?_⟩
  rw [hsum]
  exact hbound

/-- The minor-arc estimate is in fact uniform in α, and therefore
applies in particular on the complement of the major arcs. -/
theorem g4_minor_arc_lift_arithmetic_fourier_bound
    (m : ℕ) (hm : 1 < m)
    (η N α : ℝ) (R : ℕ)
    (hη : 0 < η) (hN : 0 < N) (hR : 1 ≤ R)
    (hsize : 10 * (R : ℝ) ^ 2 ≤ η * N)
    (_hminor : g4MinorArcLift R N α) :
    ∃ C : ℝ, 0 < C ∧
      ‖(∑' n : ℤ,
          Goldbach.Notes.Note0001.g4ArithmeticFourierInput η N R α n)‖
        ≤ 25 / 7 +
          4 * (R : ℝ) ^ 2 *
            (C /
              (((1 / 2 : ℝ) *
                (η * N / (R : ℝ) ^ 2)) ^ m)) := by
  exact g4_minor_arc_arithmetic_fourier_bound
    m hm η N α R hη hN hR hsize


/-! ### The inverse-eighth-root parameter choice -/

/-- Algebraic encoding of the parameter choice η = R^(-1/8).
The positivity condition selects the positive eighth root uniquely. -/
def g4EtaInverseEighthRootCondition (R : ℕ) (η : ℝ) : Prop :=
  0 < η ∧ η ^ 8 * (R : ℝ) = 1

/-- A concrete positive inverse eighth root, expressed by three square roots. -/
noncomputable def g4EtaInverseEighthRoot (R : ℕ) : ℝ :=
  Real.sqrt (Real.sqrt (Real.sqrt ((R : ℝ)⁻¹)))

/-- The inverse-eighth-root parameter exists for every positive integer cutoff. -/
theorem g4_eta_inverse_eighth_root_exists
    {R : ℕ} (hR : 1 ≤ R) :
    g4EtaInverseEighthRootCondition R (g4EtaInverseEighthRoot R) := by
  have hRpos : 0 < (R : ℝ) := by
    exact_mod_cast (show 0 < R by omega)
  let x : ℝ := (R : ℝ)⁻¹
  let y : ℝ := Real.sqrt x
  let z : ℝ := Real.sqrt y
  let η : ℝ := Real.sqrt z
  have hx : 0 < x := by
    dsimp [x]
    exact inv_pos.mpr hRpos
  have hy : 0 < y := Real.sqrt_pos.2 hx
  have hz : 0 < z := Real.sqrt_pos.2 hy
  have hηpos : 0 < η := Real.sqrt_pos.2 hz
  have hy2 : y ^ 2 = x := Real.sq_sqrt (le_of_lt hx)
  have hz2 : z ^ 2 = y := Real.sq_sqrt (le_of_lt hy)
  have hη2 : η ^ 2 = z := Real.sq_sqrt (le_of_lt hz)
  have hη8 : η ^ 8 = x := by
    calc
      η ^ 8 = (η ^ 2) ^ 4 := by ring
      _ = z ^ 4 := by rw [hη2]
      _ = (z ^ 2) ^ 2 := by ring
      _ = y ^ 2 := by rw [hz2]
      _ = x := hy2
  have hmul : η ^ 8 * (R : ℝ) = 1 := by
    rw [hη8]
    dsimp [x]
    field_simp [ne_of_gt hRpos]
  have hηdef : η = g4EtaInverseEighthRoot R := by
    rfl
  rw [← hηdef]
  exact ⟨hηpos, hmul⟩

/-- Positivity makes the algebraic inverse-eighth-root choice unique. -/
theorem g4_eta_inverse_eighth_root_unique
    {R : ℕ} (hR : 1 ≤ R) {η₁ η₂ : ℝ}
    (hη₁ : g4EtaInverseEighthRootCondition R η₁)
    (hη₂ : g4EtaInverseEighthRootCondition R η₂) :
    η₁ = η₂ := by
  have hRpos : 0 < (R : ℝ) := by
    exact_mod_cast (show 0 < R by omega)
  have hpow : η₁ ^ 8 = η₂ ^ 8 := by
    calc
      η₁ ^ 8 = (η₁ ^ 8 * (R : ℝ)) / (R : ℝ) := by
        field_simp [ne_of_gt hRpos]
      _ = (η₂ ^ 8 * (R : ℝ)) / (R : ℝ) := by
        rw [hη₁.2, hη₂.2]
      _ = η₂ ^ 8 := by
        field_simp [ne_of_gt hRpos]
  have hroot₁ :
      (η₁ ^ 8) ^ ((8 : ℝ)⁻¹) = η₁ :=
    Real.pow_rpow_inv_natCast (le_of_lt hη₁.1) (by norm_num)
  have hroot₂ :
      (η₂ ^ 8) ^ ((8 : ℝ)⁻¹) = η₂ :=
    Real.pow_rpow_inv_natCast (le_of_lt hη₂.1) (by norm_num)
  rw [hpow] at hroot₁
  exact hroot₁.symm.trans hroot₂

/-- For R ≥ 1, the inverse-eighth-root choice has 0 < η ≤ 1. -/
theorem g4_eta_inverse_eighth_root_le_one
    {R : ℕ} {η : ℝ}
    (hR : 1 ≤ R)
    (hη : g4EtaInverseEighthRootCondition R η) :
    η ≤ 1 := by
  have hRreal : (1 : ℝ) ≤ (R : ℝ) := by
    exact_mod_cast hR
  have hη8le : η ^ 8 ≤ 1 := by
    calc
      η ^ 8 = η ^ 8 * 1 := by ring
      _ ≤ η ^ 8 * (R : ℝ) :=
        mul_le_mul_of_nonneg_left hRreal (by positivity)
      _ = 1 := hη.2
  by_contra hnot
  have hηgt : 1 < η := lt_of_not_ge hnot
  have hη2 : 1 < η ^ 2 := by
    calc
      1 < η := hηgt
      _ = 1 * η := by ring
      _ < η * η := mul_lt_mul_of_pos_right hηgt (by positivity)
      _ = η ^ 2 := by ring
  have hη4 : 1 < η ^ 4 := by
    calc
      1 < η ^ 2 := hη2
      _ = η ^ 2 * 1 := by ring
      _ < η ^ 2 * η ^ 2 :=
        mul_lt_mul_of_pos_left hη2 (by positivity)
      _ = η ^ 4 := by ring
  have hη8 : 1 < η ^ 8 := by
    calc
      1 < η ^ 4 := hη4
      _ = η ^ 4 * 1 := by ring
      _ < η ^ 4 * η ^ 4 :=
        mul_lt_mul_of_pos_left hη4 (by positivity)
      _ = η ^ 8 := by ring
  linarith

/-- The eighth-power identity makes R²/η the positive eighth root
of R^17, exactly matching R^(17/8) in the note. -/
theorem g4_eta_scaled_R_eighth_power
    {R : ℕ} {η : ℝ}
    (hR : 1 ≤ R)
    (hη : g4EtaInverseEighthRootCondition R η) :
    ((R : ℝ) ^ 2 / η) ^ 8 = (R : ℝ) ^ 17 := by
  have hRreal : 0 < (R : ℝ) := by
    exact_mod_cast (show 0 < R by omega)
  rw [div_pow]
  apply (div_eq_iff (pow_ne_zero 8 (ne_of_gt hη.1))).2
  calc
    ((R : ℝ) ^ 2) ^ 8 = (R : ℝ) ^ 16 := by ring
    _ = (R : ℝ) ^ 17 * η ^ 8 := by
      calc
        (R : ℝ) ^ 16 = (R : ℝ) ^ 16 * 1 := by ring
        _ = (R : ℝ) ^ 16 * (η ^ 8 * (R : ℝ)) := by
          rw [← hη.2]
        _ = (R : ℝ) ^ 17 * η ^ 8 := by ring

/-- The positive eighth root identity gives the exact real-power
form of the scale appearing in the final parameter choice. -/
theorem g4_eta_scaled_R_rpow
    {R : ℕ} {η : ℝ}
    (hR : 1 ≤ R)
    (hη : g4EtaInverseEighthRootCondition R η) :
    (R : ℝ) ^ 2 / η = (R : ℝ) ^ (17 / 8 : ℝ) := by
  have hRpos : 0 < (R : ℝ) := by
    exact_mod_cast (show 0 < R by omega)
  have hApos : 0 < (R : ℝ) ^ 2 / η :=
    div_pos (pow_pos hRpos 2) hη.1
  have hA8 := g4_eta_scaled_R_eighth_power hR hη
  have hrootA :
      (((R : ℝ) ^ 2 / η) ^ 8) ^ ((8 : ℝ)⁻¹) =
        (R : ℝ) ^ 2 / η :=
    Real.pow_rpow_inv_natCast (le_of_lt hApos) (by norm_num)
  have hrootB :
      ((R : ℝ) ^ 17) ^ ((8 : ℝ)⁻¹) =
        (R : ℝ) ^ (17 / 8 : ℝ) := by
    have hexp : (17 : ℝ) * (8 : ℝ)⁻¹ = (17 / 8 : ℝ) := by
      norm_num
    calc
      ((R : ℝ) ^ 17) ^ ((8 : ℝ)⁻¹) =
          (R : ℝ) ^ ((17 : ℝ) * (8 : ℝ)⁻¹) :=
        (Real.rpow_natCast_mul (le_of_lt hRpos) 17 ((8 : ℝ)⁻¹)).symm
      _ = (R : ℝ) ^ (17 / 8 : ℝ) := by rw [hexp]
  rw [hA8] at hrootA
  exact hrootA.symm.trans hrootB

/-- With η = R^(-1/8), the size condition 10 R² ≤ ηN is
equivalent to 10 R^(17/8) ≤ N, written without fractional powers. -/
theorem g4_eta_inverse_eighth_root_size_iff
    {R : ℕ} {η N : ℝ}
    (hη : g4EtaInverseEighthRootCondition R η) :
    10 * (R : ℝ) ^ 2 ≤ η * N ↔
      10 * ((R : ℝ) ^ 2 / η) ≤ N := by
  constructor
  · intro h
    have hmul : 10 * (R : ℝ) ^ 2 ≤ N * η := by
      nlinarith [h]
    have hdiv : (10 * (R : ℝ) ^ 2) / η ≤ N :=
      (div_le_iff₀ hη.1).2 hmul
    calc
      10 * ((R : ℝ) ^ 2 / η) =
          (10 * (R : ℝ) ^ 2) / η := by ring
      _ ≤ N := hdiv
  · intro h
    have hdiv : (10 * (R : ℝ) ^ 2) / η ≤ N := by
      calc
        (10 * (R : ℝ) ^ 2) / η =
            10 * ((R : ℝ) ^ 2 / η) := by ring
        _ ≤ N := h
    have hmul : 10 * (R : ℝ) ^ 2 ≤ N * η :=
      (div_le_iff₀ hη.1).1 hdiv
    nlinarith [hmul]

/-- The original size hypothesis is equivalent to the displayed
(R^{17/8}) condition, with the exponent interpreted as a real power. -/
theorem g4_eta_inverse_eighth_root_size_iff_rpow
    {R : ℕ} {η N : ℝ}
    (hR : 1 ≤ R)
    (hη : g4EtaInverseEighthRootCondition R η) :
    10 * (R : ℝ) ^ (17 / 8 : ℝ) ≤ N ↔
      10 * (R : ℝ) ^ 2 ≤ η * N := by
  rw [← g4_eta_scaled_R_rpow hR hη]
  exact (g4_eta_inverse_eighth_root_size_iff hη).symm

/-! ### The asymptotic power-parameter regime -/

/-- For 0 < θ < 8/17, the explicit threshold
N₀ = 10^(1/(1 - 17θ/8)) guarantees the final scale R = N^θ
has 1 ≤ R and 10 R^(17/8) ≤ N. -/
theorem g4_power_parameter_condition_of_large
    (θ N : ℝ) (hθpos : 0 < θ) (hθlt : θ < 8 / 17)
    (hNlarge :
      (10 : ℝ) ^ (1 / (1 - θ * (17 / 8 : ℝ))) ≤ N) :
    1 ≤ N ^ θ ∧
      10 * (N ^ θ) ^ (17 / 8 : ℝ) ≤ N := by
  let δ : ℝ := 1 - θ * (17 / 8 : ℝ)
  have hδ : 0 < δ := by
    dsimp [δ]
    nlinarith
  have hN₀gt1 : 1 < (10 : ℝ) ^ (1 / δ) :=
    Real.one_lt_rpow (by norm_num) (by positivity)
  have hNpos : 0 < N := lt_of_lt_of_le (by positivity) hNlarge
  have hNgt1 : 1 < N := by
    apply lt_of_lt_of_le hN₀gt1
    simpa [δ] using hNlarge
  have h10pow : ((10 : ℝ) ^ (1 / δ)) ^ δ = 10 := by
    rw [← Real.rpow_mul (by positivity : 0 ≤ (10 : ℝ))]
    have hinv : (1 / δ) * δ = 1 := by
      field_simp [ne_of_gt hδ]
    rw [hinv]
    norm_num
  have h10le : 10 ≤ N ^ δ := by
    calc
      10 = ((10 : ℝ) ^ (1 / δ)) ^ δ := h10pow.symm
      _ ≤ N ^ δ :=
        Real.rpow_le_rpow (by positivity)
          (by simpa [δ] using hNlarge) hδ.le
  have hsum : θ * (17 / 8 : ℝ) + δ = 1 := by
    dsimp [δ]
    ring
  have hfactor : N ^ (θ * (17 / 8 : ℝ)) * N ^ δ = N := by
    rw [← Real.rpow_add hNpos]
    rw [hsum]
    simp
  have hmain : 10 * N ^ (θ * (17 / 8 : ℝ)) ≤ N := by
    calc
      10 * N ^ (θ * (17 / 8 : ℝ)) =
          N ^ (θ * (17 / 8 : ℝ)) * 10 := by ring
      _ ≤ N ^ (θ * (17 / 8 : ℝ)) * N ^ δ :=
        mul_le_mul_of_nonneg_left h10le
          (le_of_lt (Real.rpow_pos_of_pos hNpos _))
      _ = N := hfactor
  refine ⟨Real.one_le_rpow hNgt1.le hθpos.le, ?_⟩
  calc
    10 * (N ^ θ) ^ (17 / 8 : ℝ) =
        10 * N ^ (θ * (17 / 8 : ℝ)) := by
          rw [← Real.rpow_mul (le_of_lt hNpos) θ (17 / 8 : ℝ)]
    _ ≤ N := hmain

/-- For every fixed 0 < θ < 8/17, the power-parameter inequalities
hold for all sufficiently large N. -/
theorem g4_power_parameter_condition_eventually
    (θ : ℝ) (hθpos : 0 < θ) (hθlt : θ < 8 / 17) :
    ∃ N₀ : ℝ, 0 < N₀ ∧
      ∀ N : ℝ, N₀ ≤ N →
        1 ≤ N ^ θ ∧
        10 * (N ^ θ) ^ (17 / 8 : ℝ) ≤ N := by
  refine ⟨(10 : ℝ) ^ (1 / (1 - θ * (17 / 8 : ℝ))), by positivity, ?_⟩
  intro N hNlarge
  exact g4_power_parameter_condition_of_large θ N hθpos hθlt hNlarge

/-- The eventual power bound also holds for any nonnegative integer
cutoff R no larger than the real scale N^θ. -/
theorem g4_power_parameter_condition_of_cutoff_le
    (θ N : ℝ) (R : ℕ)
    (hθpos : 0 < θ) (hθlt : θ < 8 / 17)
    (hNlarge :
      (10 : ℝ) ^ (1 / (1 - θ * (17 / 8 : ℝ))) ≤ N)
    (hRle : (R : ℝ) ≤ N ^ θ) :
    10 * (R : ℝ) ^ (17 / 8 : ℝ) ≤ N := by
  have hRpow :
      (R : ℝ) ^ (17 / 8 : ℝ) ≤ (N ^ θ) ^ (17 / 8 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hRle (by norm_num)
  have hNpow :=
    (g4_power_parameter_condition_of_large θ N hθpos hθlt hNlarge).2
  calc
    10 * (R : ℝ) ^ (17 / 8 : ℝ) ≤
        10 * (N ^ θ) ^ (17 / 8 : ℝ) :=
      mul_le_mul_of_nonneg_left hRpow (by norm_num)
    _ ≤ N := hNpow

/-- Major-arc bound with η supplied through the inverse-eighth-root
parameter condition from the final parameter choice in the note. -/
theorem g4_major_arc_lift_arithmetic_fourier_bound_of_eta_choice
    (m : ℕ) (hm : 1 < m)
    (η N α : ℝ) (R : ℕ)
    (hη : g4EtaInverseEighthRootCondition R η)
    (hR : 1 ≤ R)
    (hsize : 10 * (R : ℝ) ^ 2 ≤ η * N)
    (hmem : g4MajorArcLift R N α) :
    ∃ Cquartic Ctail : ℝ, 0 ≤ Cquartic ∧ 0 < Ctail ∧
      ‖(∑' n : ℤ,
          Goldbach.Notes.Note0001.g4ArithmeticFourierInput η N R α n) - 1‖
        ≤ Cquartic * η ^ 4 +
          4 * (R : ℝ) ^ 2 *
            (Ctail /
              (((9 / 10 : ℝ) *
                (η * N / (R : ℝ) ^ 2)) ^ m)) := by
  exact g4_major_arc_lift_arithmetic_fourier_bound
    m hm η N α R hη.1 (g4_eta_inverse_eighth_root_le_one hR hη)
    hR hsize hmem


/-- The final power-parameter regime supplies the size hypothesis for
the major-arc estimate, with the concrete choice η = R^(-1/8). -/
theorem g4_power_parameter_major_arc_bound
    (m : ℕ) (hm : 1 < m)
    (θ N α : ℝ) (R : ℕ)
    (hθpos : 0 < θ) (hθlt : θ < 8 / 17)
    (hNlarge :
      (10 : ℝ) ^ (1 / (1 - θ * (17 / 8 : ℝ))) ≤ N)
    (hR : 1 ≤ R)
    (hRle : (R : ℝ) ≤ N ^ θ)
    (hmem : g4MajorArcLift R N α) :
    ∃ Cquartic Ctail : ℝ, 0 ≤ Cquartic ∧ 0 < Ctail ∧
      ‖(∑' n : ℤ,
          Goldbach.Notes.Note0001.g4ArithmeticFourierInput
            (g4EtaInverseEighthRoot R) N R α n) - 1‖
        ≤ Cquartic * (g4EtaInverseEighthRoot R) ^ 4 +
          4 * (R : ℝ) ^ 2 *
            (Ctail /
              (((9 / 10 : ℝ) *
                (g4EtaInverseEighthRoot R * N / (R : ℝ) ^ 2)) ^ m)) := by
  have hη : g4EtaInverseEighthRootCondition R
      (g4EtaInverseEighthRoot R) :=
    g4_eta_inverse_eighth_root_exists hR
  have hR17 : 10 * (R : ℝ) ^ (17 / 8 : ℝ) ≤ N :=
    g4_power_parameter_condition_of_cutoff_le
      θ N R hθpos hθlt hNlarge hRle
  have hsize :
      10 * (R : ℝ) ^ 2 ≤
        g4EtaInverseEighthRoot R * N :=
    (g4_eta_inverse_eighth_root_size_iff_rpow hR hη).1 hR17
  exact g4_major_arc_lift_arithmetic_fourier_bound_of_eta_choice
    m hm (g4EtaInverseEighthRoot R) N α R hη hR hsize hmem

/-- The same final power-parameter regime supplies the size hypothesis
for the minor-arc estimate, with η = R^(-1/8). -/
theorem g4_power_parameter_minor_arc_bound
    (m : ℕ) (hm : 1 < m)
    (θ N α : ℝ) (R : ℕ)
    (hθpos : 0 < θ) (hθlt : θ < 8 / 17)
    (hNlarge :
      (10 : ℝ) ^ (1 / (1 - θ * (17 / 8 : ℝ))) ≤ N)
    (hR : 1 ≤ R)
    (hRle : (R : ℝ) ≤ N ^ θ)
    (hminor : g4MinorArcLift R N α) :
    ∃ Cminor : ℝ, 0 < Cminor ∧
      ‖(∑' n : ℤ,
          Goldbach.Notes.Note0001.g4ArithmeticFourierInput
            (g4EtaInverseEighthRoot R) N R α n)‖
        ≤ 25 / 7 +
          4 * (R : ℝ) ^ 2 *
            (Cminor /
              (((1 / 2 : ℝ) *
                (g4EtaInverseEighthRoot R * N / (R : ℝ) ^ 2)) ^ m)) := by
  have hη : g4EtaInverseEighthRootCondition R
      (g4EtaInverseEighthRoot R) :=
    g4_eta_inverse_eighth_root_exists hR
  have hR17 : 10 * (R : ℝ) ^ (17 / 8 : ℝ) ≤ N :=
    g4_power_parameter_condition_of_cutoff_le
      θ N R hθpos hθlt hNlarge hRle
  have hsize :
      10 * (R : ℝ) ^ 2 ≤
        g4EtaInverseEighthRoot R * N :=
    (g4_eta_inverse_eighth_root_size_iff_rpow hR hη).1 hR17
  have hNpos : 0 < N := by
    have hbase : 0 < (10 : ℝ) ^ (1 / (1 - θ * (17 / 8 : ℝ))) :=
      Real.rpow_pos_of_pos (by norm_num) _
    exact lt_of_lt_of_le hbase hNlarge
  exact g4_minor_arc_lift_arithmetic_fourier_bound
    m hm (g4EtaInverseEighthRoot R) N α R hη.1 hNpos hR hsize hminor
