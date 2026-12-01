import Mathlib

/-!
# Research Note 0001: exact algebraic core of the fourth-order kernel

This module formalizes the explicit smooth bump and several exact
properties of the fourth-order kernel G₄ in Note 0001. The Fourier
Taylor remainder, Schwartz decay, Poisson summation, and
major/minor-arc estimates remain separate analytic obligations.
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
This is kept as a symbolic algebraic definition; the integral
change-of-variables theorem for the actual bump is a separate task.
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

end Goldbach.Notes.Note0001
