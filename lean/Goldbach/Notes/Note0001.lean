import Mathlib

/-!
# Research Note 0001: exact algebraic core of the fourth-order kernel

This module formalizes the finite coefficient arithmetic and the
core-interval plateau/support consequences for the kernel G₄ in
Note 0001. The smooth bump construction, proof that the normalized
bump is C∞, Fourier Taylor remainder, Schwartz decay, Poisson
summation, and major/minor-arc estimates remain separate analytic
obligations.
-/

namespace Goldbach.Notes.Note0001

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
  have ha₁ : |t / scale₁| ≤ 3 / 4 := by
    rw [abs_div, abs_of_pos (by norm_num [scale₁])]
    calc
      |t| / scale₁ ≤ 1 / scale₁ :=
        div_le_div_of_nonneg_right ht (by norm_num [scale₁])
      _ ≤ 3 / 4 := by norm_num [scale₁]
  have ha₂ : |t / scale₂| ≤ 3 / 4 := by
    rw [abs_div, abs_of_pos (by norm_num [scale₂])]
    calc
      |t| / scale₂ ≤ 1 / scale₂ :=
        div_le_div_of_nonneg_right ht (by norm_num [scale₂])
      _ ≤ 3 / 4 := by norm_num [scale₂]
  have hψ₁ := hplateau (t / scale₁) ha₁
  have hψ₂ := hplateau (t / scale₂) ha₂
  unfold g4Kernel psiScale coeff₁ coeff₂
  rw [hψ₁, hψ₂]
  norm_num [scale₁, scale₂]
  <;> ring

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
  have ha₁ : 7 / 8 < |t / scale₁| := by
    rw [abs_div, abs_of_pos (by norm_num [scale₁])]
    apply (lt_div_iff₀ (by norm_num [scale₁] : (0 : ℝ) < scale₁)).2
    nlinarith [abs_nonneg t]
  have ha₂ : 7 / 8 < |t / scale₂| := by
    rw [abs_div, abs_of_pos (by norm_num [scale₂])]
    apply (lt_div_iff₀ (by norm_num [scale₂] : (0 : ℝ) < scale₂)).2
    nlinarith [abs_nonneg t]
  have hψ₁ := hsupp (t / scale₁) ha₁
  have hψ₂ := hsupp (t / scale₂) ha₂
  simp [g4Kernel, psiScale, hψ₁, hψ₂]

end Goldbach.Notes.Note0001
