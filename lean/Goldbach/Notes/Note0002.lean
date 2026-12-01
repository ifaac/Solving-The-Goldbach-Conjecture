import Mathlib

/-!
# Research Note 0002: higher-order Lagrange-kernel foundations

This module formalizes the real node geometry for the Lagrange
dilation grid and the implication from polynomial reproduction to
moment cancellation. It does not yet construct the Lagrange weights
from the product formula, prove the rational identity for the
m-th moment, or formalize the smooth-kernel/Fourier estimates.
-/

namespace Goldbach.Notes.Note0002

/-- The squared dilation nodes, indexed from zero through m-1. -/
noncomputable def gridNodeX (m : ℕ) (j : Fin m) : ℝ :=
  (9 / 4 : ℝ) + (7 / 4) * ((j.val : ℝ) / ((m - 1 : ℕ) : ℝ))

/-- The dilation nodes a_j = sqrt(x_j). -/
noncomputable def gridNodeA (m : ℕ) (j : Fin m) : ℝ :=
  Real.sqrt (gridNodeX m j)

/--
The grid node x_j lies in [9/4,4] for m≥2. The index has been
shifted by one relative to the paper, so Fin m corresponds to
j=1,...,m.
-/
theorem gridNodeX_bounds
    (m : ℕ) (hm : 2 ≤ m) (j : Fin m) :
    (9 / 4 : ℝ) ≤ gridNodeX m j ∧ gridNodeX m j ≤ 4 := by
  have hmpos : 0 < m - 1 := by omega
  have hden : 0 < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hmpos
  have hjle : j.val ≤ m - 1 := by omega
  have hjleR : (j.val : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hjle
  have hjnonneg : 0 ≤ (j.val : ℝ) := by positivity
  have hratio0 :
      0 ≤ (j.val : ℝ) / ((m - 1 : ℕ) : ℝ) :=
    div_nonneg hjnonneg (le_of_lt hden)
  have hratio1 :
      (j.val : ℝ) / ((m - 1 : ℕ) : ℝ) ≤ 1 := by
    apply (div_le_iff₀ hden).2
    simpa using hjleR
  constructor
  · unfold gridNodeX
    nlinarith
  · unfold gridNodeX
    nlinarith

/-- The squared nodes are strictly increasing in the index. -/
theorem gridNodeX_strict_mono
    (m : ℕ) (hm : 2 ≤ m) {i j : Fin m} (hij : i < j) :
    gridNodeX m i < gridNodeX m j := by
  have hmpos : 0 < m - 1 := by omega
  have hden : 0 < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hmpos
  have hval : i.val < j.val := Fin.lt_def.mp hij
  have hvalR : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hval
  have hratio :
      (i.val : ℝ) / ((m - 1 : ℕ) : ℝ) <
        (j.val : ℝ) / ((m - 1 : ℕ) : ℝ) :=
    div_lt_div_of_pos_right hvalR hden
  unfold gridNodeX
  nlinarith

/--
The dilation scales a_j lie in [3/2,2], matching the scale range
in Note 0002.
-/
theorem gridNodeA_bounds
    (m : ℕ) (hm : 2 ≤ m) (j : Fin m) :
    (3 / 2 : ℝ) ≤ gridNodeA m j ∧ gridNodeA m j ≤ 2 := by
  have hx := gridNodeX_bounds m hm j
  have hxnonneg : 0 ≤ gridNodeX m j := by
    linarith [hx.1]
  have hsqrt : (Real.sqrt (gridNodeX m j)) ^ 2 = gridNodeX m j :=
    Real.sq_sqrt hxnonneg
  have hsqrt_nonneg : 0 ≤ Real.sqrt (gridNodeX m j) :=
    Real.sqrt_nonneg _
  constructor <;> dsimp [gridNodeA] <;> nlinarith

/-- The dilation scales are strictly increasing. -/
theorem gridNodeA_strict_mono
    (m : ℕ) (hm : 2 ≤ m) {i j : Fin m} (hij : i < j) :
    gridNodeA m i < gridNodeA m j := by
  have hxi : gridNodeX m i < gridNodeX m j :=
    gridNodeX_strict_mono m hm hij
  have hnonneg : 0 ≤ gridNodeX m i := by
    have h := gridNodeX_bounds m hm i
    linarith
  simpa [gridNodeA] using Real.sqrt_lt_sqrt hnonneg hxi

/--
Polynomial reproduction at the nodes implies the moment identities.
This theorem isolates the exact logical step that turns Lagrange
interpolation into the vanishing moments of the kernel.
-/
theorem lagrange_moment_identity
    (m : ℕ) (weights x : Fin m → ℝ)
    (hreproduce :
      ∀ P : Polynomial ℝ,
        P.natDegree < m →
          (∑ j : Fin m, weights j * P.eval (x j)) = P.eval 0)
    (r : ℕ) (hr : r < m) :
    (∑ j : Fin m, weights j * (x j) ^ r) =
      if r = 0 then 1 else 0 := by
  let P : Polynomial ℝ := Polynomial.X ^ r
  have hdeg : P.natDegree < m := by
    simp [P]
    omega
  have h := hreproduce P hdeg
  by_cases hr0 : r = 0
  · subst r
    simpa [P] using h
  · simpa [P, hr0] using h

/-- The mass identity follows from polynomial reproduction. -/
theorem lagrange_weights_sum_one
    (m : ℕ) (hm : 0 < m) (weights x : Fin m → ℝ)
    (hreproduce :
      ∀ P : Polynomial ℝ,
        P.natDegree < m →
          (∑ j : Fin m, weights j * P.eval (x j)) = P.eval 0) :
    (∑ j : Fin m, weights j) = 1 := by
  have h := lagrange_moment_identity m weights x hreproduce 0 hm
  simpa using h

/--
All moments of orders 1,...,m-1 vanish for any weights that
reproduce polynomials of degree less than m at zero.
-/
theorem lagrange_weights_cancel_moments
    (m : ℕ) (weights x : Fin m → ℝ)
    (hreproduce :
      ∀ P : Polynomial ℝ,
        P.natDegree < m →
          (∑ j : Fin m, weights j * P.eval (x j)) = P.eval 0)
    (r : ℕ) (hrpos : 0 < r) (hrlt : r < m) :
    (∑ j : Fin m, weights j * (x j) ^ r) = 0 := by
  have h := lagrange_moment_identity m weights x hreproduce r hrlt
  simp [ne_of_gt hrpos] at h
  exact h

end Goldbach.Notes.Note0002
