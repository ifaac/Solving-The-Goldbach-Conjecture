import Mathlib
import Mathlib.LinearAlgebra.Lagrange

open scoped FourierTransform SchwartzMap

/-!
# Research Note 0002: higher-order Lagrange-kernel foundations

This module formalizes the real node geometry, the actual Lagrange
basis weights, polynomial reproduction, and the resulting moment
identities through the m-th moment. The smooth-bump construction,
analytic kernel/Fourier estimates, and major/minor-arc estimates
remain separate obligations.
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


/-- The actual Lagrange weight appearing in Note 0002, namely L_j(0). -/
noncomputable def lagrangeWeight (m : ℕ) (j : Fin m) : ℝ :=
  (Lagrange.basis Finset.univ (gridNodeX m) j).eval 0

/-- The grid nodes are pairwise distinct. -/
theorem gridNodeX_injective (m : ℕ) (hm : 2 ≤ m) :
    Function.Injective (gridNodeX m) := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (ne_of_lt (gridNodeX_strict_mono m hm hlt)) hij
  · exact (ne_of_gt (gridNodeX_strict_mono m hm hgt)) hij

/-- Polynomial interpolation at the grid nodes reproduces every
polynomial of degree less than m at zero. -/
theorem lagrange_reproduces_polynomials
    (m : ℕ) (hm : 2 ≤ m) (P : Polynomial ℝ)
    (hP : P.degree < (m : WithBot ℕ)) :
    P.eval 0 =
      ∑ j : Fin m, lagrangeWeight m j * P.eval (gridNodeX m j) := by
  have hInj : Set.InjOn (gridNodeX m)
      (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)) := by
    intro i hi j hj hij
    exact gridNodeX_injective m hm hij
  have hdeg : P.degree < (Finset.univ : Finset (Fin m)).card := by
    simpa using hP
  have hinterp :
      P = Lagrange.interpolate Finset.univ (gridNodeX m)
        (fun j : Fin m => P.eval (gridNodeX m j)) := by
    exact Lagrange.eq_interpolate hInj hdeg
  have hEval := congrArg (fun Q : Polynomial ℝ => Q.eval 0) hinterp
  rw [Lagrange.interpolate_apply] at hEval
  rw [Polynomial.eval_finsetSum] at hEval
  simp only [Polynomial.eval_mul, Polynomial.eval_C] at hEval
  simpa [lagrangeWeight, mul_comm] using hEval

/-- The product formula for the Lagrange weights is exactly the one
displayed in Note 0002. -/
theorem lagrangeWeight_eq_product
    (m : ℕ) (j : Fin m) :
    lagrangeWeight m j =
      ∏ i ∈ Finset.univ.erase j,
        ((-gridNodeX m i) / (gridNodeX m j - gridNodeX m i)) := by
  classical
  simp only [lagrangeWeight, Lagrange.basis, Lagrange.basisDivisor,
    Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X]
  apply Finset.prod_congr rfl
  intro i hi
  ring

/-- The true Lagrange weights have the mass and vanishing-moment
identities stated in Note 0002. -/
theorem lagrangeWeight_moment_identity
    (m r : ℕ) (hm : 2 ≤ m) (hr : r < m) :
    (∑ j : Fin m, lagrangeWeight m j * (gridNodeX m j) ^ r) =
      if r = 0 then 1 else 0 := by
  have hdeg : (Polynomial.X ^ r : Polynomial ℝ).degree < (m : WithBot ℕ) := by
    simpa using (show (r : WithBot ℕ) < m by exact_mod_cast hr)
  have h := lagrange_reproduces_polynomials m hm (Polynomial.X ^ r) hdeg
  by_cases hr0 : r = 0
  · subst r
    simpa using h.symm
  · simpa [hr0] using h.symm

/-- The mass of the actual Lagrange weights is one. -/
theorem lagrangeWeight_sum_one (m : ℕ) (hm : 2 ≤ m) :
    (∑ j : Fin m, lagrangeWeight m j) = 1 := by
  simpa using lagrangeWeight_moment_identity m 0 hm (by omega)

/-- Every moment of order 1 through m-1 vanishes for the actual
Lagrange weights. -/
theorem lagrangeWeight_cancel_moments
    (m r : ℕ) (hm : 2 ≤ m) (hrpos : 0 < r) (hrlt : r < m) :
    (∑ j : Fin m, lagrangeWeight m j * (gridNodeX m j) ^ r) = 0 := by
  simpa [ne_of_gt hrpos] using lagrangeWeight_moment_identity m r hm hrlt

/-- The degree-m nodal polynomial whose roots are the dilation nodes. -/
noncomputable def gridNodalPolynomial (m : ℕ) : Polynomial ℝ :=
  Lagrange.nodal Finset.univ (gridNodeX m)

/-- The auxiliary polynomial Π_{m-1}(x)=x^m-∏(x-x_j) has degree
strictly less than m. -/
noncomputable def momentRemainderPolynomial (m : ℕ) : Polynomial ℝ :=
  Polynomial.X ^ m - gridNodalPolynomial m

theorem momentRemainderPolynomial_degree_lt
    (m : ℕ) (_hm : 2 ≤ m) :
    (momentRemainderPolynomial m).degree < (m : WithBot ℕ) := by
  have hdegX : (Polynomial.X ^ m : Polynomial ℝ).degree = (m : WithBot ℕ) := by
    simp
  have hdegN : (gridNodalPolynomial m).degree = (m : WithBot ℕ) := by
    simp [gridNodalPolynomial, Lagrange.degree_nodal]
  have hnonzero : (Polynomial.X ^ m : Polynomial ℝ) ≠ 0 := by simp
  have hLCX : (Polynomial.X ^ m : Polynomial ℝ).leadingCoeff = 1 := by
    simp
  have hLCN : (gridNodalPolynomial m).leadingCoeff = 1 := by
    exact (Lagrange.nodal_monic (s := Finset.univ) (v := gridNodeX m)).leadingCoeff
  have hdegEq :
      (Polynomial.X ^ m : Polynomial ℝ).degree =
        (gridNodalPolynomial m).degree := hdegX.trans hdegN.symm
  have hLC :
      (Polynomial.X ^ m : Polynomial ℝ).leadingCoeff =
        (gridNodalPolynomial m).leadingCoeff := by
    calc
      (Polynomial.X ^ m : Polynomial ℝ).leadingCoeff = 1 := hLCX
      _ = (gridNodalPolynomial m).leadingCoeff := hLCN.symm
  have hsub :=
    Polynomial.degree_sub_lt_left hdegEq hnonzero hLC
  simpa [momentRemainderPolynomial, hdegX] using hsub

/-- At each interpolation node the auxiliary polynomial agrees
with x^m. -/
theorem momentRemainderPolynomial_eval_node
    (m : ℕ) (j : Fin m) :
    (momentRemainderPolynomial m).eval (gridNodeX m j) =
      (gridNodeX m j) ^ m := by
  simp [momentRemainderPolynomial, gridNodalPolynomial,
    Lagrange.eval_nodal_at_node]

/-- The explicit m-th moment identity from Note 0002:
Σ λ_j x_j^m = (-1)^(m+1) ∏ x_j. -/
theorem lagrangeWeight_moment_m
    (m : ℕ) (hm : 2 ≤ m) :
    (∑ j : Fin m, lagrangeWeight m j * (gridNodeX m j) ^ m) =
      (-1 : ℝ) ^ (m + 1) * ∏ j : Fin m, gridNodeX m j := by
  have hPiDeg := momentRemainderPolynomial_degree_lt m hm
  have hRepro := lagrange_reproduces_polynomials
    m hm (momentRemainderPolynomial m) hPiDeg
  have hsum :
      (∑ j : Fin m,
        lagrangeWeight m j * (gridNodeX m j) ^ m) =
          (momentRemainderPolynomial m).eval 0 := by
    calc
      (∑ j : Fin m,
          lagrangeWeight m j * (gridNodeX m j) ^ m) =
        ∑ j : Fin m,
          lagrangeWeight m j *
            (momentRemainderPolynomial m).eval (gridNodeX m j) := by
              apply Finset.sum_congr rfl
              intro j hj
              rw [momentRemainderPolynomial_eval_node]
      _ = (momentRemainderPolynomial m).eval 0 := hRepro.symm
  rw [hsum]
  have hprod :
      (∏ j : Fin m, -gridNodeX m j) =
        (-1 : ℝ) ^ m * ∏ j : Fin m, gridNodeX m j := by
    calc
      (∏ j : Fin m, -gridNodeX m j) =
          ∏ j : Fin m, (-1 : ℝ) * gridNodeX m j := by
            apply Finset.prod_congr rfl
            intro j hj
            ring
      _ = (∏ j : Fin m, (-1 : ℝ)) * ∏ j : Fin m, gridNodeX m j := by
            rw [Finset.prod_mul_distrib]
      _ = (-1 : ℝ) ^ m * ∏ j : Fin m, gridNodeX m j := by
            simp
  have hmpos : 0 < m := by omega
  have hzero : (0 : ℝ) ^ m = 0 := zero_pow (Nat.ne_of_gt hmpos)
  simp [momentRemainderPolynomial, gridNodalPolynomial, Lagrange.eval_nodal]
  rw [hprod, hzero]
  ring


/-! ### The explicit smooth cutoff -/

/-- The left transition argument in the bump from the note. -/
noncomputable def bumpLeftArg (t : ℝ) : ℝ :=
  (7 / 8 : ℝ) ^ 2 - t ^ 2

/-- The right transition argument in the bump from the note. -/
noncomputable def bumpRightArg (t : ℝ) : ℝ :=
  t ^ 2 - (3 / 4 : ℝ) ^ 2

/-- The denominator in the explicit bump construction. -/
noncomputable def bumpDenominator (t : ℝ) : ℝ :=
  expNegInvGlue (bumpLeftArg t) + expNegInvGlue (bumpRightArg t)

/-- The cutoff function \(\varphi\) in Research Note 0002. -/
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

/-- The normalized bump from Research Note 0002. -/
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


/-! ### Even moments of the normalized bump -/

/-- The integrand defining the even moment of order 2*r. -/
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


/-! ### Smooth compactly supported finite Lagrange kernel -/

/-- The dilated bump is infinitely differentiable at every nonzero scale. -/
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

/-- The normalized bump vanishes outside its defining support interval. -/
theorem bumpPsi_zero_of_abs_ge {t : ℝ}
    (ht : (7 / 8 : ℝ) ≤ |t|) : bumpPsi t = 0 := by
  simp [bumpPsi, bumpPhi_zero_of_abs_ge ht]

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

/-- The finite signed Lagrange kernel from Research Note 0002. -/
noncomputable def bumpFiniteKernel (m : ℕ) (t : ℝ) : ℝ :=
  ∑ j : Fin m, lagrangeWeight m j * bumpPsiScale (gridNodeA m j) t

/-- The finite kernel is infinitely differentiable. -/
theorem bumpFiniteKernel_contDiff (m : ℕ) (hm : 2 ≤ m) :
    ContDiff ℝ (⊤ : ℕ∞) (bumpFiniteKernel m) := by
  classical
  change ContDiff ℝ (⊤ : ℕ∞)
    (fun t : ℝ =>
      ∑ j ∈ (Finset.univ : Finset (Fin m)),
        lagrangeWeight m j * bumpPsiScale (gridNodeA m j) t)
  apply ContDiff.sum
  intro j hj
  have ha := gridNodeA_bounds m hm j
  have hweight :
      ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ => lagrangeWeight m j) :=
    contDiff_const
  exact hweight.mul (bumpPsiScale_contDiff (gridNodeA m j))

/-- The finite Lagrange kernel is even. -/
theorem bumpFiniteKernel_even (m : ℕ) (t : ℝ) :
    bumpFiniteKernel m (-t) = bumpFiniteKernel m t := by
  simp [bumpFiniteKernel, bumpPsiScale_even]

/-- The finite kernel vanishes outside [-7/4,7/4]. -/
theorem bumpFiniteKernel_zero_of_abs_ge (m : ℕ) (hm : 2 ≤ m)
    {t : ℝ} (ht : (7 / 4 : ℝ) ≤ |t|) :
    bumpFiniteKernel m t = 0 := by
  have hz (j : Fin m) :
      bumpPsiScale (gridNodeA m j) t = 0 := by
    have hAj := gridNodeA_bounds m hm j
    have hpos : 0 < gridNodeA m j :=
      lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3 / 2) hAj.1
    exact bumpPsiScale_zero_of_abs_ge (gridNodeA m j) hpos hAj.2 ht
  simp [bumpFiniteKernel, hz]

/-- The support of the finite kernel is contained in [-7/4,7/4]. -/
theorem bumpFiniteKernel_support_subset (m : ℕ) (hm : 2 ≤ m) :
    Function.support (bumpFiniteKernel m) ⊆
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
    exact bumpFiniteKernel_zero_of_abs_ge m hm hlarge
  · have hgt : (7 / 4 : ℝ) < t := lt_of_not_ge hright
    have hlarge : (7 / 4 : ℝ) ≤ |t| := by
      rw [abs_of_pos (by linarith : 0 < t)]
      linarith
    exact bumpFiniteKernel_zero_of_abs_ge m hm hlarge

/-- The finite kernel has compact support. -/
theorem bumpFiniteKernel_hasCompactSupport (m : ℕ) (hm : 2 ≤ m) :
    HasCompactSupport (bumpFiniteKernel m) :=
  HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc : IsCompact (Set.Icc (-(7 / 4 : ℝ)) (7 / 4)))
    (bumpFiniteKernel_support_subset m hm)

/-- The finite kernel is Lebesgue integrable. -/
theorem bumpFiniteKernel_integrable (m : ℕ) (hm : 2 ≤ m) :
    MeasureTheory.Integrable (bumpFiniteKernel m) :=
  (bumpFiniteKernel_contDiff m hm).continuous.integrable_of_hasCompactSupport
    (bumpFiniteKernel_hasCompactSupport m hm)


/-! ### Even moments of the finite Lagrange kernel -/

/-- Each dilated-bump moment integrand is infinitely differentiable. -/
theorem bumpPsiScaleMomentIntegrand_contDiff (a : ℝ) (r : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (bumpPsiScaleMomentIntegrand a r) := by
  have hpow :
      ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t ^ (2 * r)) :=
    (contDiff_id : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t)).pow (2 * r)
  change ContDiff ℝ (⊤ : ℕ∞)
    (fun t : ℝ => t ^ (2 * r) * bumpPsiScale a t)
  exact hpow.mul (bumpPsiScale_contDiff a)

/-- Each dilated-bump moment integrand is integrable. -/
theorem bumpPsiScaleMomentIntegrand_integrable (a : ℝ) (ha : 0 < a)
    (ha2 : a ≤ 2) (r : ℕ) :
    MeasureTheory.Integrable (bumpPsiScaleMomentIntegrand a r) :=
  (bumpPsiScaleMomentIntegrand_contDiff a r).continuous.integrable_of_hasCompactSupport
    (bumpPsiScale_hasCompactSupport a ha ha2).mul_left

/-- The moment integrand for the finite signed Lagrange kernel. -/
noncomputable def bumpKernelMomentIntegrand (m r : ℕ) (t : ℝ) : ℝ :=
  t ^ (2 * r) * bumpFiniteKernel m t

/-- The kernel moment integrand is infinitely differentiable. -/
theorem bumpKernelMomentIntegrand_contDiff (m r : ℕ) (hm : 2 ≤ m) :
    ContDiff ℝ (⊤ : ℕ∞) (bumpKernelMomentIntegrand m r) := by
  have hpow :
      ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t ^ (2 * r)) :=
    (contDiff_id : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t)).pow (2 * r)
  change ContDiff ℝ (⊤ : ℕ∞)
    (fun t : ℝ => t ^ (2 * r) * bumpFiniteKernel m t)
  exact hpow.mul (bumpFiniteKernel_contDiff m hm)

/-- Every even-moment integrand of the finite kernel is integrable. -/
theorem bumpKernelMomentIntegrand_integrable (m r : ℕ) (hm : 2 ≤ m) :
    MeasureTheory.Integrable (bumpKernelMomentIntegrand m r) :=
  (bumpKernelMomentIntegrand_contDiff m r hm).continuous.integrable_of_hasCompactSupport
    (bumpFiniteKernel_hasCompactSupport m hm).mul_left

/-- The even moments of the finite kernel are the corresponding
Lagrange moments multiplied by the even moment of the base bump. -/
theorem bumpFiniteKernel_evenMoment (m r : ℕ) (hm : 2 ≤ m) :
    (∫ t : ℝ, bumpKernelMomentIntegrand m r t) =
      bumpEvenMoment r *
        (∑ j : Fin m, lagrangeWeight m j * (gridNodeX m j) ^ r) := by
  classical
  have hfun (t : ℝ) :
      bumpKernelMomentIntegrand m r t =
        ∑ j ∈ (Finset.univ : Finset (Fin m)),
          lagrangeWeight m j *
            bumpPsiScaleMomentIntegrand (gridNodeA m j) r t := by
    simp only [bumpKernelMomentIntegrand, bumpFiniteKernel,
      bumpPsiScaleMomentIntegrand]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [show (fun t : ℝ => bumpKernelMomentIntegrand m r t) =
      (fun t : ℝ =>
        ∑ j ∈ (Finset.univ : Finset (Fin m)),
          lagrangeWeight m j *
            bumpPsiScaleMomentIntegrand (gridNodeA m j) r t) from funext hfun]
  rw [MeasureTheory.integral_finsetSum]
  · calc
      (∑ j ∈ (Finset.univ : Finset (Fin m)),
          ∫ t : ℝ,
            lagrangeWeight m j *
              bumpPsiScaleMomentIntegrand (gridNodeA m j) r t) =
        ∑ j ∈ (Finset.univ : Finset (Fin m)),
          lagrangeWeight m j *
            ((gridNodeA m j) ^ (2 * r) * bumpEvenMoment r) := by
              apply Finset.sum_congr rfl
              intro j hj
              have ha := gridNodeA_bounds m hm j
              have ha_pos : 0 < gridNodeA m j :=
                lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3 / 2) ha.1
              rw [MeasureTheory.integral_const_mul,
                bumpPsiScale_evenMoment (gridNodeA m j) ha_pos r]
      _ =
        ∑ j ∈ (Finset.univ : Finset (Fin m)),
          (lagrangeWeight m j * (gridNodeA m j) ^ (2 * r)) *
            bumpEvenMoment r := by
              apply Finset.sum_congr rfl
              intro j hj
              ring
      _ =
        (∑ j : Fin m,
          lagrangeWeight m j * (gridNodeA m j) ^ (2 * r)) *
            bumpEvenMoment r := by
              rw [← Finset.sum_mul]
      _ =
        (∑ j : Fin m,
          lagrangeWeight m j * (gridNodeX m j) ^ r) *
            bumpEvenMoment r := by
              congr 1
              apply Finset.sum_congr rfl
              intro j hj
              have hx : 0 ≤ gridNodeX m j := by
                have h := gridNodeX_bounds m hm j
                linarith
              apply congrArg (fun x : ℝ => lagrangeWeight m j * x)
              calc
                (gridNodeA m j) ^ (2 * r) =
                    ((gridNodeA m j) ^ 2) ^ r := by rw [← pow_mul]
                _ = (gridNodeX m j) ^ r := by
                    simp [gridNodeA, Real.sq_sqrt hx]
      _ =
        bumpEvenMoment r *
          (∑ j : Fin m,
            lagrangeWeight m j * (gridNodeX m j) ^ r) := by ring
  · intro j hj
    have ha := gridNodeA_bounds m hm j
    have ha_pos : 0 < gridNodeA m j :=
      lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3 / 2) ha.1
    exact (bumpPsiScaleMomentIntegrand_integrable
      (gridNodeA m j) ha_pos ha.2 r).const_mul (lagrangeWeight m j)

/-- The finite kernel has mass one. -/
theorem bumpFiniteKernel_mass (m : ℕ) (hm : 2 ≤ m) :
    ∫ t : ℝ, bumpFiniteKernel m t = 1 := by
  have h := bumpFiniteKernel_evenMoment m 0 hm
  simpa [bumpKernelMomentIntegrand, bumpEvenMoment_zero,
    lagrangeWeight_sum_one m hm] using h

/-- The even moments of orders 2 through 2m-2 vanish. -/
theorem bumpFiniteKernel_cancel_evenMoments (m r : ℕ)
    (hm : 2 ≤ m) (hrpos : 0 < r) (hrlt : r < m) :
    ∫ t : ℝ, bumpKernelMomentIntegrand m r t = 0 := by
  rw [bumpFiniteKernel_evenMoment m r hm,
    lagrangeWeight_cancel_moments m r hm hrpos hrlt]
  simp

/-- The first surviving even moment of the finite kernel is the
explicit m-th Lagrange moment times the positive base moment. -/
theorem bumpFiniteKernel_moment_m (m : ℕ) (hm : 2 ≤ m) :
    ∫ t : ℝ, bumpKernelMomentIntegrand m m t =
      (-1 : ℝ) ^ (m + 1) * bumpEvenMoment m *
        ∏ j : Fin m, gridNodeX m j := by
  rw [bumpFiniteKernel_evenMoment m m hm, lagrangeWeight_moment_m m hm]
  ring


/-! ### Rational resolvent identity for the Lagrange weights -/

/-- The nodal polynomial with its value at -s subtracted. -/
noncomputable def nodalResolventPolynomial (m : ℕ) (s : ℝ) : Polynomial ℝ :=
  gridNodalPolynomial m -
    Polynomial.C ((gridNodalPolynomial m).eval (-s))

/-- The quotient by X+s; it has degree at most m-1. -/
noncomputable def nodalResolventQuotient (m : ℕ) (s : ℝ) : Polynomial ℝ :=
  nodalResolventPolynomial m s /ₘ
    (Polynomial.X - Polynomial.C (-s))

/-- The numerator of the resolvent quotient has degree exactly m. -/
theorem nodalResolventPolynomial_degree
    (m : ℕ) (hm : 2 ≤ m) (s : ℝ) :
    (nodalResolventPolynomial m s).degree = (m : WithBot ℕ) := by
  have hNdeg :
      (gridNodalPolynomial m).degree = (m : WithBot ℕ) := by
    simp [gridNodalPolynomial, Lagrange.degree_nodal]
  have hNne : gridNodalPolynomial m ≠ 0 :=
    (Lagrange.nodal_monic (s := Finset.univ)
      (v := gridNodeX m)).ne_zero
  have hNnat : (gridNodalPolynomial m).natDegree = m := by
    have h := hNdeg
    rw [Polynomial.degree_eq_natDegree hNne] at h
    exact_mod_cast h
  have hpNat : (nodalResolventPolynomial m s).natDegree = m := by
    simp [nodalResolventPolynomial, hNnat]
  have hpne : nodalResolventPolynomial m s ≠ 0 := by
    intro hp
    rw [hp, Polynomial.natDegree_zero] at hpNat
    omega
  rw [Polynomial.degree_eq_natDegree hpne]
  exact_mod_cast hpNat

/-- Multiplication by X+s recovers the numerator exactly. -/
theorem nodalResolventQuotient_mul
    (m : ℕ) (s : ℝ) :
    (Polynomial.X - Polynomial.C (-s)) *
        nodalResolventQuotient m s =
      nodalResolventPolynomial m s := by
  have hrem :
      Polynomial.modByMonic (nodalResolventPolynomial m s)
        (Polynomial.X - Polynomial.C (-s)) = 0 := by
    rw [Polynomial.modByMonic_X_sub_C_eq_C_eval]
    simp [nodalResolventPolynomial]
  have hdiv := Polynomial.modByMonic_add_div
    (nodalResolventPolynomial m s)
    (Polynomial.X - Polynomial.C (-s))
  rw [hrem, zero_add] at hdiv
  simpa [nodalResolventQuotient] using hdiv

/-- The quotient polynomial has the degree required for Lagrange
interpolation at the m dilation nodes. -/
theorem nodalResolventQuotient_degree_lt
    (m : ℕ) (hm : 2 ≤ m) (s : ℝ) :
    (nodalResolventQuotient m s).degree < (m : WithBot ℕ) := by
  have hpNat :
      (nodalResolventPolynomial m s).natDegree = m := by
    have hNdeg :
        (gridNodalPolynomial m).degree = (m : WithBot ℕ) := by
      simp [gridNodalPolynomial, Lagrange.degree_nodal]
    have hNne : gridNodalPolynomial m ≠ 0 :=
      (Lagrange.nodal_monic (s := Finset.univ)
        (v := gridNodeX m)).ne_zero
    have hNnat : (gridNodalPolynomial m).natDegree = m := by
      have h := hNdeg
      rw [Polynomial.degree_eq_natDegree hNne] at h
      exact_mod_cast h
    simp [nodalResolventPolynomial, hNnat]
  have hpne : nodalResolventPolynomial m s ≠ 0 := by
    intro hp
    rw [hp, Polynomial.natDegree_zero] at hpNat
    omega
  have hdenpos :
      0 < (Polynomial.X - Polynomial.C (-s)).degree := by
    rw [Polynomial.degree_X_sub_C]
    norm_num
  have hdiv := Polynomial.degree_divByMonic_lt
    (nodalResolventPolynomial m s)
    (Polynomial.X - Polynomial.C (-s)) hpne hdenpos
  rw [nodalResolventPolynomial_degree m hm s] at hdiv
  exact hdiv

/-- The nodal polynomial evaluated at zero. -/
theorem gridNodalPolynomial_eval_zero
    (m : ℕ) :
    (gridNodalPolynomial m).eval 0 =
      (-1 : ℝ) ^ m * ∏ j : Fin m, gridNodeX m j := by
  calc
    (gridNodalPolynomial m).eval 0 =
        ∏ j : Fin m, (0 - gridNodeX m j) := by
          simp [gridNodalPolynomial, Lagrange.eval_nodal]
    _ = ∏ j : Fin m, ((-1 : ℝ) * gridNodeX m j) := by
          apply Finset.prod_congr rfl
          intro j hj
          ring
    _ = (∏ j : Fin m, (-1 : ℝ)) *
          ∏ j : Fin m, gridNodeX m j := by
          rw [Finset.prod_mul_distrib]
    _ = (-1 : ℝ) ^ m * ∏ j : Fin m, gridNodeX m j := by
          simp

/-- The nodal polynomial evaluated at -s. -/
theorem gridNodalPolynomial_eval_neg
    (m : ℕ) (s : ℝ) :
    (gridNodalPolynomial m).eval (-s) =
      (-1 : ℝ) ^ m *
        ∏ j : Fin m, (gridNodeX m j + s) := by
  calc
    (gridNodalPolynomial m).eval (-s) =
        ∏ j : Fin m, (-s - gridNodeX m j) := by
          simp [gridNodalPolynomial, Lagrange.eval_nodal]
    _ = ∏ j : Fin m, ((-1 : ℝ) * (gridNodeX m j + s)) := by
          apply Finset.prod_congr rfl
          intro j hj
          ring
    _ = (∏ j : Fin m, (-1 : ℝ)) *
          ∏ j : Fin m, (gridNodeX m j + s) := by
          rw [Finset.prod_mul_distrib]
    _ = (-1 : ℝ) ^ m *
          ∏ j : Fin m, (gridNodeX m j + s) := by
          simp

/-- The rational resolvent identity for the actual Lagrange weights. -/
theorem lagrangeWeight_resolvent_identity
    (m : ℕ) (hm : 2 ≤ m) (s : ℝ) (hs : 0 < s) :
    (∑ j : Fin m,
      lagrangeWeight m j / (gridNodeX m j + s)) =
      (1 / s) *
        (1 - ∏ j : Fin m,
          gridNodeX m j / (gridNodeX m j + s)) := by
  let N : Polynomial ℝ := gridNodalPolynomial m
  let Q : Polynomial ℝ := nodalResolventQuotient m s
  let S : ℝ := ∑ j : Fin m,
    lagrangeWeight m j / (gridNodeX m j + s)
  have hfactor :
      (Polynomial.X - Polynomial.C (-s)) * Q =
        nodalResolventPolynomial m s := by
    simpa [Q, N] using nodalResolventQuotient_mul m s
  have hfactor_eval (x : ℝ) :
      (x + s) * Q.eval x = N.eval x - N.eval (-s) := by
    have h := congrArg (fun P : Polynomial ℝ => P.eval x) hfactor
    simpa [N, Q, nodalResolventPolynomial,
      Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C,
      sub_eq_add_neg] using h
  have hNroot (j : Fin m) :
      N.eval (gridNodeX m j) = 0 := by
    simp [N, gridNodalPolynomial, Lagrange.eval_nodal_at_node]
  have hQnode (j : Fin m) :
      Q.eval (gridNodeX m j) =
        -N.eval (-s) / (gridNodeX m j + s) := by
    have hx := gridNodeX_bounds m hm j
    have hden : 0 < gridNodeX m j + s := by
      linarith [hx.1]
    have hmul :
        Q.eval (gridNodeX m j) * (gridNodeX m j + s) =
          -N.eval (-s) := by
      have h := hfactor_eval (gridNodeX m j)
      rw [hNroot j] at h
      simpa [mul_comm] using h
    exact (eq_div_iff (ne_of_gt hden)).2 hmul
  have hrep :
      Q.eval 0 =
        ∑ j : Fin m,
          lagrangeWeight m j * Q.eval (gridNodeX m j) :=
    lagrange_reproduces_polynomials m hm Q
      (nodalResolventQuotient_degree_lt m hm s)
  have hsum :
      (∑ j : Fin m,
        lagrangeWeight m j * Q.eval (gridNodeX m j)) =
        -N.eval (-s) * S := by
    calc
      (∑ j : Fin m,
          lagrangeWeight m j * Q.eval (gridNodeX m j)) =
        ∑ j : Fin m,
          lagrangeWeight m j *
            (-N.eval (-s) / (gridNodeX m j + s)) := by
              apply Finset.sum_congr rfl
              intro j hj
              rw [hQnode j]
      _ = -N.eval (-s) * S := by
            dsimp [S]
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j hj
            ring
  have hinterp : Q.eval 0 = -N.eval (-s) * S :=
    hrep.trans hsum
  have hzero :
      s * Q.eval 0 = N.eval 0 - N.eval (-s) := by
    simpa using hfactor_eval 0
  have hcross :
      s * N.eval (-s) * S = N.eval (-s) - N.eval 0 := by
    calc
      s * N.eval (-s) * S = -(s * Q.eval 0) := by
        rw [hinterp]
        ring
      _ = -(N.eval 0 - N.eval (-s)) := by
        rw [hzero]
      _ = N.eval (-s) - N.eval 0 := by
        ring
  have hprod_pos :
      0 < ∏ j : Fin m, (gridNodeX m j + s) := by
    apply Finset.prod_pos
    intro j hj
    have hx := gridNodeX_bounds m hm j
    linarith [hx.1]
  have hpow_ne : (-1 : ℝ) ^ m ≠ 0 :=
    pow_ne_zero m (by norm_num)
  have hNminus_ne : N.eval (-s) ≠ 0 := by
    rw [show N.eval (-s) =
      (-1 : ℝ) ^ m * ∏ j : Fin m, (gridNodeX m j + s) by
        simpa [N] using gridNodalPolynomial_eval_neg m s]
    exact mul_ne_zero hpow_ne (ne_of_gt hprod_pos)
  have hratio :
      N.eval 0 / N.eval (-s) =
        ∏ j : Fin m,
          gridNodeX m j / (gridNodeX m j + s) := by
    rw [show N.eval 0 =
      (-1 : ℝ) ^ m * ∏ j : Fin m, gridNodeX m j by
        simpa [N] using gridNodalPolynomial_eval_zero m]
    rw [show N.eval (-s) =
      (-1 : ℝ) ^ m * ∏ j : Fin m, (gridNodeX m j + s) by
        simpa [N] using gridNodalPolynomial_eval_neg m s]
    rw [Finset.prod_div_distrib]
    field_simp [hpow_ne, ne_of_gt hprod_pos]
  have hresolvent :
      S = (1 / s) * (1 - N.eval 0 / N.eval (-s)) := by
    field_simp [hs.ne', hNminus_ne]
    nlinarith [hcross]
  rw [hratio] at hresolvent
  simpa [S] using hresolvent


/-- A nonempty finite product of strictly positive factors below one
is itself strictly below one. -/
private theorem finset_prod_lt_one_of_pos_lt_one
    {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ)
    (hne : s.Nonempty)
    (hpos : ∀ i ∈ s, 0 < f i)
    (hlt : ∀ i ∈ s, f i < 1) :
    (∏ i ∈ s, f i) < 1 := by
  classical
  revert hne hpos hlt
  induction s using Finset.induction_on with
  | empty =>
      intro hne
      simp at hne
  | @insert a s ha ih =>
      intro hne hpos hlt
      have ha_mem : a ∈ insert a s := Finset.mem_insert_self a s
      have hfa_pos : 0 < f a := hpos a ha_mem
      have hfa_lt : f a < 1 := hlt a ha_mem
      by_cases hs : s.Nonempty
      · have hs_pos : ∀ i ∈ s, 0 < f i := by
          intro i hi
          exact hpos i (Finset.mem_insert_of_mem hi)
        have hs_lt : ∀ i ∈ s, f i < 1 := by
          intro i hi
          exact hlt i (Finset.mem_insert_of_mem hi)
        have hprod_lt : (∏ i ∈ s, f i) < 1 := ih hs hs_pos hs_lt
        rw [Finset.prod_insert ha]
        exact lt_trans
          (mul_lt_mul_of_pos_left hprod_lt hfa_pos) (by simpa using hfa_lt)
      · have hs_eq : s = ∅ :=
          Finset.not_nonempty_iff_eq_empty.mp hs
        subst s
        simpa using hfa_lt

/-- Every factor in the resolvent product lies strictly between
zero and one. -/
theorem gridNodeX_resolvent_factor_bounds
    (m : ℕ) (hm : 2 ≤ m) (s : ℝ) (hs : 0 < s) (j : Fin m) :
    0 < gridNodeX m j / (gridNodeX m j + s) ∧
      gridNodeX m j / (gridNodeX m j + s) < 1 := by
  have hx := gridNodeX_bounds m hm j
  have hnum : 0 < gridNodeX m j := by linarith [hx.1]
  have hden : 0 < gridNodeX m j + s := by linarith
  constructor
  · exact div_pos hnum hden
  · apply (div_lt_iff₀ hden).2
    linarith

/-- The resolvent product is strictly less than one for every
positive shift. -/
theorem gridNodeX_resolvent_product_lt_one
    (m : ℕ) (hm : 2 ≤ m) (s : ℝ) (hs : 0 < s) :
    (∏ j : Fin m,
      gridNodeX m j / (gridNodeX m j + s)) < 1 := by
  apply finset_prod_lt_one_of_pos_lt_one
  · exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  · intro j hj
    exact (gridNodeX_resolvent_factor_bounds m hm s hs j).1
  · intro j hj
    exact (gridNodeX_resolvent_factor_bounds m hm s hs j).2

/-- The rational Lagrange resolvent is strictly positive on the
positive real axis. -/
theorem lagrangeWeight_resolvent_positive
    (m : ℕ) (hm : 2 ≤ m) (s : ℝ) (hs : 0 < s) :
    0 < ∑ j : Fin m,
      lagrangeWeight m j / (gridNodeX m j + s) := by
  rw [lagrangeWeight_resolvent_identity m hm s hs]
  apply mul_pos (one_div_pos.mpr hs)
  exact sub_pos.mpr (gridNodeX_resolvent_product_lt_one m hm s hs)


/-! ### Reciprocal-square-root positivity from the resolvent integral -/

/-- The scaled Cauchy kernel associated with a positive real number. -/
theorem gridResolventTerm_eq_scaledCauchy
    (x : ℝ) (hx : 0 < x) :
    (fun t : ℝ => (x + t ^ 2)⁻¹) =
      fun t => x⁻¹ *
        (1 + ((Real.sqrt x)⁻¹ * t) ^ 2)⁻¹ := by
  funext t
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hsquare : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx.le
  field_simp [hx.ne', hsqrt_pos.ne']
  nlinarith [hsquare]

/-- Every Cauchy kernel (x+t^2)^-1 with x>0 is integrable on the
whole real line. -/
theorem gridResolventTerm_integrable
    (x : ℝ) (hx : 0 < x) :
    MeasureTheory.Integrable (fun t : ℝ => (x + t ^ 2)⁻¹) := by
  rw [gridResolventTerm_eq_scaledCauchy x hx]
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hb : (Real.sqrt x)⁻¹ ≠ 0 :=
    inv_ne_zero hsqrt_pos.ne'
  exact (integrable_inv_one_add_mul_sq hb).const_mul x⁻¹

/-- The whole-line Cauchy integral evaluates to pi divided by sqrt x. -/
theorem gridResolventTerm_integral
    (x : ℝ) (hx : 0 < x) :
    (∫ t : ℝ, (x + t ^ 2)⁻¹) = Real.pi / Real.sqrt x := by
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  calc
    (∫ t : ℝ, (x + t ^ 2)⁻¹) =
        x⁻¹ * ∫ t : ℝ,
          (1 + ((Real.sqrt x)⁻¹ * t) ^ 2)⁻¹ := by
            rw [gridResolventTerm_eq_scaledCauchy x hx,
              MeasureTheory.integral_const_mul]
    _ = x⁻¹ * (Real.pi / |(Real.sqrt x)⁻¹|) := by
          rw [integral_univ_inv_one_add_mul_sq]
    _ = Real.pi / Real.sqrt x := by
          rw [abs_of_pos (inv_pos.mpr hsqrt_pos)]
          field_simp [hx.ne', hsqrt_pos.ne']
          nlinarith [Real.sq_sqrt hx.le]

/-- The signed finite sum of Cauchy kernels. -/
noncomputable def lagrangeResolventRaw (m : ℕ) (t : ℝ) : ℝ :=
  ∑ j : Fin m,
    lagrangeWeight m j * (gridNodeX m j + t ^ 2)⁻¹

/-- Set the value at the single point zero to zero. This changes no
Lebesgue integral and makes pointwise nonnegativity immediate from
the positive-shift resolvent identity. -/
noncomputable def lagrangeResolventDensity (m : ℕ) (t : ℝ) : ℝ :=
  if t = 0 then 0 else lagrangeResolventRaw m t

/-- The raw finite Cauchy sum is integrable. -/
theorem lagrangeResolventRaw_integrable
    (m : ℕ) (hm : 2 ≤ m) :
    MeasureTheory.Integrable (lagrangeResolventRaw m) := by
  classical
  change MeasureTheory.Integrable
    (fun t : ℝ =>
      ∑ j ∈ (Finset.univ : Finset (Fin m)),
        lagrangeWeight m j * (gridNodeX m j + t ^ 2)⁻¹)
  apply MeasureTheory.integrable_finsetSum
  intro j hj
  have hx := gridNodeX_bounds m hm j
  have hx_pos : 0 < gridNodeX m j := by
    linarith [hx.1]
  exact (gridResolventTerm_integrable (gridNodeX m j) hx_pos).const_mul
    (lagrangeWeight m j)

/-- The modified density is integrable, since it agrees almost
everywhere with the raw Cauchy sum. -/
theorem lagrangeResolventDensity_integrable
    (m : ℕ) (hm : 2 ≤ m) :
    MeasureTheory.Integrable (lagrangeResolventDensity m) := by
  have hne0 : ∀ᵐ t : ℝ ∂MeasureTheory.volume, t ≠ 0 := by
    rw [MeasureTheory.ae_iff]
    simpa using (MeasureTheory.volume_singleton (a := (0 : ℝ)))
  have heq :
      lagrangeResolventRaw m =ᵐ[MeasureTheory.volume]
        lagrangeResolventDensity m := by
    filter_upwards [hne0] with t ht
    simp [lagrangeResolventDensity, ht]
  exact (lagrangeResolventRaw_integrable m hm).congr heq

/-- The modified density is pointwise nonnegative. -/
theorem lagrangeResolventDensity_nonneg
    (m : ℕ) (hm : 2 ≤ m) (t : ℝ) :
    0 ≤ lagrangeResolventDensity m t := by
  by_cases ht : t = 0
  · simp [lagrangeResolventDensity, ht]
  · have hs : 0 < t ^ 2 := sq_pos_of_ne_zero ht
    have hpos :=
      lagrangeWeight_resolvent_positive m hm (t ^ 2) hs
    simpa [lagrangeResolventDensity, ht, lagrangeResolventRaw,
      div_eq_mul_inv] using hpos.le

/-- The modified density is strictly positive away from zero. -/
theorem lagrangeResolventDensity_pos
    (m : ℕ) (hm : 2 ≤ m) {t : ℝ} (ht : t ≠ 0) :
    0 < lagrangeResolventDensity m t := by
  have hs : 0 < t ^ 2 := sq_pos_of_ne_zero ht
  have hpos := lagrangeWeight_resolvent_positive m hm (t ^ 2) hs
  simpa [lagrangeResolventDensity, ht, lagrangeResolventRaw,
    div_eq_mul_inv] using hpos

/-- The raw Cauchy sum integrates to pi times the Lagrange-weighted
reciprocal-square-root sum. -/
theorem lagrangeResolventRaw_integral
    (m : ℕ) (hm : 2 ≤ m) :
    (∫ t : ℝ, lagrangeResolventRaw m t) =
      Real.pi * ∑ j : Fin m,
        lagrangeWeight m j / Real.sqrt (gridNodeX m j) := by
  classical
  change
    (∫ t : ℝ,
      ∑ j ∈ (Finset.univ : Finset (Fin m)),
        lagrangeWeight m j * (gridNodeX m j + t ^ 2)⁻¹) =
      Real.pi * ∑ j : Fin m,
        lagrangeWeight m j / Real.sqrt (gridNodeX m j)
  rw [MeasureTheory.integral_finsetSum]
  · calc
      (∑ j ∈ (Finset.univ : Finset (Fin m)),
          ∫ t : ℝ,
            lagrangeWeight m j * (gridNodeX m j + t ^ 2)⁻¹) =
        ∑ j ∈ (Finset.univ : Finset (Fin m)),
          Real.pi *
            (lagrangeWeight m j / Real.sqrt (gridNodeX m j)) := by
              apply Finset.sum_congr rfl
              intro j hj
              have hx := gridNodeX_bounds m hm j
              have hx_pos : 0 < gridNodeX m j := by
                linarith [hx.1]
              rw [MeasureTheory.integral_const_mul,
                gridResolventTerm_integral (gridNodeX m j) hx_pos]
              ring
      _ = Real.pi * ∑ j : Fin m,
            lagrangeWeight m j / Real.sqrt (gridNodeX m j) := by
              rw [Finset.mul_sum]
  · intro j hj
    have hx := gridNodeX_bounds m hm j
    have hx_pos : 0 < gridNodeX m j := by
      linarith [hx.1]
    exact (gridResolventTerm_integrable (gridNodeX m j) hx_pos).const_mul
      (lagrangeWeight m j)

/-- Changing the value at zero does not change the full-line integral. -/
theorem lagrangeResolventDensity_integral
    (m : ℕ) (hm : 2 ≤ m) :
    (∫ t : ℝ, lagrangeResolventDensity m t) =
      Real.pi * ∑ j : Fin m,
        lagrangeWeight m j / Real.sqrt (gridNodeX m j) := by
  have hne0 : ∀ᵐ t : ℝ ∂MeasureTheory.volume, t ≠ 0 := by
    rw [MeasureTheory.ae_iff]
    simpa using (MeasureTheory.volume_singleton (a := (0 : ℝ)))
  have heq :
      lagrangeResolventDensity m =ᵐ[MeasureTheory.volume]
        lagrangeResolventRaw m := by
    filter_upwards [hne0] with t ht
    simp [lagrangeResolventDensity, ht]
  calc
    (∫ t : ℝ, lagrangeResolventDensity m t) =
        ∫ t : ℝ, lagrangeResolventRaw m t :=
      MeasureTheory.integral_congr_ae heq
    _ = Real.pi * ∑ j : Fin m,
        lagrangeWeight m j / Real.sqrt (gridNodeX m j) :=
      lagrangeResolventRaw_integral m hm

/-- The full-line Cauchy density has strictly positive integral. -/
theorem lagrangeResolventDensity_integral_pos
    (m : ℕ) (hm : 2 ≤ m) :
    0 < ∫ t : ℝ, lagrangeResolventDensity m t := by
  have hnonneg : ∀ t : ℝ, 0 ≤ lagrangeResolventDensity m t :=
    fun t => lagrangeResolventDensity_nonneg m hm t
  have hint : MeasureTheory.Integrable (lagrangeResolventDensity m) :=
    lagrangeResolventDensity_integrable m hm
  have hball :
      Metric.ball (1 : ℝ) (1 / 2 : ℝ) ⊆
        Function.support (lagrangeResolventDensity m) := by
    intro t ht
    have hdist : |t - (1 : ℝ)| < (1 / 2 : ℝ) := by
      simpa [Real.dist_eq] using ht
    have htne : t ≠ 0 := by
      intro hzero
      subst t
      norm_num at hdist
    exact (Function.mem_support).2
      (lagrangeResolventDensity_pos m hm htne).ne'
  have hmeasure :
      0 < MeasureTheory.volume (Metric.ball (1 : ℝ) (1 / 2 : ℝ)) :=
    Metric.measure_ball_pos MeasureTheory.volume (1 : ℝ) (by norm_num)
  have hsupport :
      0 < MeasureTheory.volume (Function.support (lagrangeResolventDensity m)) :=
    lt_of_lt_of_le hmeasure (MeasureTheory.measure_mono hball)
  exact
    (MeasureTheory.integral_pos_iff_support_of_nonneg hnonneg hint).2
      hsupport

/-- The Lagrange-weighted reciprocal-square-root sum is strictly
positive. This is the coefficient that makes the finite signed
kernel positive on its central plateau. -/
theorem lagrangeWeight_inverseSqrt_sum_positive
    (m : ℕ) (hm : 2 ≤ m) :
    0 < ∑ j : Fin m,
      lagrangeWeight m j / Real.sqrt (gridNodeX m j) := by
  have hpos := lagrangeResolventDensity_integral_pos m hm
  rw [lagrangeResolventDensity_integral m hm] at hpos
  by_contra hsum
  have hsum_nonpos :
      (∑ j : Fin m,
        lagrangeWeight m j / Real.sqrt (gridNodeX m j)) ≤ 0 :=
    le_of_not_gt hsum
  exact (not_lt_of_ge
    (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le hsum_nonpos)) hpos


/-! ### Strict positivity on the central plateau and sign change -/

/-- On the central interval every dilated bump is on its constant
plateau, so the finite kernel is the bump constant times the
Lagrange-weighted reciprocal-square-root sum. -/
theorem bumpFiniteKernel_eq_constant_on_core
    (m : ℕ) (hm : 2 ≤ m) {t : ℝ} (ht : |t| ≤ 1) :
    bumpFiniteKernel m t =
      bumpPhiIntegral⁻¹ *
        ∑ j : Fin m,
          lagrangeWeight m j / Real.sqrt (gridNodeX m j) := by
  calc
    bumpFiniteKernel m t =
        ∑ j : Fin m,
          lagrangeWeight m j * bumpPsiScale (gridNodeA m j) t := rfl
    _ = ∑ j : Fin m,
          bumpPhiIntegral⁻¹ *
            (lagrangeWeight m j / Real.sqrt (gridNodeX m j)) := by
          apply Finset.sum_congr rfl
          intro j hj
          have ha := gridNodeA_bounds m hm j
          have ha_pos : 0 < gridNodeA m j :=
            lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3 / 2) ha.1
          have hratio :
              |t / gridNodeA m j| ≤ (3 / 4 : ℝ) := by
            rw [abs_div, abs_of_pos ha_pos]
            apply (div_le_iff₀ ha_pos).2
            calc
              |t| ≤ 1 := ht
              _ ≤ (3 / 4 : ℝ) * gridNodeA m j := by
                nlinarith [ha.1]
          rw [bumpPsiScale, bumpPsi_eq_inv_integral_of_abs_le hratio]
          simp only [gridNodeA]
          ring
    _ = bumpPhiIntegral⁻¹ *
          ∑ j : Fin m,
            lagrangeWeight m j / Real.sqrt (gridNodeX m j) := by
          rw [Finset.mul_sum]

/-- The finite signed kernel is strictly positive throughout its
central interval [-1,1]. -/
theorem bumpFiniteKernel_pos_of_abs_le_one
    (m : ℕ) (hm : 2 ≤ m) {t : ℝ} (ht : |t| ≤ 1) :
    0 < bumpFiniteKernel m t := by
  rw [bumpFiniteKernel_eq_constant_on_core m hm ht]
  exact mul_pos (inv_pos.mpr bumpPhiIntegral_pos)
    (lagrangeWeight_inverseSqrt_sum_positive m hm)

/-- The finite signed kernel changes sign. Its positive value at
zero is explicit, while its vanishing second moment forces a
negative value somewhere. -/
theorem bumpFiniteKernel_changes_sign
    (m : ℕ) (hm : 2 ≤ m) :
    ∃ t₁ t₂ : ℝ,
      bumpFiniteKernel m t₁ < 0 ∧ 0 < bumpFiniteKernel m t₂ := by
  have hnot_nonneg :
      ¬ ∀ t : ℝ, 0 ≤ bumpFiniteKernel m t := by
    intro hnonneg
    have hmoment_nonneg :
        ∀ t : ℝ, 0 ≤ bumpKernelMomentIntegrand m 1 t := by
      intro t
      simpa [bumpKernelMomentIntegrand] using
        (mul_nonneg (sq_nonneg t) (hnonneg t))
    have hmoment_integrable :
        MeasureTheory.Integrable (bumpKernelMomentIntegrand m 1) :=
      bumpKernelMomentIntegrand_integrable m 1 hm
    have hball :
        Metric.ball (1 / 2 : ℝ) (1 / 8 : ℝ) ⊆
          Function.support (bumpKernelMomentIntegrand m 1) := by
      intro t ht
      have hdist : |t - (1 / 2 : ℝ)| < (1 / 8 : ℝ) := by
        simpa [Real.dist_eq] using ht
      rcases abs_lt.mp hdist with ⟨hlo, hhi⟩
      have ht_pos : 0 < t := by
        norm_num at hlo
        linarith
      have ht_le_one : |t| ≤ 1 := by
        rw [abs_of_pos ht_pos]
        linarith
      have hkernel_pos :=
        bumpFiniteKernel_pos_of_abs_le_one m hm ht_le_one
      have hmoment_pos :
          0 < bumpKernelMomentIntegrand m 1 t := by
        simpa [bumpKernelMomentIntegrand] using
          (mul_pos (pow_pos ht_pos 2) hkernel_pos)
      exact (Function.mem_support).2 hmoment_pos.ne'
    have hball_measure :
        0 < MeasureTheory.volume (Metric.ball (1 / 2 : ℝ) (1 / 8 : ℝ)) :=
      Metric.measure_ball_pos MeasureTheory.volume (1 / 2 : ℝ) (by norm_num)
    have hsupport_measure :
        0 < MeasureTheory.volume
          (Function.support (bumpKernelMomentIntegrand m 1)) :=
      lt_of_lt_of_le hball_measure (MeasureTheory.measure_mono hball)
    have hpositive_integral :
        0 < ∫ t : ℝ, bumpKernelMomentIntegrand m 1 t :=
      (MeasureTheory.integral_pos_iff_support_of_nonneg
        hmoment_nonneg hmoment_integrable).2 hsupport_measure
    have hzero :
        (∫ t : ℝ, bumpKernelMomentIntegrand m 1 t) = 0 :=
      bumpFiniteKernel_cancel_evenMoments m 1 hm (by norm_num) (by omega)
    exact (ne_of_gt hpositive_integral) hzero
  push_neg at hnot_nonneg
  rcases hnot_nonneg with ⟨t₁, ht₁⟩
  refine ⟨t₁, 0, ht₁, ?_⟩
  exact bumpFiniteKernel_pos_of_abs_le_one m hm (by simp)


/-! ### Schwartz preparation for Poisson summation -/

/-- The scaled finite kernel G_T(t) = T⁻¹ G(t/T). -/
noncomputable def bumpFiniteKernelScale (m : ℕ) (T t : ℝ) : ℝ :=
  T⁻¹ * bumpFiniteKernel m (t / T)

/-- Scaling preserves smoothness. -/
theorem bumpFiniteKernelScale_contDiff (m : ℕ) (hm : 2 ≤ m) (T : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (bumpFiniteKernelScale m T) := by
  have harg :
      ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t / T) :=
    (contDiff_id : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t)).div_const T
  have hcomp :
      ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => bumpFiniteKernel m (t / T)) :=
    (bumpFiniteKernel_contDiff m hm).comp harg
  have hconst : ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ => T⁻¹) :=
    contDiff_const
  change ContDiff ℝ (⊤ : ℕ∞)
    (fun t : ℝ => T⁻¹ * bumpFiniteKernel m (t / T))
  exact hconst.mul hcomp

/-- The scaled finite kernel vanishes beyond its scaled support. -/
theorem bumpFiniteKernelScale_zero_of_abs_ge
    (m : ℕ) (hm : 2 ≤ m) (T : ℝ) (hT : 0 < T)
    {t : ℝ} (ht : (7 / 4 : ℝ) * T ≤ |t|) :
    bumpFiniteKernelScale m T t = 0 := by
  have hscaled : (7 / 4 : ℝ) ≤ |t / T| := by
    rw [abs_div, abs_of_pos hT]
    apply (le_div_iff₀ hT).2
    exact ht
  simp [bumpFiniteKernelScale,
    bumpFiniteKernel_zero_of_abs_ge m hm hscaled]

/-- The support of the scaled finite kernel is contained in the
correspondingly scaled compact interval. -/
theorem bumpFiniteKernelScale_support_subset
    (m : ℕ) (hm : 2 ≤ m) (T : ℝ) (hT : 0 < T) :
    Function.support (bumpFiniteKernelScale m T) ⊆
      Set.Icc (-((7 / 4 : ℝ) * T)) ((7 / 4 : ℝ) * T) := by
  refine Function.support_subset_iff'.mpr ?_
  intro t htIcc
  have hnot :
      ¬ (-((7 / 4 : ℝ) * T) ≤ t ∧
        t ≤ (7 / 4 : ℝ) * T) := by
    simpa [Set.mem_Icc] using htIcc
  rcases not_and_or.mp hnot with hleft | hright
  · have hneg : t < -((7 / 4 : ℝ) * T) :=
      lt_of_not_ge hleft
    have hlarge : (7 / 4 : ℝ) * T ≤ |t| := by
      rw [abs_of_neg (by nlinarith [hneg, hT])]
      linarith
    exact bumpFiniteKernelScale_zero_of_abs_ge m hm T hT hlarge
  · have hpos : (7 / 4 : ℝ) * T < t :=
      lt_of_not_ge hright
    have hlarge : (7 / 4 : ℝ) * T ≤ |t| := by
      rw [abs_of_pos (by nlinarith [hpos, hT])]
      linarith
    exact bumpFiniteKernelScale_zero_of_abs_ge m hm T hT hlarge

/-- The scaled finite kernel has compact support. -/
theorem bumpFiniteKernelScale_hasCompactSupport
    (m : ℕ) (hm : 2 ≤ m) (T : ℝ) (hT : 0 < T) :
    HasCompactSupport (bumpFiniteKernelScale m T) :=
  HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc :
      IsCompact (Set.Icc (-((7 / 4 : ℝ) * T)) ((7 / 4 : ℝ) * T)))
    (bumpFiniteKernelScale_support_subset m hm T hT)

/-- The Fourier-transform-side Schwartz representative of the
unscaled real finite kernel. -/
noncomputable def bumpFiniteKernelSchwartz (m : ℕ) (hm : 2 ≤ m) :
    𝓢(ℝ, ℂ) :=
  ((bumpFiniteKernel_hasCompactSupport m hm).comp_left rfl).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (bumpFiniteKernel_contDiff m hm))

/-- The additive character used to modulate the scaled kernel. -/
noncomputable def bumpFiniteKernelCharacter (β t : ℝ) : ℂ :=
  Complex.exp (↑(2 * Real.pi * β * t) * Complex.I)

/-- The complex-valued modulated, scaled kernel appearing on the
left side of the Poisson formula. -/
noncomputable def bumpFiniteKernelPoissonInput
    (m : ℕ) (T β t : ℝ) : ℂ :=
  bumpFiniteKernelCharacter β t *
    Complex.ofReal (bumpFiniteKernelScale m T t)

/-- The Poisson input is smooth. -/
theorem bumpFiniteKernelPoissonInput_contDiff
    (m : ℕ) (hm : 2 ≤ m) (T β : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (bumpFiniteKernelPoissonInput m T β) := by
  have hreal :
      ContDiff ℝ (⊤ : ℕ∞)
        (fun t : ℝ => 2 * Real.pi * β * t) := by
    fun_prop
  have hcast :
      ContDiff ℝ (⊤ : ℕ∞)
        (fun t : ℝ => Complex.ofReal (2 * Real.pi * β * t)) :=
    Complex.ofRealCLM.contDiff.comp hreal
  have harg :
      ContDiff ℝ (⊤ : ℕ∞)
        (fun t : ℝ =>
          Complex.ofReal (2 * Real.pi * β * t) * Complex.I) :=
    hcast.mul contDiff_const
  have hchar :
      ContDiff ℝ (⊤ : ℕ∞)
        (fun t : ℝ =>
          Complex.exp (Complex.ofReal (2 * Real.pi * β * t) * Complex.I)) :=
    Complex.contDiff_exp.comp harg
  have hscale :
      ContDiff ℝ (⊤ : ℕ∞)
        (fun t : ℝ => Complex.ofReal (bumpFiniteKernelScale m T t)) :=
    Complex.ofRealCLM.contDiff.comp
      (bumpFiniteKernelScale_contDiff m hm T)
  change ContDiff ℝ (⊤ : ℕ∞)
    (fun t : ℝ =>
      bumpFiniteKernelCharacter β t *
        Complex.ofReal (bumpFiniteKernelScale m T t))
  exact hchar.mul hscale

/-- The modulated scaled kernel remains compactly supported. -/
theorem bumpFiniteKernelPoissonInput_hasCompactSupport
    (m : ℕ) (hm : 2 ≤ m) (T β : ℝ) (hT : 0 < T) :
    HasCompactSupport (bumpFiniteKernelPoissonInput m T β) := by
  have hscale :
      HasCompactSupport
        (fun t : ℝ => Complex.ofReal (bumpFiniteKernelScale m T t)) := by
    change HasCompactSupport (Complex.ofReal ∘ bumpFiniteKernelScale m T)
    exact (bumpFiniteKernelScale_hasCompactSupport m hm T hT).comp_left
      (g := Complex.ofReal) (by simp)
  change HasCompactSupport
    (fun t : ℝ =>
      bumpFiniteKernelCharacter β t *
        Complex.ofReal (bumpFiniteKernelScale m T t))
  exact hscale.mul_left

/-- The modulated scaled kernel as an actual Schwartz function. -/
noncomputable def bumpFiniteKernelPoissonSchwartz
    (m : ℕ) (hm : 2 ≤ m) (T β : ℝ) (hT : 0 < T) :
    𝓢(ℝ, ℂ) :=
  (bumpFiniteKernelPoissonInput_hasCompactSupport m hm T β hT).toSchwartzMap
    (bumpFiniteKernelPoissonInput_contDiff m hm T β)


/-! ### Fourier scaling and modulation identities -/

/-- The Fourier transform of the scaled kernel is the unscaled
Fourier transform evaluated at the dilated frequency. -/
set_option maxHeartbeats 1000000 in
theorem bumpFiniteKernelScale_fourier
    (m : ℕ) (hm : 2 ≤ m) (T : ℝ) (hT : 0 < T) (ξ : ℝ) :
    𝓕 (fun t : ℝ =>
      Complex.ofReal (bumpFiniteKernelScale m T t)) ξ =
      𝓕 (fun t : ℝ =>
        Complex.ofReal (bumpFiniteKernel m t)) (T * ξ) := by
  rw [Real.fourier_real_eq_integral_exp_smul,
    Real.fourier_real_eq_integral_exp_smul]
  let g : ℝ → ℂ := fun u =>
    Complex.exp (↑(-2 * Real.pi * (T * u) * ξ) * Complex.I) *
      Complex.ofReal (bumpFiniteKernel m u)
  have hchange :
      (∫ t : ℝ, g (T⁻¹ * t)) =
        |T| • ∫ u : ℝ, g u :=
    MeasureTheory.Measure.integral_comp_inv_mul_left g T
  have hleft :
      (∫ t : ℝ,
        Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) •
          Complex.ofReal (bumpFiniteKernelScale m T t)) =
        Complex.ofReal T⁻¹ * ∫ t : ℝ, g (T⁻¹ * t) := by
    rw [← MeasureTheory.integral_const_mul]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with t
    simp only [smul_eq_mul, bumpFiniteKernelScale, Complex.ofReal_mul,
      div_eq_mul_inv, g]
    have harg : T * (T⁻¹ * t) = t := by
      calc
        T * (T⁻¹ * t) = (T * T⁻¹) * t := by ring
        _ = 1 * t := by rw [mul_inv_cancel₀ hT.ne']
        _ = t := one_mul t
    have harg_comm : t * T⁻¹ = T⁻¹ * t := by ring
    have hphase :
        Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) =
          Complex.exp (↑(-2 * Real.pi * (T * (T⁻¹ * t)) * ξ) *
            Complex.I) := by
      rw [harg]
    calc
      Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) *
          (Complex.ofReal T⁻¹ *
            Complex.ofReal (bumpFiniteKernel m (t * T⁻¹))) =
        Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) *
          (Complex.ofReal T⁻¹ *
            Complex.ofReal (bumpFiniteKernel m (T⁻¹ * t))) := by
              rw [harg_comm]
      _ = Complex.ofReal T⁻¹ *
          (Complex.exp (↑(-2 * Real.pi * (T * (T⁻¹ * t)) * ξ) *
            Complex.I) *
            Complex.ofReal (bumpFiniteKernel m (T⁻¹ * t))) := by
              rw [hphase]
              calc
                _ = (Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) *
                    Complex.ofReal T⁻¹) *
                    Complex.ofReal (bumpFiniteKernel m (T⁻¹ * t)) := by
                      rw [← mul_assoc]
                _ = (Complex.ofReal T⁻¹ *
                    Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I)) *
                    Complex.ofReal (bumpFiniteKernel m (T⁻¹ * t)) := by
                      rw [mul_comm (Complex.exp (↑(-2 * Real.pi * t * ξ) *
                        Complex.I)) (Complex.ofReal T⁻¹)]
                _ = Complex.ofReal T⁻¹ *
                    (Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) *
                      Complex.ofReal (bumpFiniteKernel m (T⁻¹ * t))) := by
                      rw [mul_assoc]
  have hright :
      (∫ u : ℝ, g u) =
        ∫ u : ℝ,
          Complex.exp (↑(-2 * Real.pi * u * (T * ξ)) * Complex.I) •
            Complex.ofReal (bumpFiniteKernel m u) := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards with u
    simp only [smul_eq_mul, g]
    have hphaseReal :
        -2 * Real.pi * (T * u) * ξ =
          -2 * Real.pi * u * (T * ξ) := by ring
    have hphase := congrArg
      (fun x : ℝ => Complex.exp (Complex.ofReal x * Complex.I))
      hphaseReal
    rw [hphase]
  calc
    (∫ t : ℝ,
      Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) •
        Complex.ofReal (bumpFiniteKernelScale m T t)) =
        Complex.ofReal T⁻¹ * ∫ t : ℝ, g (T⁻¹ * t) := hleft
    _ = Complex.ofReal T⁻¹ * (|T| • ∫ u : ℝ, g u) := by rw [hchange]
    _ = ∫ u : ℝ, g u := by
      rw [abs_of_pos hT, Complex.real_smul]
      change Complex.ofReal T⁻¹ *
        (Complex.ofReal T * (∫ u : ℝ, g u)) = _
      rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hT.ne']
      simp
    _ = ∫ u : ℝ,
        Complex.exp (↑(-2 * Real.pi * u * (T * ξ)) * Complex.I) •
          Complex.ofReal (bumpFiniteKernel m u) := hright

/-- Modulating a function by the additive character shifts its
Fourier transform by the modulation frequency. -/
set_option maxHeartbeats 1000000 in
theorem bumpFiniteKernelPoissonInput_fourier
    (m : ℕ) (T β ξ : ℝ) :
    𝓕 (bumpFiniteKernelPoissonInput m T β) ξ =
      𝓕 (fun t : ℝ =>
        Complex.ofReal (bumpFiniteKernelScale m T t)) (ξ - β) := by
  rw [Real.fourier_real_eq_integral_exp_smul,
    Real.fourier_real_eq_integral_exp_smul]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with t
  simp only [smul_eq_mul, bumpFiniteKernelPoissonInput,
    bumpFiniteKernelCharacter]
  have hphaseReal :
      (-2 * Real.pi * t * ξ) + (2 * Real.pi * β * t) =
        -2 * Real.pi * t * (ξ - β) := by ring
  have hphase :
      Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) *
          Complex.exp (↑(2 * Real.pi * β * t) * Complex.I) =
        Complex.exp (↑(-2 * Real.pi * t * (ξ - β)) * Complex.I) := by
    calc
      _ = Complex.exp
          (↑(-2 * Real.pi * t * ξ) * Complex.I +
            ↑(2 * Real.pi * β * t) * Complex.I) := by
              rw [← Complex.exp_add]
      _ = Complex.exp
          (↑((-2 * Real.pi * t * ξ) + (2 * Real.pi * β * t)) *
            Complex.I) := by
              congr 1
              rw [← add_mul, ← Complex.ofReal_add]
      _ = Complex.exp
          (↑(-2 * Real.pi * t * (ξ - β)) * Complex.I) := by
              rw [hphaseReal]
  calc
    Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) *
        (Complex.exp (↑(2 * Real.pi * β * t) * Complex.I) *
          Complex.ofReal (bumpFiniteKernelScale m T t)) =
        (Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) *
          Complex.exp (↑(2 * Real.pi * β * t) * Complex.I)) *
          Complex.ofReal (bumpFiniteKernelScale m T t) := by
            exact (mul_assoc _ _ _).symm
    _ = Complex.exp (↑(-2 * Real.pi * t * (ξ - β)) * Complex.I) *
          Complex.ofReal (bumpFiniteKernelScale m T t) := by
            rw [hphase]

/-- The Fourier transform of the Schwartz Poisson input is the
unscaled kernel transform at T(k-β). -/
theorem bumpFiniteKernelPoissonSchwartz_fourier
    (m : ℕ) (hm : 2 ≤ m) (T β : ℝ) (hT : 0 < T) (ξ : ℝ) :
    𝓕 (bumpFiniteKernelPoissonSchwartz m hm T β hT) ξ =
      𝓕 (fun t : ℝ =>
        Complex.ofReal (bumpFiniteKernel m t)) (T * (ξ - β)) := by
  rw [SchwartzMap.fourier_coe]
  change 𝓕 (bumpFiniteKernelPoissonInput m T β) ξ =
    𝓕 (fun t : ℝ =>
      Complex.ofReal (bumpFiniteKernel m t)) (T * (ξ - β))
  rw [bumpFiniteKernelPoissonInput_fourier]
  exact bumpFiniteKernelScale_fourier m hm T hT (ξ - β)


end Goldbach.Notes.Note0002
