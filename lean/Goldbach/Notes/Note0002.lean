import Mathlib
import Goldbach.Notes.Note0001

/-!
# Research Note 0002: higher-order moment-cancelling kernels

The module formalizes the higher-order Lagrange interpolation spine,
the signed compactly supported kernel and its cancelled moments,
the positive central plateau and sign change, the Schwartz Fourier
transform, and exact shifted Poisson summation. It also proves the
order-2m small-frequency Taylor bound, arbitrary-order Fourier decay,
the finite Farey--Poisson expansion, the major-arc approximation,
a uniform minor-arc bound, and the general-m parameter regime.

Every claim presented as established in the matching TeX note is
formalized here, together with the verified bump and real-lift arc
foundations imported from Note 0001. This includes the general-m
parameter threshold and its limiting exponent. This research note
does not prove Goldbach's conjecture.
-/

open Polynomial
open Filter
open scoped FourierTransform SchwartzMap Topology
open Goldbach.Notes.Note0001

namespace Goldbach.Notes.Note0002

/-- The squared dilation nodes in Note 0002, indexed by Fin m. -/
noncomputable def nodeSq (m : ℕ) (i : Fin m) : ℝ :=
  (9 / 4 : ℝ) + 7 * (i.val : ℝ) / (4 * ((m - 1 : ℕ) : ℝ))

/-- The nodes are pairwise distinct as soon as there are at least two. -/
theorem nodeSq_injective (m : ℕ) (hm : 2 ≤ m) :
    Function.Injective (nodeSq m) := by
  intro i j hij
  apply Fin.ext
  have hmpos : 0 < m - 1 := by omega
  have hden : (4 : ℝ) * ((m - 1 : ℕ) : ℝ) ≠ 0 := by
    positivity
  have hval : (i.val : ℝ) = (j.val : ℝ) := by
    dsimp [nodeSq] at hij
    field_simp [hden] at hij
    nlinarith [hij]
  exact_mod_cast hval

/-- Every squared dilation node is positive. -/
theorem nodeSq_pos (m : ℕ) (hm : 2 ≤ m) (i : Fin m) :
    0 < nodeSq m i := by
  have hmpos : 0 < m - 1 := by omega
  have hden : 0 < (4 : ℝ) * ((m - 1 : ℕ) : ℝ) := by positivity
  unfold nodeSq
  positivity

/-- The Lagrange weight is the value at zero of the corresponding
Lagrange basis polynomial. -/
noncomputable def lagrangeWeight (m : ℕ) (i : Fin m) : ℝ :=
  (Lagrange.basis (Finset.univ : Finset (Fin m)) (nodeSq m) i).eval 0

/-- The Lagrange weight has the explicit product formula displayed in
Research Note 0002. -/
theorem lagrangeWeight_eq_product
    (m : ℕ) (hm : 2 ≤ m) (i : Fin m) :
    lagrangeWeight m i =
      ∏ j ∈ (Finset.univ : Finset (Fin m)).erase i,
        (-(nodeSq m j)) / (nodeSq m i - nodeSq m j) := by
  classical
  change
    (Lagrange.basis (Finset.univ : Finset (Fin m)) (nodeSq m) i).eval 0 = _
  rw [Lagrange.basis, eval_prod]
  apply Finset.prod_congr rfl
  intro j hj
  simp [Lagrange.basisDivisor, div_eq_mul_inv]
  ring

/-- The Lagrange basis polynomial is the explicit product
L_j(X) = ∏_{ℓ ≠ j} (X - x_ℓ)/(x_j - x_ℓ) from the note. -/
theorem lagrangeBasis_eq_product
    (m : ℕ) (i : Fin m) :
    Lagrange.basis
        (Finset.univ : Finset (Fin m)) (nodeSq m) i =
      ∏ j ∈ (Finset.univ : Finset (Fin m)).erase i,
        Polynomial.C ((nodeSq m i - nodeSq m j)⁻¹) *
          (Polynomial.X - Polynomial.C (nodeSq m j)) := by
  rfl


/-- The Lagrange interpolant reproduces the polynomial itself whenever
its degree is smaller than the number of distinct squared nodes. -/
theorem lagrange_interpolation_identity
    (m : ℕ) (hm : 2 ≤ m) (P : ℝ[X])
    (hP : P.degree < m) :
    P =
      Lagrange.interpolate
        (Finset.univ : Finset (Fin m)) (nodeSq m)
        (fun i => P.eval (nodeSq m i)) := by
  have hinj :
      Set.InjOn (nodeSq m) (Finset.univ : Finset (Fin m)) := by
    intro i hi j hj hij
    exact nodeSq_injective m hm hij
  have hdeg :
      P.degree < (Finset.univ : Finset (Fin m)).card := by
    simpa using hP
  exact Lagrange.eq_interpolate hinj hdeg


/-- Lagrange weights reproduce evaluation at zero for every polynomial
of degree strictly less than the number of nodes. -/
theorem weighted_eval_eq_eval_zero
    (m : ℕ) (hm : 2 ≤ m) (P : ℝ[X])
    (hP : P.degree < m) :
    (∑ i : Fin m, lagrangeWeight m i * P.eval (nodeSq m i)) =
      P.eval 0 := by
  classical
  have hinj :
      Set.InjOn (nodeSq m) (Finset.univ : Finset (Fin m)) := by
    intro i hi j hj hij
    exact nodeSq_injective m hm hij
  have hdeg :
      P.degree < (Finset.univ : Finset (Fin m)).card := by
    simpa using hP
  have hinterp :=
    Lagrange.eq_interpolate (s := (Finset.univ : Finset (Fin m)))
      (v := nodeSq m) hinj hdeg
  let I : ℝ[X] :=
    Lagrange.interpolate (Finset.univ : Finset (Fin m)) (nodeSq m)
      (fun i => P.eval (nodeSq m i))
  have hsum :
      I.eval 0 =
        ∑ i : Fin m, lagrangeWeight m i * P.eval (nodeSq m i) := by
    simp [I, lagrangeWeight, Lagrange.interpolate_apply,
      eval_finsetSum, eval_mul, eval_C, mul_comm]
  calc
    (∑ i : Fin m, lagrangeWeight m i * P.eval (nodeSq m i)) =
        I.eval 0 := hsum.symm
    _ = P.eval 0 := by
      dsimp [I]
      exact (congrArg (fun Q : ℝ[X] => Q.eval 0) hinterp).symm

/-- The weights have total mass one. -/
theorem lagrangeWeight_mass (m : ℕ) (hm : 2 ≤ m) :
    (∑ i : Fin m, lagrangeWeight m i) = 1 := by
  have hmpos : 0 < m := lt_of_lt_of_le (by decide : 0 < 2) hm
  have hdeg : (1 : ℝ[X]).degree < m := by
    simpa using (WithBot.coe_lt_coe.mpr hmpos)
  have h := weighted_eval_eq_eval_zero m hm (1 : ℝ[X]) hdeg
  simpa using h

/-- All positive even moments below order 2m are cancelled by the
Lagrange weights. -/
theorem lagrangeWeight_moment_cancel
    (m r : ℕ) (hm : 2 ≤ m) (hr₀ : 0 < r) (hr : r < m) :
    (∑ i : Fin m,
      lagrangeWeight m i * (nodeSq m i) ^ r) = 0 := by
  have hdeg : (X ^ r : ℝ[X]).degree < m := by
    rw [degree_X_pow]
    exact WithBot.coe_lt_coe.mpr hr
  have h := weighted_eval_eq_eval_zero m hm (X ^ r) hdeg
  have hzero : (X ^ r : ℝ[X]).eval 0 = 0 := by
    simp [Nat.ne_of_gt hr₀]
  simpa [Nat.ne_of_gt hr₀, hzero] using h


/-- The monic polynomial vanishing at every squared dilation node. -/
noncomputable def nodePolynomial (m : ℕ) : ℝ[X] :=
  ∏ i : Fin m, (X - C (nodeSq m i))

/-- The node polynomial is monic. -/
theorem nodePolynomial_monic (m : ℕ) : (nodePolynomial m).Monic := by
  simpa [nodePolynomial] using
    (Polynomial.monic_prod_X_sub_C (nodeSq m) (Finset.univ : Finset (Fin m)))

/-- The node polynomial has degree exactly the number of nodes. -/
theorem nodePolynomial_natDegree (m : ℕ) :
    (nodePolynomial m).natDegree = m := by
  simpa [nodePolynomial] using
    (Polynomial.natDegree_finsetProd_X_sub_C_eq_card
      (s := Finset.univ) (f := nodeSq m))

/-- The node polynomial vanishes at each of its defining nodes. -/
theorem nodePolynomial_eval_node (m : ℕ) (i : Fin m) :
    (nodePolynomial m).eval (nodeSq m i) = 0 := by
  classical
  simp only [nodePolynomial, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- Evaluation of the node polynomial at zero is the signed product of its nodes. -/
theorem nodePolynomial_eval_zero (m : ℕ) :
    (nodePolynomial m).eval 0 =
      (-1 : ℝ) ^ m * (∏ i : Fin m, nodeSq m i) := by
  classical
  calc
    (nodePolynomial m).eval 0 =
        ∏ i : Fin m, (-(nodeSq m i)) := by
      rw [nodePolynomial, eval_prod]
      apply Finset.prod_congr rfl
      intro i hi
      simp
    _ = ∏ i : Fin m, ((-1 : ℝ) * nodeSq m i) := by
      apply Finset.prod_congr rfl
      intro i hi
      ring
    _ = (∏ i : Fin m, (-1 : ℝ)) * (∏ i : Fin m, nodeSq m i) := by
      rw [Finset.prod_mul_distrib]
    _ = (-1 : ℝ) ^ m * (∏ i : Fin m, nodeSq m i) := by
      simp

/-- The first non-cancelled weighted node moment is the signed product
of the squared dilation nodes. -/
theorem lagrangeWeight_top_moment (m : ℕ) (hm : 2 ≤ m) :
    (∑ i : Fin m, lagrangeWeight m i * (nodeSq m i) ^ m) =
      (-1 : ℝ) ^ (m + 1) * (∏ i : Fin m, nodeSq m i) := by
  classical
  have hmpos : 0 < m := lt_of_lt_of_le (by decide : 0 < 2) hm
  have hnodeMonic : (nodePolynomial m).Monic := nodePolynomial_monic m
  have hnodeNe : nodePolynomial m ≠ 0 := hnodeMonic.ne_zero
  have hnodeDegree : (nodePolynomial m).degree = m := by
    rw [Polynomial.degree_eq_natDegree hnodeNe, nodePolynomial_natDegree]
  have hpowNe : (X ^ m : ℝ[X]) ≠ 0 := pow_ne_zero m (by simp)
  have hpowDegree : (X ^ m : ℝ[X]).degree = m := by simp
  have hdegreeEq :
      (X ^ m : ℝ[X]).degree = (nodePolynomial m).degree :=
    hpowDegree.trans hnodeDegree.symm
  have hnodeLeading : (nodePolynomial m).leadingCoeff = 1 := hnodeMonic
  have hleading :
      (X ^ m : ℝ[X]).leadingCoeff = (nodePolynomial m).leadingCoeff := by
    calc
      (X ^ m : ℝ[X]).leadingCoeff = 1 := by simp
      _ = (nodePolynomial m).leadingCoeff := hnodeLeading.symm
  have hdegree :
      (X ^ m - nodePolynomial m).degree < (m : WithBot ℕ) := by
    exact (Polynomial.degree_sub_lt_left hdegreeEq hpowNe hleading).trans_eq
      hpowDegree
  have hinterp :=
    weighted_eval_eq_eval_zero m hm (X ^ m - nodePolynomial m) hdegree
  calc
    (∑ i : Fin m, lagrangeWeight m i * (nodeSq m i) ^ m) =
        ∑ i : Fin m,
          lagrangeWeight m i * (X ^ m - nodePolynomial m).eval (nodeSq m i) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [eval_sub, eval_pow, nodePolynomial_eval_node]
    _ = (X ^ m - nodePolynomial m).eval 0 := hinterp
    _ = (-1 : ℝ) ^ (m + 1) * (∏ i : Fin m, nodeSq m i) := by
      rw [eval_sub]
      have hzero : (X ^ m : ℝ[X]).eval 0 = 0 := by
        simp [Nat.ne_of_gt hmpos]
      rw [hzero, nodePolynomial_eval_zero]
      rw [pow_succ]
      ring


/-! ### The actual higher-order signed kernel -/

/-- The squared nodes lie in the interval prescribed by Research Note 0002. -/
theorem nodeSq_ge_nine_fourths (m : ℕ) (hm : 2 ≤ m) (i : Fin m) :
    (9 / 4 : ℝ) ≤ nodeSq m i := by
  have hmpos : 0 < m - 1 := by omega
  have hden : 0 < (4 : ℝ) * ((m - 1 : ℕ) : ℝ) := by positivity
  unfold nodeSq
  apply le_add_of_nonneg_right
  exact div_nonneg (by positivity) (le_of_lt hden)

/-- No squared node exceeds the upper endpoint four. -/
theorem nodeSq_le_four (m : ℕ) (hm : 2 ≤ m) (i : Fin m) :
    nodeSq m i ≤ 4 := by
  have hmpos : 0 < m - 1 := by omega
  have hiNat : i.val ≤ m - 1 := by omega
  have hiReal : (i.val : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
    exact_mod_cast hiNat
  have hden : 0 < (4 : ℝ) * ((m - 1 : ℕ) : ℝ) := by positivity
  have hfrac :
      7 * (i.val : ℝ) / (4 * ((m - 1 : ℕ) : ℝ)) ≤ 7 / 4 := by
    apply (div_le_iff₀ hden).2
    nlinarith
  unfold nodeSq
  linarith

/-- The first squared node is exactly 9/4. -/
theorem nodeSq_first (m : ℕ) (hm : 2 ≤ m) :
    nodeSq m ⟨0, by omega⟩ = (9 / 4 : ℝ) := by
  simp [nodeSq]

/-- The last squared node is exactly 4. -/
theorem nodeSq_last (m : ℕ) (hm : 2 ≤ m) :
    nodeSq m ⟨m - 1, by omega⟩ = 4 := by
  have hmpos : 0 < m - 1 := by omega
  have hden : (4 : ℝ) * ((m - 1 : ℕ) : ℝ) ≠ 0 := by positivity
  change (9 / 4 : ℝ) +
      7 * ((m - 1 : ℕ) : ℝ) /
        (4 * ((m - 1 : ℕ) : ℝ)) = 4
  field_simp [hden]
  <;> ring

/-- The squared dilation nodes are strictly increasing in their Fin index. -/
theorem nodeSq_strictMono (m : ℕ) (hm : 2 ≤ m) :
    StrictMono (nodeSq m) := by
  intro i j hij
  have hijval : i.val < j.val := by
    change i.val < j.val at hij
    exact hij
  have hnum :
      7 * (i.val : ℝ) < 7 * (j.val : ℝ) :=
    mul_lt_mul_of_pos_left (by exact_mod_cast hijval) (by norm_num)
  have hmpos : 0 < m - 1 := by omega
  have hden : 0 < (4 : ℝ) * ((m - 1 : ℕ) : ℝ) := by
    exact mul_pos (by norm_num) (by exact_mod_cast hmpos)
  have hdiv :
      7 * (i.val : ℝ) / (4 * ((m - 1 : ℕ) : ℝ)) <
        7 * (j.val : ℝ) / (4 * ((m - 1 : ℕ) : ℝ)) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_lt_mul_of_pos_right hnum (inv_pos.mpr hden)
  unfold nodeSq
  nlinarith [hdiv]


/-- The positive dilation scale attached to each squared node. -/
noncomputable def nodeScale (m : ℕ) (i : Fin m) : ℝ :=
  Real.sqrt (nodeSq m i)

/-- Every dilation scale is positive. -/
theorem nodeScale_pos (m : ℕ) (hm : 2 ≤ m) (i : Fin m) :
    0 < nodeScale m i := by
  unfold nodeScale
  exact Real.sqrt_pos.2 (nodeSq_pos m hm i)

/-- The positive dilation scales are also strictly increasing. -/
theorem nodeScale_strictMono (m : ℕ) (hm : 2 ≤ m) :
    StrictMono (nodeScale m) := by
  intro i j hij
  unfold nodeScale
  exact Real.sqrt_lt_sqrt
    (le_of_lt (nodeSq_pos m hm i))
    (nodeSq_strictMono m hm hij)

/-- Every dilation scale is at least three halves. -/
theorem nodeScale_ge_three_halves (m : ℕ) (hm : 2 ≤ m) (i : Fin m) :
    (3 / 2 : ℝ) ≤ nodeScale m i := by
  unfold nodeScale
  apply
    (Real.le_sqrt (by norm_num : 0 ≤ (3 / 2 : ℝ))
      (le_of_lt (nodeSq_pos m hm i))).2
  nlinarith [nodeSq_ge_nine_fourths m hm i]

/-- Every dilation scale is at most two. -/
theorem nodeScale_le_two (m : ℕ) (hm : 2 ≤ m) (i : Fin m) :
    nodeScale m i ≤ 2 := by
  unfold nodeScale
  apply (Real.sqrt_le_iff).2
  constructor
  · norm_num
  · nlinarith [nodeSq_le_four m hm i]

/-- The first dilation scale is exactly three halves. -/
theorem nodeScale_first (m : ℕ) (hm : 2 ≤ m) :
    nodeScale m ⟨0, by omega⟩ = (3 / 2 : ℝ) := by
  unfold nodeScale
  rw [nodeSq_first m hm]
  have hsq : (9 / 4 : ℝ) = (3 / 2) ^ 2 := by norm_num
  rw [hsq, Real.sqrt_sq_eq_abs]
  norm_num

/-- The last dilation scale is exactly two. -/
theorem nodeScale_last (m : ℕ) (hm : 2 ≤ m) :
    nodeScale m ⟨m - 1, by omega⟩ = 2 := by
  unfold nodeScale
  rw [nodeSq_last m hm]
  have hsq : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
  rw [hsq, Real.sqrt_sq_eq_abs]
  norm_num

/-- The interpolation theorem in its explicit finite-sum form:
P is the sum of its nodal values times the Lagrange basis polynomials. -/
theorem lagrange_interpolation_sum
    (m : ℕ) (hm : 2 ≤ m) (P : ℝ[X])
    (hP : P.degree < m) :
    P =
      ∑ i : Fin m,
        Polynomial.C (P.eval (nodeSq m i)) *
          Lagrange.basis
            (Finset.univ : Finset (Fin m)) (nodeSq m) i := by
  classical
  calc
    P =
        Lagrange.interpolate
          (Finset.univ : Finset (Fin m)) (nodeSq m)
          (fun i => P.eval (nodeSq m i)) :=
      lagrange_interpolation_identity m hm P hP
    _ = _ := by simp [Lagrange.interpolate]


/-- The higher-order signed kernel is the Lagrange-weighted sum of
the normalized bump at the squared-node dilation scales. -/
noncomputable def higherOrderKernel (m : ℕ) (t : ℝ) : ℝ :=
  ∑ i : Fin m,
    lagrangeWeight m i * bumpPsiScale (nodeScale m i) t

/-- The higher-order signed kernel is infinitely differentiable. -/
theorem higherOrderKernel_contDiff (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (higherOrderKernel m) := by
  classical
  unfold higherOrderKernel
  apply ContDiff.sum
  intro i hi
  exact
    (contDiff_const :
      ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ => lagrangeWeight m i)).mul
      (bumpPsiScale_contDiff (nodeScale m i))

/-- The higher-order signed kernel is even. -/
theorem higherOrderKernel_even (m : ℕ) (t : ℝ) :
    higherOrderKernel m (-t) = higherOrderKernel m t := by
  simp [higherOrderKernel, bumpPsiScale_even]

/-- Every scaled bump in the higher-order combination vanishes outside
the common support interval, so the complete signed sum vanishes there. -/
theorem higherOrderKernel_zero_of_abs_ge
    (m : ℕ) (hm : 2 ≤ m) {t : ℝ}
    (ht : (7 / 4 : ℝ) ≤ |t|) :
    higherOrderKernel m t = 0 := by
  classical
  unfold higherOrderKernel
  apply Finset.sum_eq_zero
  intro i hi
  have hzero :=
    bumpPsiScale_zero_of_abs_ge (nodeScale m i)
      (nodeScale_pos m hm i) (nodeScale_le_two m hm i) ht
  simp [hzero]

/-- The support of the higher-order signed kernel is contained in
the interval [-7/4, 7/4]. -/
theorem higherOrderKernel_support_subset (m : ℕ) (hm : 2 ≤ m) :
    Function.support (higherOrderKernel m) ⊆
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
    exact higherOrderKernel_zero_of_abs_ge m hm hlarge
  · have hgt : (7 / 4 : ℝ) < t := lt_of_not_ge hright
    have hlarge : (7 / 4 : ℝ) ≤ |t| := by
      rw [abs_of_pos (by linarith : 0 < t)]
      linarith
    exact higherOrderKernel_zero_of_abs_ge m hm hlarge

/-- The higher-order signed kernel has compact support. -/
theorem higherOrderKernel_hasCompactSupport (m : ℕ) (hm : 2 ≤ m) :
    HasCompactSupport (higherOrderKernel m) :=
  HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc : IsCompact (Set.Icc (-(7 / 4 : ℝ)) (7 / 4)))
    (higherOrderKernel_support_subset m hm)

/-- The even-moment integrand of the higher-order signed kernel. -/
noncomputable def higherOrderKernelMomentIntegrand
    (m r : ℕ) (t : ℝ) : ℝ :=
  t ^ (2 * r) * higherOrderKernel m t

/-- Every even-moment integrand of the higher-order kernel is smooth. -/
theorem higherOrderKernelMomentIntegrand_contDiff (m r : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (higherOrderKernelMomentIntegrand m r) := by
  have hpow :
      ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t ^ (2 * r)) :=
    (contDiff_id : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t)).pow (2 * r)
  change ContDiff ℝ (⊤ : ℕ∞)
    (fun t : ℝ => t ^ (2 * r) * higherOrderKernel m t)
  exact hpow.mul (higherOrderKernel_contDiff m)

/-- Every even-moment integrand is integrable by compact support. -/
theorem higherOrderKernelMomentIntegrand_integrable
    (m r : ℕ) (hm : 2 ≤ m) :
    MeasureTheory.Integrable (higherOrderKernelMomentIntegrand m r) :=
  (higherOrderKernelMomentIntegrand_contDiff m r).continuous.integrable_of_hasCompactSupport
    (higherOrderKernel_hasCompactSupport m hm).mul_left

/-- The even moments of the higher-order signed kernel. -/
noncomputable def higherOrderKernelEvenMoment (m r : ℕ) : ℝ :=
  ∫ t : ℝ, higherOrderKernelMomentIntegrand m r t

/-- The even moments of the full signed kernel are the Lagrange-weighted
sum of the scaled moments of the normalized bump. -/
theorem higherOrderKernel_evenMoment_formula
    (m r : ℕ) (hm : 2 ≤ m) :
    higherOrderKernelEvenMoment m r =
      ∑ i : Fin m,
        lagrangeWeight m i *
          ((nodeScale m i) ^ (2 * r) * bumpEvenMoment r) := by
  classical
  have htermInt (i : Fin m) :
      MeasureTheory.Integrable
        (fun t : ℝ =>
          lagrangeWeight m i *
            bumpPsiScaleMomentIntegrand (nodeScale m i) r t) :=
    (bumpPsiScaleMomentIntegrand_integrable
      (nodeScale m i) (nodeScale_pos m hm i) (nodeScale_le_two m hm i) r).const_mul
      (lagrangeWeight m i)
  have hpoint (t : ℝ) :
      higherOrderKernelMomentIntegrand m r t =
        ∑ i : Fin m,
          lagrangeWeight m i *
            bumpPsiScaleMomentIntegrand (nodeScale m i) r t := by
    simp only [higherOrderKernelMomentIntegrand, higherOrderKernel,
      bumpPsiScaleMomentIntegrand]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  calc
    higherOrderKernelEvenMoment m r =
        ∫ t : ℝ,
          ∑ i : Fin m,
            lagrangeWeight m i *
              bumpPsiScaleMomentIntegrand (nodeScale m i) r t := by
      unfold higherOrderKernelEvenMoment
      apply MeasureTheory.integral_congr_ae
      exact Filter.Eventually.of_forall hpoint
    _ = ∑ i : Fin m,
          ∫ t : ℝ,
            lagrangeWeight m i *
              bumpPsiScaleMomentIntegrand (nodeScale m i) r t := by
      simpa using
        (MeasureTheory.integral_finsetSum
          (Finset.univ : Finset (Fin m)) (fun i hi => htermInt i))
    _ = ∑ i : Fin m,
          lagrangeWeight m i *
            ((nodeScale m i) ^ (2 * r) * bumpEvenMoment r) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [MeasureTheory.integral_const_mul,
        bumpPsiScale_evenMoment (nodeScale m i) (nodeScale_pos m hm i) r]

/-- The higher-order signed kernel has unit total mass. -/
theorem higherOrderKernel_mass (m : ℕ) (hm : 2 ≤ m) :
    higherOrderKernelEvenMoment m 0 = 1 := by
  rw [higherOrderKernel_evenMoment_formula m 0 hm, bumpEvenMoment_zero]
  simpa using lagrangeWeight_mass m hm

/-- Every positive even moment below degree 2m is cancelled. -/
theorem higherOrderKernel_lowerMoment_cancel
    (m r : ℕ) (hm : 2 ≤ m) (hr₀ : 0 < r) (hr : r < m) :
    higherOrderKernelEvenMoment m r = 0 := by
  rw [higherOrderKernel_evenMoment_formula m r hm]
  have hscale (i : Fin m) :
      (nodeScale m i) ^ (2 * r) = (nodeSq m i) ^ r := by
    calc
      (nodeScale m i) ^ (2 * r) = ((nodeScale m i) ^ 2) ^ r := by
        rw [pow_mul]
      _ = (nodeSq m i) ^ r := by
        simp [nodeScale, Real.sq_sqrt (le_of_lt (nodeSq_pos m hm i))]
  simp_rw [hscale]
  have hfactor :
      (∑ i : Fin m,
        lagrangeWeight m i * ((nodeSq m i) ^ r * bumpEvenMoment r)) =
      (∑ i : Fin m,
        lagrangeWeight m i * (nodeSq m i) ^ r) * bumpEvenMoment r := by
    calc
      _ = ∑ i : Fin m,
            (lagrangeWeight m i * (nodeSq m i) ^ r) * bumpEvenMoment r := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by rw [Finset.sum_mul]
  rw [hfactor, lagrangeWeight_moment_cancel m r hm hr₀ hr]
  simp

/-- The first non-cancelled even moment of the full signed kernel. -/
theorem higherOrderKernel_topMoment (m : ℕ) (hm : 2 ≤ m) :
    higherOrderKernelEvenMoment m m =
      (-1 : ℝ) ^ (m + 1) * bumpEvenMoment m *
        (∏ i : Fin m, nodeSq m i) := by
  rw [higherOrderKernel_evenMoment_formula m m hm]
  have hscale (i : Fin m) :
      (nodeScale m i) ^ (2 * m) = (nodeSq m i) ^ m := by
    calc
      (nodeScale m i) ^ (2 * m) = ((nodeScale m i) ^ 2) ^ m := by
        rw [pow_mul]
      _ = (nodeSq m i) ^ m := by
        simp [nodeScale, Real.sq_sqrt (le_of_lt (nodeSq_pos m hm i))]
  simp_rw [hscale]
  have hfactor :
      (∑ i : Fin m,
        lagrangeWeight m i * ((nodeSq m i) ^ m * bumpEvenMoment m)) =
      (∑ i : Fin m,
        lagrangeWeight m i * (nodeSq m i) ^ m) * bumpEvenMoment m := by
    calc
      _ = ∑ i : Fin m,
            (lagrangeWeight m i * (nodeSq m i) ^ m) * bumpEvenMoment m := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by rw [Finset.sum_mul]
  rw [hfactor, lagrangeWeight_top_moment m hm]
  ring


/-! ### A positive resolvent for the Lagrange weights -/

/-- Evaluation of the node polynomial at a negative parameter. -/
theorem nodePolynomial_eval_neg (m : ℕ) (s : ℝ) :
    (nodePolynomial m).eval (-s) =
      ∏ i : Fin m, (-s - nodeSq m i) := by
  simp only [nodePolynomial, eval_prod, eval_sub, eval_X, eval_C]

/-- The signed product formula for the negative-parameter evaluation. -/
theorem nodePolynomial_eval_neg_formula (m : ℕ) (s : ℝ) :
    (nodePolynomial m).eval (-s) =
      (-1 : ℝ) ^ m * ∏ i : Fin m, (s + nodeSq m i) := by
  rw [nodePolynomial_eval_neg]
  calc
    (∏ i : Fin m, (-s - nodeSq m i)) =
        ∏ i : Fin m, ((-1 : ℝ) * (s + nodeSq m i)) := by
      apply Finset.prod_congr rfl
      intro i hi
      ring
    _ = (-1 : ℝ) ^ m * ∏ i : Fin m, (s + nodeSq m i) := by
      rw [Finset.prod_mul_distrib]
      simp

/-- The node polynomial has no zero at a negative real parameter. -/
theorem nodePolynomial_eval_neg_ne_zero
    (m : ℕ) (hm : 2 ≤ m) {s : ℝ} (hs : 0 < s) :
    (nodePolynomial m).eval (-s) ≠ 0 := by
  rw [nodePolynomial_eval_neg_formula]
  apply mul_ne_zero
  · exact pow_ne_zero m (by norm_num : (-1 : ℝ) ≠ 0)
  · apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    exact ne_of_gt (add_pos hs (nodeSq_pos m hm i))

/-- The polynomial obtained by subtracting the node polynomial from its
value at the point negative s. It vanishes there and is divisible
by the corresponding monic linear factor. -/
noncomputable def nodeResolventNumerator (m : ℕ) (s : ℝ) : ℝ[X] :=
  C ((nodePolynomial m).eval (-s)) - nodePolynomial m

/-- The quotient polynomial whose values at the nodes encode
the resolvent denominators x_i + s. -/
noncomputable def nodeResolventQuotient (m : ℕ) (s : ℝ) : ℝ[X] :=
  nodeResolventNumerator m s /ₘ (X + C s)

/-- Multiplication by the linear factor recovers the resolvent numerator. -/
theorem nodeResolventQuotient_mul (m : ℕ) (s : ℝ) :
    (X + C s) * nodeResolventQuotient m s =
      nodeResolventNumerator m s := by
  have hroot :
      Polynomial.IsRoot (nodeResolventNumerator m s) (-s) := by
    change (nodeResolventNumerator m s).eval (-s) = 0
    simp [nodeResolventNumerator]
  simpa [nodeResolventQuotient, nodeResolventNumerator, sub_eq_add_neg] using
    (Polynomial.mul_divByMonic_eq_iff_isRoot
      (p := nodeResolventNumerator m s) (a := -s)).2 hroot

/-- The resolvent quotient has degree strictly below the node count. -/
theorem nodeResolventQuotient_degree_lt
    (m : ℕ) (hm : 2 ≤ m) (s : ℝ) :
    (nodeResolventQuotient m s).degree < m := by
  have hmpos : 0 < m := by omega
  have hpMonic : (nodePolynomial m).Monic := nodePolynomial_monic m
  have hpNe : nodePolynomial m ≠ 0 := hpMonic.ne_zero
  have hpDegree : (nodePolynomial m).degree = m := by
    rw [Polynomial.degree_eq_natDegree hpNe, nodePolynomial_natDegree]
  have hconstDegree :
      (C ((nodePolynomial m).eval (-s))).degree <
        (nodePolynomial m).degree := by
    calc
      (C ((nodePolynomial m).eval (-s))).degree ≤ 0 := Polynomial.degree_C_le
      _ < (m : WithBot ℕ) := WithBot.coe_lt_coe.mpr hmpos
      _ = (nodePolynomial m).degree := hpDegree.symm
  have hnumDegree :
      (nodeResolventNumerator m s).degree = m := by
    rw [nodeResolventNumerator,
      Polynomial.degree_sub_eq_right_of_degree_lt hconstDegree, hpDegree]
  have hnumNe : nodeResolventNumerator m s ≠ 0 := by
    apply ne_zero_of_degree_gt
    rw [hnumDegree]
    exact WithBot.coe_pos.mpr hmpos
  have hdenDegree : (0 : WithBot ℕ) < (X + C s : ℝ[X]).degree := by
    rw [Polynomial.degree_X_add_C]
    exact WithBot.coe_pos.mpr (by norm_num)
  have hquot := Polynomial.degree_divByMonic_lt
    (nodeResolventNumerator m s) (X + C s) hnumNe hdenDegree
  rw [hnumDegree] at hquot
  exact hquot

/-- Evaluation of the resolvent quotient at a node. -/
theorem nodeResolventQuotient_eval_node
    (m : ℕ) (hm : 2 ≤ m) (s : ℝ) (i : Fin m) :
    (nodeSq m i + s) *
      (nodeResolventQuotient m s).eval (nodeSq m i) =
      (nodePolynomial m).eval (-s) := by
  have h := congrArg (fun P : ℝ[X] => P.eval (nodeSq m i))
    (nodeResolventQuotient_mul m s)
  simpa [nodeResolventNumerator, eval_mul, eval_add, eval_X, eval_C,
    nodePolynomial_eval_node] using h

/-- Evaluation of the resolvent quotient at zero. -/
theorem nodeResolventQuotient_eval_zero
    (m : ℕ) (s : ℝ) :
    s * (nodeResolventQuotient m s).eval 0 =
      (nodePolynomial m).eval (-s) - (nodePolynomial m).eval 0 := by
  have h := congrArg (fun P : ℝ[X] => P.eval 0)
    (nodeResolventQuotient_mul m s)
  simpa [nodeResolventNumerator, eval_mul, eval_add, eval_X, eval_C] using h

/-- The value of the resolvent quotient at a node is the negative-parameter
node-polynomial value divided by the corresponding linear denominator. -/
theorem nodeResolventQuotient_eval_node_div
    (m : ℕ) (hm : 2 ≤ m) {s : ℝ} (hs : 0 < s) (i : Fin m) :
    (nodeResolventQuotient m s).eval (nodeSq m i) =
      (nodePolynomial m).eval (-s) / (nodeSq m i + s) := by
  have hden : 0 < nodeSq m i + s := add_pos (nodeSq_pos m hm i) hs
  calc
    (nodeResolventQuotient m s).eval (nodeSq m i) =
        ((nodeSq m i + s) *
          (nodeResolventQuotient m s).eval (nodeSq m i)) /
          (nodeSq m i + s) := by
            field_simp [ne_of_gt hden]
    _ = (nodePolynomial m).eval (-s) / (nodeSq m i + s) := by
      rw [nodeResolventQuotient_eval_node m hm s i]

/-- The Lagrange weights satisfy an exact positive-resolvent identity. -/
theorem lagrangeWeight_resolvent_identity
    (m : ℕ) (hm : 2 ≤ m) {s : ℝ} (hs : 0 < s) :
    (∑ i : Fin m, lagrangeWeight m i / (nodeSq m i + s)) =
      (1 / s) *
        (1 - ∏ i : Fin m, nodeSq m i / (nodeSq m i + s)) := by
  classical
  let Q := nodeResolventQuotient m s
  let pval := (nodePolynomial m).eval (-s)
  let pzero := (nodePolynomial m).eval 0
  have hQdegree : Q.degree < m := nodeResolventQuotient_degree_lt m hm s
  have hinterp := weighted_eval_eq_eval_zero m hm Q hQdegree
  have hsumQ :
      (∑ i : Fin m,
        lagrangeWeight m i * (pval / (nodeSq m i + s))) =
        Q.eval 0 := by
    calc
      _ = ∑ i : Fin m,
            lagrangeWeight m i * Q.eval (nodeSq m i) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [show Q = nodeResolventQuotient m s by rfl,
          nodeResolventQuotient_eval_node_div m hm hs i]
      _ = Q.eval 0 := hinterp
  have hsumMul :
      pval * (∑ i : Fin m,
        lagrangeWeight m i / (nodeSq m i + s)) = Q.eval 0 := by
    calc
      pval * (∑ i : Fin m,
          lagrangeWeight m i / (nodeSq m i + s)) =
          ∑ i : Fin m,
            pval * (lagrangeWeight m i / (nodeSq m i + s)) := by
        rw [Finset.mul_sum]
      _ = ∑ i : Fin m,
            lagrangeWeight m i * (pval / (nodeSq m i + s)) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hden : nodeSq m i + s ≠ 0 :=
          ne_of_gt (add_pos (nodeSq_pos m hm i) hs)
        field_simp [hden]
      _ = Q.eval 0 := hsumQ
  have hzero :
      s * Q.eval 0 = pval - pzero := by
    simpa [Q, pval, pzero] using
      nodeResolventQuotient_eval_zero m s
  have hmain :
      s * pval *
        (∑ i : Fin m,
          lagrangeWeight m i / (nodeSq m i + s)) =
        pval - pzero := by
    calc
      _ = s * (pval *
          (∑ i : Fin m,
            lagrangeWeight m i / (nodeSq m i + s))) := by ring
      _ = s * Q.eval 0 := by rw [hsumMul]
      _ = pval - pzero := hzero
  have hsign : (-1 : ℝ) ^ m ≠ 0 :=
    pow_ne_zero m (by norm_num)
  have hdenProduct :
      (∏ i : Fin m, (s + nodeSq m i)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    exact ne_of_gt (add_pos hs (nodeSq_pos m hm i))
  have hpval : pval ≠ 0 := by
    dsimp [pval]
    rw [nodePolynomial_eval_neg_formula]
    exact mul_ne_zero hsign hdenProduct
  have hratio :
      pzero / pval =
        ∏ i : Fin m, nodeSq m i / (nodeSq m i + s) := by
    dsimp [pzero, pval]
    rw [nodePolynomial_eval_zero, nodePolynomial_eval_neg_formula]
    calc
      ((-1 : ℝ) ^ m * ∏ i : Fin m, nodeSq m i) /
          ((-1 : ℝ) ^ m * ∏ i : Fin m, (s + nodeSq m i)) =
          (∏ i : Fin m, nodeSq m i) /
            (∏ i : Fin m, (s + nodeSq m i)) := by
        field_simp [hsign, hdenProduct]
      _ = ∏ i : Fin m, nodeSq m i / (s + nodeSq m i) := by
        rw [← Finset.prod_div_distrib]
      _ = ∏ i : Fin m, nodeSq m i / (nodeSq m i + s) := by
        apply Finset.prod_congr rfl
        intro i hi
        congr 1
        ring
  have hscaled :
      s * (∑ i : Fin m,
        lagrangeWeight m i / (nodeSq m i + s)) =
        1 - pzero / pval := by
    calc
      _ = (s * pval *
          (∑ i : Fin m,
            lagrangeWeight m i / (nodeSq m i + s))) / pval := by
        field_simp [hpval]
      _ = (pval - pzero) / pval := by rw [hmain]
      _ = 1 - pzero / pval := by
        field_simp [hpval]
  let S : ℝ := ∑ i : Fin m, lagrangeWeight m i / (nodeSq m i + s)
  calc
    S = (1 / s) * (s * S) := by
      dsimp [S]
      field_simp [ne_of_gt hs]
    _ = (1 / s) *
          (1 - ∏ i : Fin m, nodeSq m i / (nodeSq m i + s)) := by
      change (1 / s) * (s *
        (∑ i : Fin m, lagrangeWeight m i / (nodeSq m i + s))) = _
      rw [hscaled, hratio]

/-- The Lagrange-weighted resolvent is strictly positive on positive
parameters. -/
theorem lagrangeWeight_resolvent_pos
    (m : ℕ) (hm : 2 ≤ m) {s : ℝ} (hs : 0 < s) :
    0 < ∑ i : Fin m, lagrangeWeight m i / (nodeSq m i + s) := by
  rw [lagrangeWeight_resolvent_identity m hm hs]
  have hfactor (i : Fin m) :
      0 < nodeSq m i / (nodeSq m i + s) ∧
        nodeSq m i / (nodeSq m i + s) < 1 := by
    have hx := nodeSq_pos m hm i
    have hden : 0 < nodeSq m i + s := add_pos hx hs
    constructor
    · exact div_pos hx hden
    · exact (div_lt_one hden).2 (by linarith)
  have hprod :
      ∏ i : Fin m, nodeSq m i / (nodeSq m i + s) < 1 := by
    calc
      ∏ i : Fin m, nodeSq m i / (nodeSq m i + s) =
          ∏ i ∈ (Finset.univ : Finset (Fin m)),
            nodeSq m i / (nodeSq m i + s) := by simp
      _ < ∏ i ∈ (Finset.univ : Finset (Fin m)), (1 : ℝ) :=
        Finset.prod_lt_prod_of_nonempty₀
          (by
            intro i hi
            exact (hfactor i).1)
          (by
            intro i hi
            exact (hfactor i).2)
          ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      _ = 1 := by simp
  exact mul_pos (one_div_pos.mpr hs) (sub_pos.mpr hprod)


/-- The square-root dilation scale recovers its squared node. -/
theorem nodeScale_sq (m : ℕ) (hm : 2 ≤ m) (i : Fin m) :
    (nodeScale m i) ^ 2 = nodeSq m i := by
  simp [nodeScale, Real.sq_sqrt (le_of_lt (nodeSq_pos m hm i))]

/-- A resolvent term is a scaled Cauchy kernel. -/
theorem nodeResolventTerm_eq_scaled
    (m : ℕ) (hm : 2 ≤ m) (i : Fin m) :
    (fun t : ℝ => (nodeSq m i + t ^ 2)⁻¹) =
      fun t : ℝ =>
        ((nodeScale m i)⁻¹) ^ 2 *
          (1 + ((nodeScale m i)⁻¹ * t) ^ 2)⁻¹ := by
  funext t
  have ha : 0 < nodeScale m i := nodeScale_pos m hm i
  rw [← nodeScale_sq m hm i]
  have hden : (nodeScale m i) ^ 2 + t ^ 2 ≠ 0 := by
    have hpos : 0 < (nodeScale m i) ^ 2 + t ^ 2 := by
      nlinarith [sq_pos_of_pos ha, sq_nonneg t]
    exact ne_of_gt hpos
  have hunit : 1 + ((nodeScale m i)⁻¹ * t) ^ 2 ≠ 0 := by
    positivity
  field_simp [ha.ne', hden, hunit]

/-- Each real-line resolvent term is integrable. -/
theorem nodeResolventTerm_integrable
    (m : ℕ) (hm : 2 ≤ m) (i : Fin m) :
    MeasureTheory.Integrable
      (fun t : ℝ => (nodeSq m i + t ^ 2)⁻¹) := by
  rw [nodeResolventTerm_eq_scaled m hm i]
  have ha : 0 < nodeScale m i := nodeScale_pos m hm i
  have hb : (nodeScale m i)⁻¹ ≠ 0 := inv_ne_zero ha.ne'
  have hbase :
      MeasureTheory.Integrable
        (fun t : ℝ => (1 + ((nodeScale m i)⁻¹ * t) ^ 2)⁻¹) :=
    integrable_inv_one_add_mul_sq (b := (nodeScale m i)⁻¹) hb
  exact hbase.const_mul (((nodeScale m i)⁻¹) ^ 2)

/-- The integral of each real-line resolvent term is exactly pi over
the corresponding dilation scale. -/
theorem nodeResolventTerm_integral
    (m : ℕ) (hm : 2 ≤ m) (i : Fin m) :
    (∫ t : ℝ, (nodeSq m i + t ^ 2)⁻¹) =
      Real.pi / nodeScale m i := by
  rw [nodeResolventTerm_eq_scaled m hm i,
    MeasureTheory.integral_const_mul,
    integral_univ_inv_one_add_mul_sq ((nodeScale m i)⁻¹)]
  rw [abs_of_pos (inv_pos.mpr (nodeScale_pos m hm i))]
  field_simp [(nodeScale_pos m hm i).ne']

/-- The real-line Cauchy-resolvent integrand for the inverse-scale
Lagrange moment. -/
noncomputable def higherOrderKernelResolventIntegrand
    (m : ℕ) (t : ℝ) : ℝ :=
  ∑ i : Fin m,
    lagrangeWeight m i * (nodeSq m i + t ^ 2)⁻¹

/-- Exact integral representation of the positive inverse-scale
Lagrange moment, using the real-line Cauchy kernel. -/
theorem higherOrderKernel_inverse_scale_integral
    (m : ℕ) (hm : 2 ≤ m) :
    (∫ t : ℝ, higherOrderKernelResolventIntegrand m t) =
      Real.pi *
        (∑ i : Fin m, lagrangeWeight m i / nodeScale m i) := by
  have htermInt (i : Fin m) :
      MeasureTheory.Integrable
        (fun t : ℝ =>
          lagrangeWeight m i * (nodeSq m i + t ^ 2)⁻¹) :=
    (nodeResolventTerm_integrable m hm i).const_mul
      (lagrangeWeight m i)
  calc
    (∫ t : ℝ, higherOrderKernelResolventIntegrand m t) =
        ∑ i : Fin m,
          ∫ t : ℝ,
            lagrangeWeight m i * (nodeSq m i + t ^ 2)⁻¹ := by
      simpa [higherOrderKernelResolventIntegrand] using
        (MeasureTheory.integral_finsetSum
          (Finset.univ : Finset (Fin m)) (fun i hi => htermInt i))
    _ = ∑ i : Fin m,
          lagrangeWeight m i * (Real.pi / nodeScale m i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [MeasureTheory.integral_const_mul,
        nodeResolventTerm_integral m hm i]
    _ = Real.pi *
          (∑ i : Fin m, lagrangeWeight m i / nodeScale m i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring


/-- Positivity of the Lagrange-weighted inverse square-root moment.
The integral proof uses the positive resolvent and the exact Cauchy-kernel
integral on the real line. -/
theorem lagrangeWeight_inverse_scale_pos (m : ℕ) (hm : 2 ≤ m) :
    0 < ∑ i : Fin m, lagrangeWeight m i / nodeScale m i := by
  let F : ℝ → ℝ := fun t =>
    ∑ i : Fin m,
      lagrangeWeight m i * (nodeSq m i + t ^ 2)⁻¹
  have htermInt (i : Fin m) :
      MeasureTheory.Integrable
        (fun t : ℝ =>
          lagrangeWeight m i * (nodeSq m i + t ^ 2)⁻¹) :=
    (nodeResolventTerm_integrable m hm i).const_mul (lagrangeWeight m i)
  have hFint : MeasureTheory.Integrable F := by
    simpa [F] using
      (MeasureTheory.integrable_finsetSum
        (Finset.univ : Finset (Fin m)) (fun i hi => htermInt i))
  have hF_integral :
      (∫ t : ℝ, F t) =
        Real.pi * (∑ i : Fin m, lagrangeWeight m i / nodeScale m i) := by
    calc
      (∫ t : ℝ, F t) =
          ∑ i : Fin m,
            ∫ t : ℝ,
              lagrangeWeight m i * (nodeSq m i + t ^ 2)⁻¹ := by
        simpa [F] using
          (MeasureTheory.integral_finsetSum
            (Finset.univ : Finset (Fin m)) (fun i hi => htermInt i))
      _ = ∑ i : Fin m,
            lagrangeWeight m i * (Real.pi / nodeScale m i) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [MeasureTheory.integral_const_mul,
          nodeResolventTerm_integral m hm i]
      _ = ∑ i : Fin m,
            Real.pi * (lagrangeWeight m i / nodeScale m i) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = Real.pi * (∑ i : Fin m,
            lagrangeWeight m i / nodeScale m i) := by
        rw [Finset.mul_sum]
  have hbad :
      {t : ℝ | ¬ 0 ≤ F t} ⊆ ({0} : Set ℝ) := by
    intro t ht
    by_contra ht0
    have hpos : 0 < F t := by
      simpa [F, div_eq_mul_inv] using
        (lagrangeWeight_resolvent_pos m hm (sq_pos_of_ne_zero ht0))
    have hneg : F t < 0 := lt_of_not_ge ht
    linarith
  have hF_nonneg : 0 ≤ᵐ[MeasureTheory.volume] F := by
    change ∀ᵐ t : ℝ ∂MeasureTheory.volume, 0 ≤ F t
    rw [MeasureTheory.ae_iff]
    exact MeasureTheory.measure_mono_null hbad (by simp)
  have hF_support : 0 < MeasureTheory.volume (Function.support F) := by
    have hsubset :
        Set.Ioo (1 : ℝ) 2 ⊆ Function.support F := by
      intro t ht
      rw [Function.mem_support]
      apply ne_of_gt
      have htpos : 0 < t ^ 2 :=
        sq_pos_of_pos (lt_trans zero_lt_one ht.1)
      simpa [F, div_eq_mul_inv] using
        (lagrangeWeight_resolvent_pos m hm htpos)
    have hvol : MeasureTheory.volume (Set.Ioo (1 : ℝ) 2) = 1 := by
      simp
      norm_num
    calc
      0 < 1 := by norm_num
      _ = MeasureTheory.volume (Set.Ioo (1 : ℝ) 2) := hvol.symm
      _ ≤ MeasureTheory.volume (Function.support F) :=
        MeasureTheory.measure_mono hsubset
  have hIntegralPos : 0 < ∫ t : ℝ, F t :=
    (MeasureTheory.integral_pos_iff_support_of_nonneg_ae
      hF_nonneg hFint).2 hF_support
  rw [hF_integral] at hIntegralPos
  by_contra hnot
  have hsum_nonpos :
      (∑ i : Fin m, lagrangeWeight m i / nodeScale m i) ≤ 0 :=
    le_of_not_gt hnot
  have hprod_nonpos :
      Real.pi *
        (∑ i : Fin m, lagrangeWeight m i / nodeScale m i) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le hsum_nonpos
  linarith


/-- On the unit interval, every dilated normalized bump is on its
constant core, so the signed kernel is itself constant there. -/
theorem higherOrderKernel_plateau
    (m : ℕ) (hm : 2 ≤ m) {t : ℝ} (ht : |t| ≤ 1) :
    higherOrderKernel m t =
      bumpPhiIntegral⁻¹ *
        (∑ i : Fin m, lagrangeWeight m i / nodeScale m i) := by
  unfold higherOrderKernel
  calc
    (∑ i : Fin m,
        lagrangeWeight m i * bumpPsiScale (nodeScale m i) t) =
      ∑ i : Fin m,
        lagrangeWeight m i *
          ( (nodeScale m i)⁻¹ * bumpPhiIntegral⁻¹) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [bumpPsiScale]
      have ha : 0 < nodeScale m i := nodeScale_pos m hm i
      have habs : |t / nodeScale m i| ≤ (3 / 4 : ℝ) := by
        rw [abs_div, abs_of_pos ha]
        apply (div_le_iff₀ ha).2
        nlinarith [ht, nodeScale_ge_three_halves m hm i]
      rw [bumpPsi_eq_inv_integral_of_abs_le habs]
    _ = bumpPhiIntegral⁻¹ *
        (∑ i : Fin m, lagrangeWeight m i / nodeScale m i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring

/-- The higher-order signed kernel is strictly positive on its central
unit interval. -/
theorem higherOrderKernel_pos_of_abs_le
    (m : ℕ) (hm : 2 ≤ m) {t : ℝ} (ht : |t| ≤ 1) :
    0 < higherOrderKernel m t := by
  rw [higherOrderKernel_plateau m hm ht]
  exact mul_pos (inv_pos.mpr bumpPhiIntegral_pos)
    (lagrangeWeight_inverse_scale_pos m hm)

/-- A zero second moment together with the positive central plateau forces
the signed kernel to take a negative value somewhere. -/
theorem higherOrderKernel_negative_exists
    (m : ℕ) (hm : 2 ≤ m) :
    ∃ t : ℝ, higherOrderKernel m t < 0 := by
  by_contra hnone
  have hnonneg : ∀ t : ℝ, 0 ≤ higherOrderKernel m t := by
    intro t
    exact le_of_not_gt (fun ht => hnone ⟨t, ht⟩)
  let F : ℝ → ℝ := higherOrderKernelMomentIntegrand m 1
  have hFint : MeasureTheory.Integrable F := by
    exact higherOrderKernelMomentIntegrand_integrable m 1 hm
  have hF_nonneg : 0 ≤ᵐ[MeasureTheory.volume] F := by
    filter_upwards with t
    simpa [F, higherOrderKernelMomentIntegrand] using
      (mul_nonneg (sq_nonneg t) (hnonneg t))
  have hzero : (∫ t : ℝ, F t) = 0 := by
    simpa [F, higherOrderKernelEvenMoment] using
      (higherOrderKernel_lowerMoment_cancel m 1 hm (by norm_num) (by omega))
  have hsubset :
      Set.Ioo (1 / 4 : ℝ) (1 / 2 : ℝ) ⊆ Function.support F := by
    intro t ht
    have htmem : (1 / 4 : ℝ) < t ∧ t < (1 / 2 : ℝ) := by
      simpa only [Set.mem_Ioo] using ht
    rw [Function.mem_support]
    apply ne_of_gt
    have htpos : 0 < t := by linarith
    have htabs : |t| ≤ 1 := by
      rw [abs_of_pos htpos]
      linarith
    have hGpos : 0 < higherOrderKernel m t :=
      higherOrderKernel_pos_of_abs_le m hm htabs
    have ht2 : 0 < t ^ 2 := sq_pos_of_pos htpos
    have hprod : 0 < t ^ 2 * higherOrderKernel m t :=
      mul_pos ht2 hGpos
    simpa [F, higherOrderKernelMomentIntegrand] using hprod
  have hsupport :
      0 < MeasureTheory.volume (Function.support F) := by
    have hvol :
        0 < MeasureTheory.volume (Set.Ioo (1 / 4 : ℝ) (1 / 2 : ℝ)) := by
      simp
      norm_num
    exact lt_of_lt_of_le hvol (MeasureTheory.measure_mono hsubset)
  have hIntegralPos : 0 < ∫ t : ℝ, F t :=
    (MeasureTheory.integral_pos_iff_support_of_nonneg_ae
      hF_nonneg hFint).2 hsupport
  rw [hzero] at hIntegralPos
  norm_num at hIntegralPos

/-- The higher-order kernel takes both positive and negative values. -/
theorem higherOrderKernel_changes_sign
    (m : ℕ) (hm : 2 ≤ m) :
    ∃ tneg tpos : ℝ,
      higherOrderKernel m tneg < 0 ∧ 0 < higherOrderKernel m tpos := by
  obtain ⟨tneg, htneg⟩ := higherOrderKernel_negative_exists m hm
  refine ⟨tneg, 0, htneg, ?_⟩
  exact higherOrderKernel_pos_of_abs_le m hm (by norm_num)


/-! ### Schwartz Fourier decay and exact Poisson summation -/

/-- The complex-valued Schwartz representative of the higher-order
signed kernel. -/
noncomputable def higherOrderKernelSchwartz (m : ℕ) (hm : 2 ≤ m) :
    𝓢(ℝ, ℂ) :=
  ((higherOrderKernel_hasCompactSupport m hm).comp_left rfl).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (higherOrderKernel_contDiff m))

/-- The Fourier transform of the actual higher-order signed kernel. -/
noncomputable def higherOrderKernelFourier
    (m : ℕ) (hm : 2 ≤ m) (ξ : ℝ) : ℂ :=
  𝓕 (fun t : ℝ => Complex.ofReal (higherOrderKernel m t)) ξ

/-- The raw Fourier transform agrees with its Schwartz-space
representative. -/
theorem higherOrderKernelFourier_eq_schwartz
    (m : ℕ) (hm : 2 ≤ m) (ξ : ℝ) :
    higherOrderKernelFourier m hm ξ =
      (𝓕 (higherOrderKernelSchwartz m hm) : 𝓢(ℝ, ℂ)) ξ := by
  rw [higherOrderKernelFourier, higherOrderKernelSchwartz,
    SchwartzMap.fourier_coe]
  rfl

/-- Every polynomially weighted Fourier transform of the higher-order
kernel is bounded, giving rapid decay of arbitrary order. -/
theorem higherOrderKernel_fourier_rapid_decay
    (m : ℕ) (hm : 2 ≤ m) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ ξ : ℝ,
        |ξ| ^ k * ‖higherOrderKernelFourier m hm ξ‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ :=
    (𝓕 (higherOrderKernelSchwartz m hm)).decay k 0
  refine ⟨C, hC, fun ξ => ?_⟩
  simpa only [higherOrderKernelFourier_eq_schwartz,
    norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hbound ξ

/-- The normalized dilation of the higher-order kernel. -/
noncomputable def higherOrderKernelScale (m : ℕ) (T t : ℝ) : ℝ :=
  T⁻¹ * higherOrderKernel m (t / T)

/-- Scaling preserves smoothness. -/
theorem higherOrderKernelScale_contDiff (m : ℕ) (T : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (higherOrderKernelScale m T) := by
  have harg :
      ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t / T) :=
    (contDiff_id : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t)).div_const T
  have hcomp :
      ContDiff ℝ (⊤ : ℕ∞)
        (fun t : ℝ => higherOrderKernel m (t / T)) :=
    (higherOrderKernel_contDiff m).comp harg
  have hconst : ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ => T⁻¹) :=
    contDiff_const
  change ContDiff ℝ (⊤ : ℕ∞)
    (fun t : ℝ => T⁻¹ * higherOrderKernel m (t / T))
  exact hconst.mul hcomp

/-- The dilated higher-order kernel vanishes beyond its scaled support. -/
theorem higherOrderKernelScale_zero_of_abs_ge
    (m : ℕ) (hm : 2 ≤ m) (T : ℝ) (hT : 0 < T)
    {t : ℝ} (ht : (7 / 4 : ℝ) * T ≤ |t|) :
    higherOrderKernelScale m T t = 0 := by
  have hscaled : (7 / 4 : ℝ) ≤ |t / T| := by
    rw [abs_div, abs_of_pos hT]
    exact (le_div_iff₀ hT).2 ht
  simp [higherOrderKernelScale,
    higherOrderKernel_zero_of_abs_ge m hm hscaled]

/-- The support of the dilated kernel lies in its compact scaled interval. -/
theorem higherOrderKernelScale_support_subset
    (m : ℕ) (hm : 2 ≤ m) (T : ℝ) (hT : 0 < T) :
    Function.support (higherOrderKernelScale m T) ⊆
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
    exact higherOrderKernelScale_zero_of_abs_ge m hm T hT hlarge
  · have hpos : (7 / 4 : ℝ) * T < t := lt_of_not_ge hright
    have hlarge : (7 / 4 : ℝ) * T ≤ |t| := by
      rw [abs_of_pos (by nlinarith [hpos, hT])]
      linarith
    exact higherOrderKernelScale_zero_of_abs_ge m hm T hT hlarge

/-- Every positive dilation of the higher-order kernel has compact support. -/
theorem higherOrderKernelScale_hasCompactSupport
    (m : ℕ) (hm : 2 ≤ m) (T : ℝ) (hT : 0 < T) :
    HasCompactSupport (higherOrderKernelScale m T) :=
  HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc :
      IsCompact (Set.Icc (-((7 / 4 : ℝ) * T)) ((7 / 4 : ℝ) * T)))
    (higherOrderKernelScale_support_subset m hm T hT)

/-- The additive character used in the shifted Poisson formula. -/
noncomputable def higherOrderKernelCharacter (β t : ℝ) : ℂ :=
  Complex.exp (↑(2 * Real.pi * β * t) * Complex.I)

/-- The modulated, dilated kernel appearing on the left of Poisson summation. -/
noncomputable def higherOrderKernelPoissonInput
    (m : ℕ) (T β t : ℝ) : ℂ :=
  higherOrderKernelCharacter β t *
    Complex.ofReal (higherOrderKernelScale m T t)

/-- The modulated, dilated input is infinitely differentiable. -/
theorem higherOrderKernelPoissonInput_contDiff
    (m : ℕ) (T β : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (higherOrderKernelPoissonInput m T β) := by
  have hreal :
      ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => 2 * Real.pi * β * t) := by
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
          Complex.exp
            (Complex.ofReal (2 * Real.pi * β * t) * Complex.I)) :=
    Complex.contDiff_exp.comp harg
  have hscale :
      ContDiff ℝ (⊤ : ℕ∞)
        (fun t : ℝ => Complex.ofReal (higherOrderKernelScale m T t)) :=
    Complex.ofRealCLM.contDiff.comp (higherOrderKernelScale_contDiff m T)
  change ContDiff ℝ (⊤ : ℕ∞)
    (fun t : ℝ =>
      higherOrderKernelCharacter β t *
        Complex.ofReal (higherOrderKernelScale m T t))
  exact hchar.mul hscale

/-- Modulation by the additive character does not enlarge support. -/
theorem higherOrderKernelPoissonInput_hasCompactSupport
    (m : ℕ) (hm : 2 ≤ m) (T β : ℝ) (hT : 0 < T) :
    HasCompactSupport (higherOrderKernelPoissonInput m T β) := by
  have hscale :
      HasCompactSupport
        (fun t : ℝ =>
          Complex.ofReal (higherOrderKernelScale m T t)) := by
    change HasCompactSupport
      (Complex.ofReal ∘ higherOrderKernelScale m T)
    exact (higherOrderKernelScale_hasCompactSupport m hm T hT).comp_left
      (g := Complex.ofReal) (by simp)
  change HasCompactSupport
    (fun t : ℝ =>
      higherOrderKernelCharacter β t *
        Complex.ofReal (higherOrderKernelScale m T t))
  exact hscale.mul_left

/-- The modulated, dilated kernel as an actual Schwartz function. -/
noncomputable def higherOrderKernelPoissonSchwartz
    (m : ℕ) (hm : 2 ≤ m) (T β : ℝ) (hT : 0 < T) :
    𝓢(ℝ, ℂ) :=
  (higherOrderKernelPoissonInput_hasCompactSupport m hm T β hT).toSchwartzMap
    (higherOrderKernelPoissonInput_contDiff m T β)

/-- Exact Poisson summation for the modulated, dilated higher-order kernel. -/
theorem higherOrderKernel_poisson_sum
    (m : ℕ) (hm : 2 ≤ m) (T β : ℝ) (hT : 0 < T) :
    ∑' n : ℤ, higherOrderKernelPoissonInput m T β n =
      ∑' k : ℤ,
        𝓕 (higherOrderKernelPoissonSchwartz m hm T β hT) k := by
  simpa [higherOrderKernelPoissonSchwartz,
    higherOrderKernelPoissonInput, higherOrderKernelCharacter,
    higherOrderKernelScale] using
      (SchwartzMap.tsum_eq_tsum_fourier
        (higherOrderKernelPoissonSchwartz m hm T β hT) 0)

/-- Exact Fourier scaling for the normalized dilation of the
higher-order kernel. -/
theorem higherOrderKernelScale_fourier
    (m : ℕ) (hm : 2 ≤ m) (T ξ : ℝ) (hT : 0 < T) :
    𝓕 (fun t : ℝ =>
      Complex.ofReal (higherOrderKernelScale m T t)) ξ =
        higherOrderKernelFourier m hm (T * ξ) := by
  rw [Real.fourier_real_eq_integral_exp_smul,
    higherOrderKernelFourier,
    Real.fourier_real_eq_integral_exp_smul]
  let H : ℝ → ℂ := fun u =>
    Complex.exp (↑(-2 * Real.pi * (T * u) * ξ) * Complex.I) *
      Complex.ofReal (higherOrderKernel m u)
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
          Complex.ofReal (higherOrderKernelScale m T t) =
        Complex.ofReal (T⁻¹) * H (T⁻¹ * t) := by
    simp only [higherOrderKernelScale, smul_eq_mul, Complex.ofReal_mul, H]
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
        Complex.ofReal (higherOrderKernelScale m T t)) =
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
          Complex.ofReal (higherOrderKernel m u) := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards with u
        simp only [H, smul_eq_mul]
        congr 1
        congr 1
        ring_nf

/-- Modulation by frequency β shifts the Fourier variable by β. -/
theorem higherOrderKernelPoissonInput_fourier_shift
    (m : ℕ) (T β ξ : ℝ) :
    𝓕 (higherOrderKernelPoissonInput m T β) ξ =
      𝓕 (fun t : ℝ =>
        Complex.ofReal (higherOrderKernelScale m T t)) (ξ - β) := by
  rw [Real.fourier_real_eq_integral_exp_smul,
    Real.fourier_real_eq_integral_exp_smul]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with t
  simp only [higherOrderKernelPoissonInput,
    higherOrderKernelCharacter, smul_eq_mul]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 1
  push_cast
  ring_nf

/-- The Fourier coefficients of the modulated Schwartz input are the
shifted samples of the higher-order kernel Fourier transform. -/
theorem higherOrderKernelPoissonSchwartz_fourier
    (m : ℕ) (hm : 2 ≤ m) (T β : ℝ) (hT : 0 < T) (k : ℤ) :
    (𝓕 (higherOrderKernelPoissonSchwartz m hm T β hT) :
      𝓢(ℝ, ℂ)) k =
      higherOrderKernelFourier m hm
        (T * ((k : ℝ) - β)) := by
  have hcoe :
      (𝓕 (higherOrderKernelPoissonSchwartz m hm T β hT) :
        𝓢(ℝ, ℂ)) (k : ℝ) =
        𝓕 (higherOrderKernelPoissonInput m T β) (k : ℝ) := by
    rw [higherOrderKernelPoissonSchwartz, SchwartzMap.fourier_coe]
    rfl
  calc
    (𝓕 (higherOrderKernelPoissonSchwartz m hm T β hT) :
        𝓢(ℝ, ℂ)) k =
        𝓕 (higherOrderKernelPoissonInput m T β) (k : ℝ) := hcoe
    _ = 𝓕 (fun t : ℝ =>
          Complex.ofReal (higherOrderKernelScale m T t))
          ((k : ℝ) - β) :=
      higherOrderKernelPoissonInput_fourier_shift m T β (k : ℝ)
    _ = higherOrderKernelFourier m hm
          (T * ((k : ℝ) - β)) :=
      higherOrderKernelScale_fourier m hm T ((k : ℝ) - β) hT

/-- Exact frequency-shifted Poisson summation for the higher-order kernel. -/
theorem higherOrderKernel_poisson_exact
    (m : ℕ) (hm : 2 ≤ m) (T β : ℝ) (hT : 0 < T) :
    ∑' n : ℤ, higherOrderKernelPoissonInput m T β n =
      ∑' k : ℤ,
        higherOrderKernelFourier m hm (T * ((k : ℝ) - β)) := by
  rw [higherOrderKernel_poisson_sum m hm T β hT]
  apply tsum_congr
  intro k
  exact higherOrderKernelPoissonSchwartz_fourier m hm T β hT k

/-! ### Fourier jets and the general order-2m small-frequency expansion -/

/-- The complex moment integrand used to differentiate the Fourier
transform of the higher-order kernel under the integral sign. -/
noncomputable def higherOrderKernelComplexMomentIntegrand
    (m n : ℕ) (t : ℝ) : ℂ :=
  t ^ n • Complex.ofReal (higherOrderKernel m t)

/-- Every complex moment integrand is infinitely differentiable. -/
theorem higherOrderKernelComplexMomentIntegrand_contDiff
    (m n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞)
      (higherOrderKernelComplexMomentIntegrand m n) := by
  have hpow :
      ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t ^ n) :=
    (contDiff_id : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t)).pow n
  have hreal :
      ContDiff ℝ (⊤ : ℕ∞)
        (fun t : ℝ => Complex.ofReal (higherOrderKernel m t)) :=
    Complex.ofRealCLM.contDiff.comp (higherOrderKernel_contDiff m)
  change ContDiff ℝ (⊤ : ℕ∞)
    (fun t : ℝ =>
      t ^ n • Complex.ofReal (higherOrderKernel m t))
  exact hpow.smul hreal

/-- Every complex moment integrand is integrable by compact support. -/
theorem higherOrderKernelComplexMomentIntegrand_integrable
    (m n : ℕ) (hm : 2 ≤ m) :
    MeasureTheory.Integrable
      (higherOrderKernelComplexMomentIntegrand m n) := by
  have hsupp :
      HasCompactSupport
        (fun t : ℝ => Complex.ofReal (higherOrderKernel m t)) :=
    (higherOrderKernel_hasCompactSupport m hm).comp_left
      (g := Complex.ofReal) (by simp)
  have hcompact :
      HasCompactSupport
        (higherOrderKernelComplexMomentIntegrand m n) := by
    change HasCompactSupport
      (fun t : ℝ =>
        t ^ n • Complex.ofReal (higherOrderKernel m t))
    exact HasCompactSupport.smul_left (R := ℝ) (M := ℂ)
      (f := fun t : ℝ => t ^ n) hsupp
  exact (higherOrderKernelComplexMomentIntegrand_contDiff m n).continuous.integrable_of_hasCompactSupport
    hcompact

/-- Every iterated derivative of the Fourier transform is the Fourier
transform of the corresponding polynomially weighted kernel. -/
theorem higherOrderKernelFourier_iteratedDeriv
    (m : ℕ) (hm : 2 ≤ m) (n : ℕ) :
    iteratedDeriv n (higherOrderKernelFourier m hm) =
      𝓕 (fun t : ℝ =>
        (-2 * Real.pi * Complex.I * t) ^ n •
          Complex.ofReal (higherOrderKernel m t)) := by
  change iteratedDeriv n
    (𝓕 (fun t : ℝ => Complex.ofReal (higherOrderKernel m t))) = _
  exact Real.iteratedDeriv_fourier
    (f := fun t : ℝ => Complex.ofReal (higherOrderKernel m t))
    (N := ⊤)
    (fun r hr =>
      higherOrderKernelComplexMomentIntegrand_integrable m r hm)
    le_top

/-- The general real moment integrand of the higher-order kernel. -/
noncomputable def higherOrderKernelRealMomentIntegrand
    (m n : ℕ) (t : ℝ) : ℝ :=
  t ^ n * higherOrderKernel m t

/-- Every real moment integrand is infinitely differentiable. -/
theorem higherOrderKernelRealMomentIntegrand_contDiff
    (m n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞)
      (higherOrderKernelRealMomentIntegrand m n) := by
  have hpow :
      ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t ^ n) :=
    (contDiff_id : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t)).pow n
  change ContDiff ℝ (⊤ : ℕ∞)
    (fun t : ℝ => t ^ n * higherOrderKernel m t)
  exact hpow.mul (higherOrderKernel_contDiff m)

/-- Every real moment integrand is integrable by compact support. -/
theorem higherOrderKernelRealMomentIntegrand_integrable
    (m n : ℕ) (hm : 2 ≤ m) :
    MeasureTheory.Integrable (higherOrderKernelRealMomentIntegrand m n) :=
  (higherOrderKernelRealMomentIntegrand_contDiff m n).continuous.integrable_of_hasCompactSupport
    ((higherOrderKernel_hasCompactSupport m hm).mul_left)

/-- The n-th real moment of the complete higher-order kernel. -/
noncomputable def higherOrderKernelRealMoment (m n : ℕ) : ℝ :=
  ∫ t : ℝ, higherOrderKernelRealMomentIntegrand m n t

/-- The even real moments are the moments already computed exactly. -/
theorem higherOrderKernelRealMoment_even (m r : ℕ) :
    higherOrderKernelRealMoment m (2 * r) =
      higherOrderKernelEvenMoment m r := by
  rfl

/-- Every odd real moment vanishes because the kernel is even. -/
theorem higherOrderKernelRealMoment_odd
    (m r : ℕ) (hm : 2 ≤ m) :
    higherOrderKernelRealMoment m (2 * r + 1) = 0 := by
  let f : ℝ → ℝ :=
    higherOrderKernelRealMomentIntegrand m (2 * r + 1)
  have hpow (t : ℝ) :
      (-t) ^ (2 * r + 1) = -(t ^ (2 * r + 1)) := by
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
    simp [f, higherOrderKernelRealMomentIntegrand, hpow,
      higherOrderKernel_even]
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
  simpa [f, higherOrderKernelRealMoment,
    higherOrderKernelRealMomentIntegrand] using hzero

/-- Fourier derivatives at zero are the scalar Fourier constant times
the corresponding real moments. -/
theorem higherOrderKernelFourier_iteratedDeriv_zero
    (m : ℕ) (hm : 2 ≤ m) (n : ℕ) :
    iteratedDeriv n (higherOrderKernelFourier m hm) 0 =
      ∫ t : ℝ,
        (-2 * Real.pi * Complex.I * t) ^ n •
          Complex.ofReal (higherOrderKernel m t) := by
  rw [higherOrderKernelFourier_iteratedDeriv m hm n]
  rw [Real.fourier_eq]
  simp

/-- The n-th Fourier derivative at zero is explicitly determined by
the n-th real moment. -/
theorem higherOrderKernelFourier_iteratedDeriv_zero_formula
    (m : ℕ) (hm : 2 ≤ m) (n : ℕ) :
    iteratedDeriv n (higherOrderKernelFourier m hm) 0 =
      (-2 * Real.pi * Complex.I) ^ n *
        Complex.ofReal (higherOrderKernelRealMoment m n) := by
  rw [higherOrderKernelFourier_iteratedDeriv_zero m hm n]
  have hpoint (t : ℝ) :
      (-2 * Real.pi * Complex.I * t) ^ n •
          Complex.ofReal (higherOrderKernel m t) =
        (-2 * Real.pi * Complex.I) ^ n *
          Complex.ofReal (higherOrderKernelRealMomentIntegrand m n t) := by
    simp only [higherOrderKernelRealMomentIntegrand, smul_eq_mul,
      Complex.ofReal_mul, mul_pow, Complex.ofReal_pow]
    ring
  calc
    (∫ t : ℝ,
      (-2 * Real.pi * Complex.I * t) ^ n •
        Complex.ofReal (higherOrderKernel m t)) =
      ∫ t : ℝ,
        (-2 * Real.pi * Complex.I) ^ n *
          Complex.ofReal (higherOrderKernelRealMomentIntegrand m n t) := by
            apply MeasureTheory.integral_congr_ae
            exact Filter.Eventually.of_forall hpoint
    _ = (-2 * Real.pi * Complex.I) ^ n *
          ∫ t : ℝ,
            Complex.ofReal (higherOrderKernelRealMomentIntegrand m n t) := by
              rw [MeasureTheory.integral_const_mul]
    _ = (-2 * Real.pi * Complex.I) ^ n *
          Complex.ofReal (higherOrderKernelRealMoment m n) := by
            rw [integral_complex_ofReal, higherOrderKernelRealMoment]

/-- The higher-order Fourier transform is infinitely differentiable. -/
theorem higherOrderKernelFourier_contDiff
    (m : ℕ) (hm : 2 ≤ m) :
    ContDiff ℝ (⊤ : ℕ∞) (higherOrderKernelFourier m hm) := by
  let F : 𝓢(ℝ, ℂ) := 𝓕 (higherOrderKernelSchwartz m hm)
  have heq :
      higherOrderKernelFourier m hm = fun ξ : ℝ => F ξ := by
    funext ξ
    exact higherOrderKernelFourier_eq_schwartz m hm ξ
  rw [heq]
  exact F.smooth ⊤

/-- The Fourier transform takes the value one at zero. -/
theorem higherOrderKernelFourier_at_zero
    (m : ℕ) (hm : 2 ≤ m) :
    higherOrderKernelFourier m hm 0 = 1 := by
  have hmass : higherOrderKernelRealMoment m 0 = 1 := by
    rw [show (0 : ℕ) = 2 * 0 by norm_num,
      higherOrderKernelRealMoment_even, higherOrderKernel_mass m hm]
  have h := higherOrderKernelFourier_iteratedDeriv_zero_formula m hm 0
  simpa only [iteratedDeriv_zero, pow_zero, one_mul,
    hmass, Complex.ofReal_one] using h

/-- All odd-order derivatives of the higher-order Fourier transform
vanish at zero. -/
theorem higherOrderKernelFourier_odd_jets_zero
    (m r : ℕ) (hm : 2 ≤ m) :
    iteratedDeriv (2 * r + 1) (higherOrderKernelFourier m hm) 0 = 0 := by
  rw [higherOrderKernelFourier_iteratedDeriv_zero_formula,
    higherOrderKernelRealMoment_odd m r hm]
  simp

/-- Every positive even-order derivative below order 2m vanishes at zero. -/
theorem higherOrderKernelFourier_even_jets_zero
    (m r : ℕ) (hm : 2 ≤ m) (hr₀ : 0 < r) (hr : r < m) :
    iteratedDeriv (2 * r) (higherOrderKernelFourier m hm) 0 = 0 := by
  rw [higherOrderKernelFourier_iteratedDeriv_zero_formula,
    higherOrderKernelRealMoment_even,
    higherOrderKernel_lowerMoment_cancel m r hm hr₀ hr]
  simp

/-- The Fourier transform of the real even kernel is even. -/
theorem higherOrderKernelFourier_even
    (m : ℕ) (hm : 2 ≤ m) (ξ : ℝ) :
    higherOrderKernelFourier m hm (-ξ) =
      higherOrderKernelFourier m hm ξ := by
  change
    𝓕 (fun t : ℝ => Complex.ofReal (higherOrderKernel m t)) (-ξ) =
      𝓕 (fun t : ℝ => Complex.ofReal (higherOrderKernel m t)) ξ
  rw [Real.fourier_real_eq_integral_exp_smul,
    Real.fourier_real_eq_integral_exp_smul]
  let f : ℝ → ℂ := fun t =>
    Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) *
      Complex.ofReal (higherOrderKernel m t)
  have hchange :
      (∫ t : ℝ, f (-t)) = ∫ t : ℝ, f t := by
    simpa [f] using
      (MeasureTheory.Measure.integral_comp_inv_mul_left f (-1 : ℝ))
  calc
    (∫ t : ℝ,
      Complex.exp (↑(-2 * Real.pi * t * (-ξ)) * Complex.I) •
        Complex.ofReal (higherOrderKernel m t)) =
      ∫ t : ℝ, f (-t) := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards with t
        simp [f, smul_eq_mul, higherOrderKernel_even]
    _ = ∫ t : ℝ, f t := hchange
    _ = ∫ t : ℝ,
        Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) •
          Complex.ofReal (higherOrderKernel m t) := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards with t
        simp [f, smul_eq_mul]

/-- Every nonconstant Fourier jet below degree 2m vanishes at zero. -/
theorem higherOrderKernelFourier_lower_jet_zero
    (m : ℕ) (hm : 2 ≤ m) (k : ℕ)
    (hk₀ : k ≠ 0) (hk : k < 2 * m) :
    iteratedDeriv k (higherOrderKernelFourier m hm) 0 = 0 := by
  rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hkeq : k = 2 * r := by omega
    have hr₀ : 0 < r := by omega
    have hrlt : r < m := by omega
    rw [hkeq]
    exact higherOrderKernelFourier_even_jets_zero m r hm hr₀ hrlt
  · have hkeq : k = 2 * r + 1 := by omega
    rw [hkeq]
    exact higherOrderKernelFourier_odd_jets_zero m r hm

/-- The Taylor polynomial of degree 2m-1 at the origin is the constant
one, by the exact cancellation of all lower nonconstant moments. -/
theorem higherOrderKernelFourier_taylorPolynomial
    (m : ℕ) (hm : 2 ≤ m) (x : ℝ) :
    taylorWithinEval (higherOrderKernelFourier m hm) (2 * m - 1)
      (Set.Icc (0 : ℝ) 1) 0 x = 1 := by
  have hs : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) :=
    uniqueDiffOn_Icc (by norm_num)
  have hwithin (k : ℕ) :
      iteratedDerivWithin k (higherOrderKernelFourier m hm)
          (Set.Icc (0 : ℝ) 1) 0 =
        iteratedDeriv k (higherOrderKernelFourier m hm) 0 :=
    iteratedDerivWithin_eq_iteratedDeriv hs
      ((higherOrderKernelFourier_contDiff m hm).of_le (by simp)).contDiffAt
      (by simp)
  have hjet :
      ∀ k ∈ Finset.range (2 * m), k ≠ 0 →
        iteratedDeriv k (higherOrderKernelFourier m hm) 0 = 0 := by
    intro k hk hk₀
    exact higherOrderKernelFourier_lower_jet_zero m hm k hk₀
      (Finset.mem_range.mp hk)
  have horder : 2 * m - 1 + 1 = 2 * m := by omega
  rw [taylor_within_apply, horder]
  simp_rw [hwithin]
  rw [Finset.sum_eq_single 0]
  · simp [higherOrderKernelFourier_at_zero m hm]
  · intro k hk hk₀
    simp [hjet k hk hk₀]
  · intro hnot
    exfalso
    apply hnot
    simp
    omega

/-- On the unit interval the order-2m Fourier expansion has a uniform
remainder bounded by a constant times x^(2m). -/
theorem higherOrderKernelFourier_taylor_remainder_bound
    (m : ℕ) (hm : 2 ≤ m) :
    ∃ C : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ‖higherOrderKernelFourier m hm x - 1‖ ≤ C * x ^ (2 * m) := by
  have hcont :
      ContDiffOn ℝ ((2 * m - 1) + 1 : ℕ)
        (higherOrderKernelFourier m hm) (Set.Icc (0 : ℝ) 1) :=
    ((higherOrderKernelFourier_contDiff m hm).of_le (by simp)).contDiffOn
  obtain ⟨C, hC⟩ :=
    exists_taylor_mean_remainder_bound (n := 2 * m - 1) hcont
  refine ⟨C, fun x hx => ?_⟩
  have hBound :
      ‖higherOrderKernelFourier m hm x -
        taylorWithinEval (higherOrderKernelFourier m hm) (2 * m - 1)
          (Set.Icc (0 : ℝ) 1) 0 x‖ ≤ C * x ^ (2 * m) := by
    simpa [sub_zero, show 2 * m - 1 + 1 = 2 * m by omega] using hC x hx
  rw [higherOrderKernelFourier_taylorPolynomial m hm] at hBound
  simpa using hBound

/-- Since the kernel is even, the order-2m small-frequency estimate holds
for both signs of the real frequency. -/
theorem higherOrderKernelFourier_taylor_small_frequency
    (m : ℕ) (hm : 2 ≤ m) :
    ∃ C : ℝ, ∀ ξ : ℝ, |ξ| ≤ 1 →
      ‖higherOrderKernelFourier m hm ξ - 1‖ ≤ C * |ξ| ^ (2 * m) := by
  obtain ⟨C, hC⟩ :=
    higherOrderKernelFourier_taylor_remainder_bound m hm
  refine ⟨C, fun ξ hξ => ?_⟩
  have hmem : |ξ| ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨abs_nonneg ξ, hξ⟩
  have hF :
      higherOrderKernelFourier m hm ξ =
        higherOrderKernelFourier m hm |ξ| := by
    by_cases h : 0 ≤ ξ
    · rw [abs_of_nonneg h]
    · have hneg : ξ < 0 := lt_of_not_ge h
      rw [abs_of_neg hneg]
      exact (higherOrderKernelFourier_even m hm ξ).symm
  calc
    ‖higherOrderKernelFourier m hm ξ - 1‖ =
      ‖higherOrderKernelFourier m hm |ξ| - 1‖ := by rw [hF]
    _ ≤ C * |ξ| ^ (2 * m) := hC |ξ| hmem



/-! ### Periodization and uniform Poisson tails for the actual higher-order kernel -/

/-- The additive character is multiplicative in its real frequency. -/
theorem higherOrderKernelCharacter_add (β γ t : ℝ) :
    higherOrderKernelCharacter β t *
      higherOrderKernelCharacter γ t =
    higherOrderKernelCharacter (β + γ) t := by
  simp only [higherOrderKernelCharacter]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Multiplication by a fixed complex factor commutes with combining
two additive characters into their sum frequency. -/
theorem higherOrderKernelCharacter_mul_factor_mul
    (β γ t : ℝ) (c : ℂ) :
    higherOrderKernelCharacter β t * c *
        higherOrderKernelCharacter γ t =
      higherOrderKernelCharacter (β + γ) t * c := by
  calc
    higherOrderKernelCharacter β t * c *
        higherOrderKernelCharacter γ t =
        (higherOrderKernelCharacter β t *
          higherOrderKernelCharacter γ t) * c := by
            ac_rfl
    _ = higherOrderKernelCharacter (β + γ) t * c := by
          rw [higherOrderKernelCharacter_add]

/-- Adding an integer to the frequency leaves an integer sample unchanged. -/
theorem higherOrderKernelCharacter_int_periodic
    (β : ℝ) (z n : ℤ) :
    higherOrderKernelCharacter (β + (z : ℝ)) (n : ℝ) =
      higherOrderKernelCharacter β (n : ℝ) := by
  unfold higherOrderKernelCharacter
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

/-- The higher-order Poisson input is periodic in integer shifts of β
when sampled at integer arguments. -/
theorem higherOrderKernelPoissonInput_int_periodic
    (m : ℕ) (T β : ℝ) (z n : ℤ) :
    higherOrderKernelPoissonInput m T (β + (z : ℝ)) n =
      higherOrderKernelPoissonInput m T β n := by
  simp [higherOrderKernelPoissonInput,
    higherOrderKernelCharacter_int_periodic]

/-- The periodized Poisson series associated with the higher-order
signed kernel. -/
noncomputable def higherOrderKernelPoissonSeries
    (m : ℕ) (T β : ℝ) : ℂ :=
  ∑' n : ℤ, higherOrderKernelPoissonInput m T β n

/-- The higher-order periodized Poisson series is one-periodic. -/
theorem higherOrderKernelPoissonSeries_int_periodic
    (m : ℕ) (T β : ℝ) (z : ℤ) :
    higherOrderKernelPoissonSeries m T (β + (z : ℝ)) =
      higherOrderKernelPoissonSeries m T β := by
  simp only [higherOrderKernelPoissonSeries]
  apply tsum_congr
  intro n
  exact higherOrderKernelPoissonInput_int_periodic m T β z n

/-- Every real dilation of the higher-order kernel remains even. -/
theorem higherOrderKernelScale_even
    (m : ℕ) (T t : ℝ) :
    higherOrderKernelScale m T (-t) =
      higherOrderKernelScale m T t := by
  by_cases hT : T = 0
  · simp [higherOrderKernelScale, hT]
  · change T⁻¹ * higherOrderKernel m ((-t) / T) =
      T⁻¹ * higherOrderKernel m (t / T)
    apply congrArg (fun x : ℝ => T⁻¹ * x)
    rw [neg_div]
    exact higherOrderKernel_even m (t / T)

/-- Reversing the frequency is equivalent to reversing the real sample. -/
theorem higherOrderKernelPoissonInput_neg
    (m : ℕ) (T β t : ℝ) :
    higherOrderKernelPoissonInput m T (-β) t =
      higherOrderKernelPoissonInput m T β (-t) := by
  simp only [higherOrderKernelPoissonInput, higherOrderKernelCharacter]
  congr 1
  · congr 1
    push_cast
    ring
  · exact (congrArg Complex.ofReal
      (higherOrderKernelScale_even m T t)).symm

/-- The periodized higher-order Poisson series is even in its frequency. -/
theorem higherOrderKernelPoissonSeries_even
    (m : ℕ) (T β : ℝ) :
    higherOrderKernelPoissonSeries m T (-β) =
      higherOrderKernelPoissonSeries m T β := by
  unfold higherOrderKernelPoissonSeries
  calc
    (∑' n : ℤ, higherOrderKernelPoissonInput m T (-β) (n : ℝ)) =
        ∑' n : ℤ, higherOrderKernelPoissonInput m T β ((-n : ℤ) : ℝ) := by
          apply tsum_congr
          intro n
          simpa only [Int.cast_neg] using
            higherOrderKernelPoissonInput_neg m T β (n : ℝ)
    _ = ∑' n : ℤ, higherOrderKernelPoissonInput m T β (n : ℝ) := by
          simpa using
            (tsum_comp_neg (fun n : ℤ =>
              higherOrderKernelPoissonInput m T β (n : ℝ)))

/-- The noncentral Fourier frequencies of the actual higher-order
kernel have arbitrary polynomial decay. -/
theorem higherOrderKernelFourier_off_center_decay
    (m : ℕ) (hm : 2 ≤ m) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T β : ℝ), 1 ≤ T → |β| ≤ 1 / 2 →
        ∀ k : ℤ, k ≠ 0 →
          ‖higherOrderKernelFourier m hm
              (T * ((k : ℝ) - β))‖ ≤
            C / (T * |(k : ℝ)| / 2) ^ m := by
  obtain ⟨C, hC, hdecay⟩ :=
    higherOrderKernel_fourier_rapid_decay m hm m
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
  have hpow : (T * |(k : ℝ)| / 2) ^ m ≤ |x| ^ m :=
    pow_le_pow_left₀ (le_of_lt hdenpos) hxlower m
  have hraw : |x| ^ m *
      ‖higherOrderKernelFourier m hm x‖ ≤ C := by
    simpa [x] using hdecay x
  have hbound :
      ‖higherOrderKernelFourier m hm x‖ ≤ C / |x| ^ m :=
    (le_div_iff₀ (pow_pos hxpos m)).2 (by simpa [mul_comm] using hraw)
  have hcompare :
      C / |x| ^ m ≤ C / (T * |(k : ℝ)| / 2) ^ m :=
    div_le_div_of_nonneg_left (le_of_lt hC)
      (pow_pos hdenpos m) hpow
  simpa [x] using le_trans hbound hcompare

/-- The noncentral higher-order Fourier frequencies are absolutely summable. -/
theorem higherOrderKernelFourier_off_center_summable
    (m : ℕ) (hm : 2 ≤ m) (T β : ℝ)
    (hT : 1 ≤ T) (hβ : |β| ≤ 1 / 2) :
    Summable (fun k : ℤ =>
      if k = 0 then 0 else
        ‖higherOrderKernelFourier m hm
          (T * ((k : ℝ) - β))‖) := by
  obtain ⟨C, hC, hbound⟩ :=
    higherOrderKernelFourier_off_center_decay m hm
  have hmR : (1 : ℝ) < (m : ℝ) := by
    exact_mod_cast (show 1 < m by omega)
  have hTpos : 0 < T := by linarith
  have hmajor : Summable (fun k : ℤ =>
      C * (2 / T) ^ m * |(k : ℝ)| ^ (-(m : ℝ))) :=
    (Real.summable_abs_int_rpow hmR).mul_left _
  refine Summable.of_nonneg_of_le
    (f := fun k : ℤ =>
      C * (2 / T) ^ m * |(k : ℝ)| ^ (-(m : ℝ)))
    (g := fun k : ℤ =>
      if k = 0 then 0 else
        ‖higherOrderKernelFourier m hm
          (T * ((k : ℝ) - β))‖) ?_ ?_ hmajor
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
          _ = (T * |(k : ℝ)| / 2) ^ m * (2 / T) ^ m := by
            rw [mul_pow]
      simpa only [if_neg hk] using
        (hbound T β hT hβ k hk).trans_eq hfactor

/-- A uniform constant bounds the total absolute mass of all
noncentral higher-order Fourier frequencies for T ≥ 1. -/
theorem higherOrderKernelFourier_off_center_tsum_uniform_bound
    (m : ℕ) (hm : 2 ≤ m) :
    ∃ D : ℝ, 0 < D ∧
      ∀ (T β : ℝ), 1 ≤ T → |β| ≤ 1 / 2 →
        (∑' k : ℤ,
          if k = 0 then 0 else
            ‖higherOrderKernelFourier m hm
              (T * ((k : ℝ) - β))‖) ≤
          D * (2 / T) ^ m := by
  obtain ⟨C, hC, hpoint⟩ :=
    higherOrderKernelFourier_off_center_decay m hm
  have hmR : (1 : ℝ) < (m : ℝ) := by
    exact_mod_cast (show 1 < m by omega)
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
        ‖higherOrderKernelFourier m hm
          (T * ((k : ℝ) - β))‖) :=
    higherOrderKernelFourier_off_center_summable m hm T β hT hβ
  have hpointwise : ∀ k : ℤ,
      (if k = 0 then 0 else
        ‖higherOrderKernelFourier m hm
          (T * ((k : ℝ) - β))‖) ≤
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
          _ = (T * |(k : ℝ)| / 2) ^ m * (2 / T) ^ m := by
            rw [mul_pow]
      simpa only [if_neg hk] using
        (hpoint T β hT hβ k hk).trans_eq hfactor
  have hsum_le : (∑' k : ℤ,
      if k = 0 then 0 else
        ‖higherOrderKernelFourier m hm
          (T * ((k : ℝ) - β))‖) ≤
      ∑' k : ℤ, C * (2 / T) ^ m * |(k : ℝ)| ^ (-(m : ℝ)) :=
    hsum.tsum_le_tsum hpointwise hmajor
  have hsum_factor :
      (∑' k : ℤ,
        C * (2 / T) ^ m * |(k : ℝ)| ^ (-(m : ℝ))) =
        C * (2 / T) ^ m * S := by
    dsimp [S]
    simpa [mul_assoc] using
      hseries.tsum_mul_left (C * (2 / T) ^ m)
  calc
    (∑' k : ℤ,
      if k = 0 then 0 else
        ‖higherOrderKernelFourier m hm
          (T * ((k : ℝ) - β))‖)
        ≤ ∑' k : ℤ,
          C * (2 / T) ^ m * |(k : ℝ)| ^ (-(m : ℝ)) :=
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

/-- Exact Poisson summation with the central integer Fourier frequency
separated from the absolutely summable noncentral tail. -/
theorem higherOrderKernel_poisson_central_frequency_bound
    (m : ℕ) (hm : 2 ≤ m) (T β : ℝ)
    (hT : 1 ≤ T) (hβ : |β| ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧
      ‖higherOrderKernelPoissonSeries m T β -
        higherOrderKernelFourier m hm (T * |β|)‖ ≤ C / T ^ m := by
  have hTpos : 0 < T := by linarith
  obtain ⟨D, hD, hD_bound⟩ :=
    higherOrderKernelFourier_off_center_tsum_uniform_bound m hm
  let F : ℤ → ℂ := fun k =>
    higherOrderKernelFourier m hm (T * ((k : ℝ) - β))
  let central : ℤ → ℂ := fun k => if k = 0 then F k else 0
  let tail : ℤ → ℂ := fun k => if k = 0 then 0 else F k
  have hcentral : HasSum central (F 0) := by
    refine hasSum_single (α := ℂ) (0 : ℤ) ?_
    intro k hk
    simp [central, hk]
  have htail_norm : Summable (fun k : ℤ => ‖tail k‖) := by
    exact (higherOrderKernelFourier_off_center_summable
      m hm T β hT hβ).congr fun k => by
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
      _ = F 0 + ∑' k : ℤ, tail k := by rw [hcentral.tsum_eq]
  have hpoisson_sum :
      higherOrderKernelPoissonSeries m T β =
        F 0 + ∑' k : ℤ, tail k := by
    change (∑' n : ℤ, higherOrderKernelPoissonInput m T β n) =
      F 0 + ∑' k : ℤ, tail k
    rw [higherOrderKernel_poisson_exact m hm T β hTpos]
    exact hfourier_sum
  have hcentral_frequency :
      F 0 = higherOrderKernelFourier m hm (T * |β|) := by
    dsimp [F]
    have harg : T * (((0 : ℤ) : ℝ) - β) = -(T * β) := by ring
    rw [harg]
    by_cases hβ_nonneg : 0 ≤ β
    · rw [abs_of_nonneg hβ_nonneg]
      exact higherOrderKernelFourier_even m hm (T * β)
    · have hβ_neg : β < 0 := lt_of_not_ge hβ_nonneg
      rw [abs_of_neg hβ_neg]
      exact congrArg (higherOrderKernelFourier m hm) (by ring)
  have herror :
      ‖higherOrderKernelPoissonSeries m T β - F 0‖ ≤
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
              ‖higherOrderKernelFourier m hm
                (T * ((k : ℝ) - β))‖) := by
            apply tsum_congr
            intro k
            by_cases hk : k = 0 <;> simp [tail, F, hk]
      _ ≤ D * (2 / T) ^ m := hD_bound T β hT hβ
  refine ⟨D * 2 ^ m, by positivity, ?_⟩
  calc
    ‖higherOrderKernelPoissonSeries m T β -
        higherOrderKernelFourier m hm (T * |β|)‖ =
      ‖higherOrderKernelPoissonSeries m T β - F 0‖ := by
        rw [hcentral_frequency]
    _ ≤ D * (2 / T) ^ m := herror
    _ = D * 2 ^ m / T ^ m := by
      rw [div_pow]
      ring

/-- A single constant controls the central Poisson aliasing error
for every scale T ≥ 1 and every centered frequency |β| ≤ 1/2. -/
theorem higherOrderKernel_poisson_central_frequency_bound_uniform
    (m : ℕ) (hm : 2 ≤ m) :
    ∃ D : ℝ, 0 < D ∧
      ∀ (T β : ℝ), 1 ≤ T → |β| ≤ 1 / 2 →
        ‖higherOrderKernelPoissonSeries m T β -
          higherOrderKernelFourier m hm (T * |β|)‖ ≤ D / T ^ m := by
  obtain ⟨D, hD, hD_bound⟩ :=
    higherOrderKernelFourier_off_center_tsum_uniform_bound m hm
  refine ⟨D * 2 ^ m, by positivity, fun T β hT hβ => ?_⟩
  have hTpos : 0 < T := by linarith
  let F : ℤ → ℂ := fun k =>
    higherOrderKernelFourier m hm (T * ((k : ℝ) - β))
  let central : ℤ → ℂ := fun k => if k = 0 then F k else 0
  let tail : ℤ → ℂ := fun k => if k = 0 then 0 else F k
  have hcentral : HasSum central (F 0) := by
    refine hasSum_single (α := ℂ) (0 : ℤ) ?_
    intro k hk
    simp [central, hk]
  have htail_norm : Summable (fun k : ℤ => ‖tail k‖) := by
    exact (higherOrderKernelFourier_off_center_summable
      m hm T β hT hβ).congr fun k => by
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
      _ = F 0 + ∑' k : ℤ, tail k := by rw [hcentral.tsum_eq]
  have hpoisson_sum :
      higherOrderKernelPoissonSeries m T β =
        F 0 + ∑' k : ℤ, tail k := by
    change (∑' n : ℤ, higherOrderKernelPoissonInput m T β n) =
      F 0 + ∑' k : ℤ, tail k
    rw [higherOrderKernel_poisson_exact m hm T β hTpos]
    exact hfourier_sum
  have hcentral_frequency :
      F 0 = higherOrderKernelFourier m hm (T * |β|) := by
    dsimp [F]
    have harg : T * (((0 : ℤ) : ℝ) - β) = -(T * β) := by ring
    rw [harg]
    by_cases hβ_nonneg : 0 ≤ β
    · rw [abs_of_nonneg hβ_nonneg]
      exact higherOrderKernelFourier_even m hm (T * β)
    · have hβ_neg : β < 0 := lt_of_not_ge hβ_nonneg
      rw [abs_of_neg hβ_neg]
      exact congrArg (higherOrderKernelFourier m hm) (by ring)
  have herror :
      ‖higherOrderKernelPoissonSeries m T β - F 0‖ ≤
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
              ‖higherOrderKernelFourier m hm
                (T * ((k : ℝ) - β))‖) := by
            apply tsum_congr
            intro k
            by_cases hk : k = 0 <;> simp [tail, F, hk]
      _ ≤ D * (2 / T) ^ m := hD_bound T β hT hβ
  calc
    ‖higherOrderKernelPoissonSeries m T β -
        higherOrderKernelFourier m hm (T * |β|)‖ =
      ‖higherOrderKernelPoissonSeries m T β - F 0‖ := by
        rw [hcentral_frequency]
    _ ≤ D * (2 / T) ^ m := herror
    _ = D * 2 ^ m / T ^ m := by
      rw [div_pow]
      ring

/-- A uniform central Poisson estimate after reducing β modulo integers. -/
theorem higherOrderKernel_poisson_central_frequency_bound_periodic_uniform
    (m : ℕ) (hm : 2 ≤ m) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T β : ℝ), 1 ≤ T →
        ‖higherOrderKernelPoissonSeries m T β -
          higherOrderKernelFourier m hm
            (T * |β - (round β : ℝ)|)‖ ≤ C / T ^ m := by
  obtain ⟨C, hC, hcentral⟩ :=
    higherOrderKernel_poisson_central_frequency_bound_uniform m hm
  refine ⟨C, hC, fun T β hT => ?_⟩
  let β₀ : ℝ := β - (round β : ℝ)
  have hβ₀ : |β₀| ≤ 1 / 2 := by
    simpa [β₀] using
      Goldbach.Notes.Note0001.g4_abs_sub_round_le_half β
  have hperiod :
      higherOrderKernelPoissonSeries m T β =
        higherOrderKernelPoissonSeries m T β₀ := by
    have h := higherOrderKernelPoissonSeries_int_periodic m T β₀ (round β)
    have hβ : β₀ + (round β : ℝ) = β := by
      dsimp [β₀]
      ring
    rw [← hβ]
    exact h
  rw [hperiod]
  simpa [β₀] using hcentral T β₀ hT hβ₀

/-- The Poisson approximation is uniform after reducing β modulo integers. -/
theorem higherOrderKernel_poisson_central_frequency_bound_periodic
    (m : ℕ) (hm : 2 ≤ m) (T β : ℝ) (hT : 1 ≤ T) :
    ∃ C : ℝ, 0 < C ∧
      ‖higherOrderKernelPoissonSeries m T β -
        higherOrderKernelFourier m hm
          (T * |β - (round β : ℝ)|)‖ ≤ C / T ^ m := by
  let β₀ : ℝ := β - (round β : ℝ)
  have hβ₀ : |β₀| ≤ 1 / 2 := by
    simpa [β₀] using
      Goldbach.Notes.Note0001.g4_abs_sub_round_le_half β
  have hperiod :
      higherOrderKernelPoissonSeries m T β =
        higherOrderKernelPoissonSeries m T β₀ := by
    have h := higherOrderKernelPoissonSeries_int_periodic m T β₀ (round β)
    have hβ : β₀ + (round β : ℝ) = β := by
      dsimp [β₀]
      ring
    rw [← hβ]
    exact h
  obtain ⟨C, hC, hbound⟩ :=
    higherOrderKernel_poisson_central_frequency_bound m hm T β₀ hT hβ₀
  refine ⟨C, hC, ?_⟩
  rw [hperiod]
  simpa [β₀] using hbound

/-- A uniform rapid-decay bound for the complete periodized higher-order
Poisson series away from the nearest integer frequency. -/
theorem higherOrderKernel_poisson_series_rapid_decay_uniform
    (m : ℕ) (hm : 2 ≤ m) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T β L : ℝ), 1 ≤ T → 0 < L → L ≤ T →
        L ≤ T * |β - (round β : ℝ)| →
        ‖higherOrderKernelPoissonSeries m T β‖ ≤ C / L ^ m := by
  obtain ⟨Ctail, hCtail, htail⟩ :=
    higherOrderKernel_poisson_central_frequency_bound_periodic_uniform m hm
  obtain ⟨Cdecay, hCdecay, hdecay⟩ :=
    higherOrderKernel_fourier_rapid_decay m hm m
  refine ⟨Ctail + Cdecay, add_pos hCtail hCdecay,
    fun T β L hT hL hLT hfreq => ?_⟩
  let x : ℝ := T * |β - (round β : ℝ)|
  have hxpos : 0 < x := by
    dsimp [x]
    exact lt_of_lt_of_le hL hfreq
  have hraw :
      |x| ^ m * ‖higherOrderKernelFourier m hm x‖ ≤ Cdecay := by
    simpa [x] using hdecay (T * |β - (round β : ℝ)|)
  have hfourier :
      ‖higherOrderKernelFourier m hm x‖ ≤ Cdecay / L ^ m := by
    have hbound :
        ‖higherOrderKernelFourier m hm x‖ ≤ Cdecay / x ^ m :=
      (le_div_iff₀ (pow_pos hxpos m)).2
        (by simpa [abs_of_pos hxpos, mul_comm] using hraw)
    have hpow : L ^ m ≤ x ^ m :=
      pow_le_pow_left₀ (le_of_lt hL) hfreq m
    exact le_trans hbound
      (div_le_div_of_nonneg_left (le_of_lt hCdecay)
        (pow_pos hL m) hpow)
  have htailT :
      ‖higherOrderKernelPoissonSeries m T β -
        higherOrderKernelFourier
          m hm (T * |β - (round β : ℝ)|)‖ ≤
        Ctail / T ^ m := by
    simpa [higherOrderKernelPoissonSeries] using htail T β hT
  have htail' :
      ‖higherOrderKernelPoissonSeries m T β -
        higherOrderKernelFourier m hm x‖ ≤ Ctail / L ^ m := by
    have hpow : L ^ m ≤ T ^ m :=
      pow_le_pow_left₀ (le_of_lt hL) hLT m
    have hscaled := le_trans htailT
      (div_le_div_of_nonneg_left (le_of_lt hCtail)
        (pow_pos hL m) hpow)
    simpa [x] using hscaled
  calc
    ‖higherOrderKernelPoissonSeries m T β‖ ≤
        ‖higherOrderKernelPoissonSeries m T β -
            higherOrderKernelFourier m hm x‖ +
          ‖higherOrderKernelFourier m hm x‖ := by
            calc
              _ = ‖(higherOrderKernelPoissonSeries m T β -
                    higherOrderKernelFourier m hm x) +
                    higherOrderKernelFourier m hm x‖ := by
                      congr 1
                      abel
              _ ≤ _ := norm_add_le _ _
    _ ≤ Ctail / L ^ m + Cdecay / L ^ m :=
      add_le_add htail' hfourier
    _ = (Ctail + Cdecay) / L ^ m := by rw [add_div]



/-! ### The arithmetic Fourier input and its finite Farey--Poisson expansion -/

/-- The integer samples of the modulated, scaled higher-order kernel
are summable, by Schwartz regularity. -/
theorem higherOrderKernelPoissonInput_int_summable
    (m : ℕ) (hm : 2 ≤ m) (T β : ℝ) (hT : 0 < T) :
    Summable (fun n : ℤ =>
      higherOrderKernelPoissonInput m T β (n : ℝ)) := by
  let f := higherOrderKernelPoissonSchwartz m hm T β hT
  have hdecay :
      (f : ℝ → ℂ) =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) :=
    f.isBigO_cocompact_rpow (-2)
  have hs : Summable (fun n : ℤ => (f : ℝ → ℂ) n) :=
    summable_of_isBigO
      (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2))
      (hdecay.comp_tendsto Int.tendsto_coe_cofinite)
  simpa [f, higherOrderKernelPoissonSchwartz,
    higherOrderKernelPoissonInput] using hs

/-- The higher-order Ramanujan sum, represented by canonical
reduced-residue representatives 0 ≤ a < q. -/
noncomputable def higherOrderKernelRamanujanSum
    (q : ℕ) (n : ℤ) : ℂ :=
  ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
    higherOrderKernelCharacter ((a : ℝ) / (q : ℝ)) (n : ℝ)

/-- The arithmetic weight from Note 0002, using the normalized
higher-order signed kernel at each scale. -/
noncomputable def higherOrderKernelArithmeticWeight
    (m : ℕ) (η N : ℝ) (R : ℕ) (n : ℤ) : ℂ :=
  ∑ q ∈ Finset.Icc 1 R,
    higherOrderKernelRamanujanSum q n *
      Complex.ofReal
        (higherOrderKernelScale m
          (η * N * (q : ℝ) / (R : ℝ)) (n : ℝ))

/-- The Fourier-side summand of the arithmetic weight, with the
negative frequency matching the factor e(-αn). -/
noncomputable def higherOrderKernelArithmeticFourierInput
    (m : ℕ) (η N : ℝ) (R : ℕ) (α : ℝ) (n : ℤ) : ℂ :=
  higherOrderKernelArithmeticWeight m η N R n *
    higherOrderKernelCharacter (-α) (n : ℝ)

/-- The Poisson contribution of a reduced rational a/q. -/
noncomputable def higherOrderKernelFareyPoissonTerm
    (m : ℕ) (hm : 2 ≤ m) (η N R α : ℝ) (p : ℕ × ℕ) : ℂ :=
  higherOrderKernelPoissonSeries m
    (η * N * (p.2 : ℝ) / R)
    ((p.1 : ℝ) / (p.2 : ℝ) - α)

/-- The full finite Farey-side Poisson sum. Its index set is exactly
the reduced Farey-pair set used in Note 0001. -/
noncomputable def higherOrderKernelFareyPoissonSum
    (m : ℕ) (hm : 2 ≤ m) (R : ℕ) (η N α : ℝ) : ℂ :=
  ∑ p ∈ Goldbach.Notes.Note0001.g4FareyPairs R,
    higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α p

/-- The noncentral Farey set is the reduced Farey set with its selected
central fraction removed. -/
def higherOrderKernelFareyNoncentralPairs
    (R a₀ q₀ : ℕ) : Finset (ℕ × ℕ) :=
  (Goldbach.Notes.Note0001.g4FareyPairs R).filter
    (fun p => p ≠ (a₀, q₀))

/-- The sum of all noncentral higher-order Farey--Poisson terms. -/
noncomputable def higherOrderKernelFareyNoncentralPoissonSum
    (m : ℕ) (hm : 2 ≤ m) (R : ℕ) (η N α : ℝ)
    (a₀ q₀ : ℕ) : ℂ :=
  ∑ p ∈ higherOrderKernelFareyNoncentralPairs R a₀ q₀,
    higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α p

/-- Expanding the higher-order Ramanujan sums gives the finite
sum over all reduced denominator/residue pairs. -/
theorem higherOrderKernelArithmeticFourierInput_eq_reduced_residue_sum
    (m : ℕ) (η N α : ℝ) (R : ℕ) (n : ℤ) :
    higherOrderKernelArithmeticFourierInput m η N R α n =
      ∑ q ∈ Finset.Icc 1 R,
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          higherOrderKernelCharacter
              ((a : ℝ) / (q : ℝ) - α) (n : ℝ) *
            Complex.ofReal
              (higherOrderKernelScale m
                (η * N * (q : ℝ) / (R : ℝ)) (n : ℝ)) := by
  simp only [higherOrderKernelArithmeticFourierInput,
    higherOrderKernelArithmeticWeight, higherOrderKernelRamanujanSum]
  simp_rw [Finset.sum_mul]
  simp_rw [higherOrderKernelCharacter_mul_factor_mul]
  simp [sub_eq_add_neg]

/-- Every arithmetic scale at an allowed denominator is positive. -/
theorem higherOrderKernelArithmeticScale_pos
    {η N : ℝ} (hη : 0 < η) (hN : 0 < N)
    {R q : ℕ} (hq : q ∈ Finset.Icc 1 R) :
    0 < η * N * (q : ℝ) / (R : ℝ) := by
  have hq' := Finset.mem_Icc.mp hq
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast hq'.1
  have hRnat : 0 < R := lt_of_lt_of_le (by omega) hq'.2
  have hRpos : 0 < (R : ℝ) := by exact_mod_cast hRnat
  positivity

/-- A reduced denominator/residue pair belongs to the finite
Farey-pair set of Note 0001. -/
theorem higherOrderKernelFareyPairs_mem_of_reduced
    {R a q : ℕ}
    (hq : 0 < q) (ha : a < q)
    (hcop : Nat.Coprime a q) (hqR : q ≤ R) :
    (a, q) ∈ Goldbach.Notes.Note0001.g4FareyPairs R :=
  g4FareyPairs_mem_of_reduced hq ha hcop hqR

/-- Every denominator/residue index in the arithmetic expansion
is a member of the finite Farey-pair set. -/
theorem higherOrderKernelArithmeticResidue_mem_farey
    {R q a : ℕ}
    (hq : q ∈ Finset.Icc 1 R)
    (ha : a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q)) :
    (a, q) ∈ Goldbach.Notes.Note0001.g4FareyPairs R := by
  have hq' := Finset.mem_Icc.mp hq
  have ha' := Finset.mem_filter.mp ha
  exact higherOrderKernelFareyPairs_mem_of_reduced
    (by omega)
    (Finset.mem_range.mp ha'.1)
    ha'.2 hq'.2

/-- Reindex the finite denominator/residue sum by the canonical
reduced Farey-pair set. -/
theorem higherOrderKernelArithmeticFareyPoissonSum_eq
    (m : ℕ) (hm : 2 ≤ m) (η N α : ℝ) (R : ℕ) :
    (∑ q ∈ Finset.Icc 1 R,
      ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        ∑' n : ℤ,
          higherOrderKernelCharacter
              ((a : ℝ) / (q : ℝ) - α) (n : ℝ) *
            Complex.ofReal
              (higherOrderKernelScale m
                (η * N * (q : ℝ) / (R : ℝ)) (n : ℝ))) =
      higherOrderKernelFareyPoissonSum m hm R η N α := by
  classical
  rw [Finset.sum_sigma']
  refine Finset.sum_bij
    (fun x _ => (x.2, x.1)) ?_ ?_ ?_ ?_
  · intro x hx
    exact higherOrderKernelArithmeticResidue_mem_farey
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
    rfl

/-- The complete arithmetic Fourier input has the exact finite
Farey-side Poisson representation. -/
theorem higherOrderKernelArithmeticFourierInput_tsum_eq_fareyPoissonSum
    (m : ℕ) (hm : 2 ≤ m) {η N : ℝ}
    (hη : 0 < η) (hN : 0 < N)
    (R : ℕ) (α : ℝ) :
    (∑' n : ℤ,
      higherOrderKernelArithmeticFourierInput m η N R α n) =
      higherOrderKernelFareyPoissonSum m hm R η N α := by
  classical
  have hterm :
      ∀ q ∈ Finset.Icc 1 R,
        ∀ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          Summable (fun n : ℤ =>
            higherOrderKernelCharacter
                ((a : ℝ) / (q : ℝ) - α) (n : ℝ) *
              Complex.ofReal
                (higherOrderKernelScale m
                  (η * N * (q : ℝ) / (R : ℝ)) (n : ℝ))) := by
    intro q hq a ha
    have hT :
        0 < η * N * (q : ℝ) / (R : ℝ) :=
      higherOrderKernelArithmeticScale_pos hη hN hq
    simpa [higherOrderKernelPoissonInput,
      higherOrderKernelCharacter] using
      higherOrderKernelPoissonInput_int_summable
        m hm (η * N * (q : ℝ) / (R : ℝ))
        ((a : ℝ) / (q : ℝ) - α) hT
  have hsumResidues (q : ℕ) (hq : q ∈ Finset.Icc 1 R) :
      Summable (fun n : ℤ =>
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          higherOrderKernelCharacter
              ((a : ℝ) / (q : ℝ) - α) (n : ℝ) *
            Complex.ofReal
              (higherOrderKernelScale m
                (η * N * (q : ℝ) / (R : ℝ)) (n : ℝ))) := by
    have hfinite :
        ∀ s : Finset ℕ,
          (∀ a ∈ s,
            Summable (fun n : ℤ =>
              higherOrderKernelCharacter
                  ((a : ℝ) / (q : ℝ) - α) (n : ℝ) *
                Complex.ofReal
                  (higherOrderKernelScale m
                    (η * N * (q : ℝ) / (R : ℝ)) (n : ℝ)))) →
          Summable (fun n : ℤ =>
            ∑ a ∈ s,
              higherOrderKernelCharacter
                  ((a : ℝ) / (q : ℝ) - α) (n : ℝ) *
                Complex.ofReal
                  (higherOrderKernelScale m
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
        higherOrderKernelArithmeticFourierInput m η N R α n) =
      ∑' n : ℤ,
        ∑ q ∈ Finset.Icc 1 R,
          ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            higherOrderKernelCharacter
                ((a : ℝ) / (q : ℝ) - α) (n : ℝ) *
              Complex.ofReal
                (higherOrderKernelScale m
                  (η * N * (q : ℝ) / (R : ℝ)) (n : ℝ)) := by
        apply tsum_congr
        intro n
        exact higherOrderKernelArithmeticFourierInput_eq_reduced_residue_sum
          m η N α R n
    _ = ∑ q ∈ Finset.Icc 1 R,
          ∑' n : ℤ,
            ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
              higherOrderKernelCharacter
                  ((a : ℝ) / (q : ℝ) - α) (n : ℝ) *
                Complex.ofReal
                  (higherOrderKernelScale m
                    (η * N * (q : ℝ) / (R : ℝ)) (n : ℝ)) := by
        rw [Summable.tsum_finsetSum (by
          intro q hq
          exact hsumResidues q hq)]
    _ = ∑ q ∈ Finset.Icc 1 R,
          ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            ∑' n : ℤ,
              higherOrderKernelCharacter
                  ((a : ℝ) / (q : ℝ) - α) (n : ℝ) *
                Complex.ofReal
                  (higherOrderKernelScale m
                    (η * N * (q : ℝ) / (R : ℝ)) (n : ℝ)) := by
        apply Finset.sum_congr rfl
        intro q hq
        exact Summable.tsum_finsetSum (by
          intro a ha
          exact hterm q hq a ha)
    _ = higherOrderKernelFareyPoissonSum m hm R η N α :=
      higherOrderKernelArithmeticFareyPoissonSum_eq m hm η N α R

/-- The finite Farey sum splits into the selected central rational
and the sum over all remaining reduced fractions. -/
theorem higherOrderKernelFareyPoissonSum_eq_central_add_noncentral
    (m : ℕ) (hm : 2 ≤ m) (R : ℕ) (η N α : ℝ)
    (a₀ q₀ : ℕ)
    (hcenter :
      (a₀, q₀) ∈ Goldbach.Notes.Note0001.g4FareyPairs R) :
    higherOrderKernelFareyPoissonSum m hm R η N α =
      higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α
          (a₀, q₀) +
        higherOrderKernelFareyNoncentralPoissonSum
          m hm R η N α a₀ q₀ := by
  classical
  have hnon :
      higherOrderKernelFareyNoncentralPairs R a₀ q₀ =
        (Goldbach.Notes.Note0001.g4FareyPairs R).erase (a₀, q₀) := by
    ext p
    simp [higherOrderKernelFareyNoncentralPairs, and_comm]
  unfold higherOrderKernelFareyPoissonSum
    higherOrderKernelFareyNoncentralPoissonSum
  rw [hnon]
  calc
    (∑ p ∈ Goldbach.Notes.Note0001.g4FareyPairs R,
        higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α p) =
      (∑ p ∈ (Goldbach.Notes.Note0001.g4FareyPairs R).erase (a₀, q₀),
        higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α p) +
        higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α (a₀, q₀) := by
          exact (Finset.sum_erase_add
            (Goldbach.Notes.Note0001.g4FareyPairs R)
            (fun p =>
              higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α p)
            hcenter).symm
    _ = higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α
          (a₀, q₀) +
        (∑ p ∈ (Goldbach.Notes.Note0001.g4FareyPairs R).erase (a₀, q₀),
          higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α p) := by
          abel



/-! ### Uniform noncentral major-arc and minor-arc bounds -/

/-- One constant controls every noncentral higher-order Farey term
on a fixed major arc. -/
theorem higherOrderKernel_major_arc_noncentral_term_bound_uniform
    (m : ℕ) (hm : 2 ≤ m)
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
        ‖higherOrderKernelFareyPoissonTerm m hm η N R α (a, q)‖ ≤
          C / (((9 / 10 : ℝ) * (η * N / R ^ 2)) ^ m) := by
  obtain ⟨C, hC, hrapid⟩ :=
    higherOrderKernel_poisson_series_rapid_decay_uniform m hm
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
  simpa [higherOrderKernelFareyPoissonTerm, T, δ, L] using hpoint

/-- One constant controls every noncentral higher-order Farey term
when the selected rational is nearest to α. -/
theorem higherOrderKernel_minor_arc_noncentral_term_bound_uniform
    (m : ℕ) (hm : 2 ≤ m)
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
        ‖higherOrderKernelFareyPoissonTerm m hm η N R α (a, q)‖ ≤
          C / (((1 / 2 : ℝ) * (η * N / R ^ 2)) ^ m) := by
  obtain ⟨C, hC, hrapid⟩ :=
    higherOrderKernel_poisson_series_rapid_decay_uniform m hm
  refine ⟨C, hC, ?_⟩
  intro a q hq ha hcop hqR hpair
  let T : ℝ := η * N * (q : ℝ) / R
  let L : ℝ := (1 / 2 : ℝ) * (η * N / R ^ 2)
  let δ : ℝ := (a : ℝ) / (q : ℝ) - α
  have hRpos : 0 < R := by linarith
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast hq
  have hqge : 1 ≤ (q : ℝ) := by
    exact_mod_cast (show 1 ≤ q by omega)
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
  simpa [higherOrderKernelFareyPoissonTerm, T, δ, L] using hpoint

/-- Aggregate the uniform major-arc term estimate over every
noncentral reduced Farey fraction. -/
theorem higherOrderKernel_major_arc_noncentral_poisson_sum_bound
    (m : ℕ) (hm : 2 ≤ m)
    (η N α β : ℝ) (R : ℕ) (a₀ q₀ : ℕ)
    (hq₀ : 0 < q₀) (ha₀ : a₀ < q₀)
    (hcop₀ : Nat.Coprime a₀ q₀)
    (hη : 0 < η) (hηle : η ≤ 1) (hR : 1 ≤ R)
    (hsize : 10 * (R : ℝ) ^ 2 ≤ η * N)
    (hq₀R : (q₀ : ℝ) ≤ R)
    (hβ : |β| ≤ (R : ℝ) / ((q₀ : ℝ) * N))
    (hα : α = (a₀ : ℝ) / (q₀ : ℝ) + β) :
    ∃ C : ℝ, 0 < C ∧
      ‖higherOrderKernelFareyNoncentralPoissonSum
          m hm R η N α a₀ q₀‖ ≤
        4 * (R : ℝ) ^ 2 *
          (C / (((9 / 10 : ℝ) *
            (η * N / (R : ℝ) ^ 2)) ^ m)) := by
  obtain ⟨C, hC, huniform⟩ :=
    higherOrderKernel_major_arc_noncentral_term_bound_uniform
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
      ∀ p ∈ higherOrderKernelFareyNoncentralPairs R a₀ q₀,
        ‖higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α p‖
          ≤ C / L ^ m := by
    intro p hp
    have hpfilter :
        p ∈ (Goldbach.Notes.Note0001.g4FareyPairs R).filter
          (fun p => p ≠ (a₀, q₀)) := by
      change p ∈ higherOrderKernelFareyNoncentralPairs R a₀ q₀ at hp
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
    have hqR : (p.2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hqNat
    have hterm := huniform p.1 p.2 hqpos hap hcop hqR hpair
    simpa [L] using hterm
  have hsum :=
    g4_norm_sum_le_card_mul_of_forall
      (higherOrderKernelFareyNoncentralPairs R a₀ q₀)
      (fun p =>
        higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α p)
      (C / L ^ m)
      (le_of_lt (by positivity))
      hpoint
  have hsubset :
      higherOrderKernelFareyNoncentralPairs R a₀ q₀ ⊆
        Goldbach.Notes.Note0001.g4FareyPairs R := by
    intro p hp
    change p ∈
      (Goldbach.Notes.Note0001.g4FareyPairs R).filter
        (fun p => p ≠ (a₀, q₀)) at hp
    exact (Finset.mem_filter.mp hp).1
  have hcardNat := Finset.card_le_card hsubset
  have hcardReal :
      ((higherOrderKernelFareyNoncentralPairs R a₀ q₀).card : ℝ) ≤
        ((Goldbach.Notes.Note0001.g4FareyPairs R).card : ℝ) := by
    exact_mod_cast hcardNat
  have hcard :
      ((higherOrderKernelFareyNoncentralPairs R a₀ q₀).card : ℝ) ≤
        4 * (R : ℝ) ^ 2 :=
    le_trans hcardReal
      (Goldbach.Notes.Note0001.g4FareyPairs_card_le_four_R_sq hR)
  refine ⟨C, hC, ?_⟩
  change
    ‖∑ p ∈ higherOrderKernelFareyNoncentralPairs R a₀ q₀,
        higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α p‖ ≤
      4 * (R : ℝ) ^ 2 * (C / L ^ m)
  calc
    ‖∑ p ∈ higherOrderKernelFareyNoncentralPairs R a₀ q₀,
        higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α p‖ ≤
        ((higherOrderKernelFareyNoncentralPairs R a₀ q₀).card : ℝ) *
          (C / L ^ m) := hsum
    _ ≤ 4 * (R : ℝ) ^ 2 * (C / L ^ m) :=
      mul_le_mul_of_nonneg_right hcard (le_of_lt (by positivity))

/-- Aggregate the uniform minor-arc term estimate over every
noncentral reduced Farey fraction. -/
theorem higherOrderKernel_minor_arc_noncentral_poisson_sum_bound
    (m : ℕ) (hm : 2 ≤ m)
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
      ‖higherOrderKernelFareyNoncentralPoissonSum
          m hm R η N α a₀ q₀‖ ≤
        4 * (R : ℝ) ^ 2 *
          (C / (((1 / 2 : ℝ) *
            (η * N / (R : ℝ) ^ 2)) ^ m)) := by
  obtain ⟨C, hC, huniform⟩ :=
    higherOrderKernel_minor_arc_noncentral_term_bound_uniform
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
      ∀ p ∈ higherOrderKernelFareyNoncentralPairs R a₀ q₀,
        ‖higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α p‖
          ≤ C / L ^ m := by
    intro p hp
    have hpfilter :
        p ∈ (Goldbach.Notes.Note0001.g4FareyPairs R).filter
          (fun p => p ≠ (a₀, q₀)) := by
      change p ∈ higherOrderKernelFareyNoncentralPairs R a₀ q₀ at hp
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
    have hqR : (p.2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hqNat
    have hterm := huniform p.1 p.2 hqpos hap hcop hqR hpair
    simpa [L] using hterm
  have hsum :=
    g4_norm_sum_le_card_mul_of_forall
      (higherOrderKernelFareyNoncentralPairs R a₀ q₀)
      (fun p =>
        higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α p)
      (C / L ^ m)
      (le_of_lt (by positivity))
      hpoint
  have hsubset :
      higherOrderKernelFareyNoncentralPairs R a₀ q₀ ⊆
        Goldbach.Notes.Note0001.g4FareyPairs R := by
    intro p hp
    change p ∈
      (Goldbach.Notes.Note0001.g4FareyPairs R).filter
        (fun p => p ≠ (a₀, q₀)) at hp
    exact (Finset.mem_filter.mp hp).1
  have hcardNat := Finset.card_le_card hsubset
  have hcardReal :
      ((higherOrderKernelFareyNoncentralPairs R a₀ q₀).card : ℝ) ≤
        ((Goldbach.Notes.Note0001.g4FareyPairs R).card : ℝ) := by
    exact_mod_cast hcardNat
  have hcard :
      ((higherOrderKernelFareyNoncentralPairs R a₀ q₀).card : ℝ) ≤
        4 * (R : ℝ) ^ 2 :=
    le_trans hcardReal
      (Goldbach.Notes.Note0001.g4FareyPairs_card_le_four_R_sq hR)
  refine ⟨C, hC, ?_⟩
  change
    ‖∑ p ∈ higherOrderKernelFareyNoncentralPairs R a₀ q₀,
        higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α p‖ ≤
      4 * (R : ℝ) ^ 2 * (C / L ^ m)
  calc
    ‖∑ p ∈ higherOrderKernelFareyNoncentralPairs R a₀ q₀,
        higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α p‖ ≤
        ((higherOrderKernelFareyNoncentralPairs R a₀ q₀).card : ℝ) *
          (C / L ^ m) := hsum
    _ ≤ 4 * (R : ℝ) ^ 2 * (C / L ^ m) :=
      mul_le_mul_of_nonneg_right hcard (le_of_lt (by positivity))



/-! ### Central major-arc Taylor control and the complete major-arc bound -/

/-- On a major arc, the central Fourier frequency is at most η,
so the order-2m moment cancellation gives an O(η^(2m)) error. -/
theorem higherOrderKernel_major_arc_central_fourier_bound
    (m : ℕ) (hm : 2 ≤ m)
    (η N R q₀ β : ℝ)
    (hη : 0 < η) (hηle : η ≤ 1)
    (hR : 1 ≤ R) (hsize : 10 * R ^ 2 ≤ η * N)
    (hq₀ : 0 < q₀) (hq₀R : q₀ ≤ R)
    (hβ : |β| ≤ R / (q₀ * N)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ‖higherOrderKernelFourier m hm
          ((η * N * q₀ / R) * |β|) - 1‖ ≤
        C * η ^ (2 * m) := by
  obtain ⟨C₀, hTaylor⟩ :=
    higherOrderKernelFourier_taylor_small_frequency m hm
  let C : ℝ := max C₀ 0
  have hC : 0 ≤ C := le_max_right _ _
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
      ((η * N * q₀ / R) * |β|) ^ (2 * m) ≤ η ^ (2 * m) :=
    pow_le_pow_left₀ hfreq_nonneg hfreq_le (2 * m)
  have hTaylorBound :
      ‖higherOrderKernelFourier m hm
          ((η * N * q₀ / R) * |β|) - 1‖ ≤
        C * η ^ (2 * m) := by
    calc
      _ ≤ C₀ *
          |((η * N * q₀ / R) * |β|)| ^ (2 * m) :=
        hTaylor _ hfreq_abs_le
      _ = C₀ *
          ((η * N * q₀ / R) * |β|) ^ (2 * m) := by
        rw [abs_of_nonneg hfreq_nonneg]
      _ ≤ C *
          ((η * N * q₀ / R) * |β|) ^ (2 * m) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ C * η ^ (2 * m) :=
        mul_le_mul_of_nonneg_left hpow hC
  exact ⟨C, hC, hTaylorBound⟩

/-- On a major arc, the central rational's Poisson term differs from
the central Fourier value by only the uniform Poisson aliasing tail. -/
theorem higherOrderKernel_major_arc_central_poisson_bound
    (m : ℕ) (hm : 2 ≤ m)
    (η N R α β : ℝ) (a₀ q₀ : ℕ)
    (hq₀ : 0 < q₀) (ha₀ : a₀ < q₀)
    (hη : 0 < η) (hηle : η ≤ 1) (hR : 1 ≤ R)
    (hsize : 10 * (R : ℝ) ^ 2 ≤ η * N)
    (hq₀R : (q₀ : ℝ) ≤ R)
    (hβ : |β| ≤ (R : ℝ) / ((q₀ : ℝ) * N))
    (hα : α = (a₀ : ℝ) / (q₀ : ℝ) + β) :
    ∃ C : ℝ, 0 < C ∧
      ‖higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α
          (a₀, q₀) -
        higherOrderKernelFourier m hm
          ((η * N * (q₀ : ℝ) / (R : ℝ)) * |β|)‖ ≤
        C / (η * N * (q₀ : ℝ) / (R : ℝ)) ^ m := by
  have hR' : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hRpos : 0 < (R : ℝ) := lt_of_lt_of_le (by norm_num) hR'
  have hNpos : 0 < N := by nlinarith [hsize, hR', hη]
  have hq₀pos : 0 < (q₀ : ℝ) := by exact_mod_cast hq₀
  have hq₀ge : (1 : ℝ) ≤ (q₀ : ℝ) := by
    exact_mod_cast (show 1 ≤ q₀ by omega)
  have hηNpos : 0 < η * N := mul_pos hη hNpos
  let T : ℝ := η * N * (q₀ : ℝ) / (R : ℝ)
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
  have hηN_le_N : η * N ≤ N := by
    simpa using
      mul_le_mul_of_nonneg_right hηle (le_of_lt hNpos)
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
  have hfrequency : (a₀ : ℝ) / (q₀ : ℝ) - α = -β := by
    rw [hα]
    ring
  obtain ⟨Ccentral, hCcentral, hcentral⟩ :=
    higherOrderKernel_poisson_central_frequency_bound_periodic m hm T (-β) hT
  have htermEq :
      higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α
          (a₀, q₀) =
        higherOrderKernelPoissonSeries m T (-β) := by
    simp [higherOrderKernelFareyPoissonTerm, T, hfrequency]
  have hfrequency_abs :
      |(-β) - (round (-β) : ℝ)| = |β| := by
    rw [hround]
    simp
  refine ⟨Ccentral, hCcentral, ?_⟩
  rw [htermEq]
  simpa [T, hfrequency_abs] using hcentral


/-- The full arithmetic Fourier transform has the higher-order
major-arc approximation: its main error is O(η^(2m)), with all
noncentral rational contributions in the rapid-decay remainder. -/
theorem higherOrderKernel_major_arc_arithmetic_fourier_bound
    (m : ℕ) (hm : 2 ≤ m)
    (η N α β : ℝ) (R : ℕ) (a₀ q₀ : ℕ)
    (hq₀ : 0 < q₀) (ha₀ : a₀ < q₀)
    (hcop₀ : Nat.Coprime a₀ q₀)
    (hη : 0 < η) (hηle : η ≤ 1)
    (hR : 1 ≤ R)
    (hsize : 10 * (R : ℝ) ^ 2 ≤ η * N)
    (hq₀R : (q₀ : ℝ) ≤ R)
    (hβ : |β| ≤ (R : ℝ) / ((q₀ : ℝ) * N))
    (hα : α = (a₀ : ℝ) / (q₀ : ℝ) + β) :
    ∃ Cmain Ctail : ℝ, 0 ≤ Cmain ∧ 0 < Ctail ∧
      ‖(∑' n : ℤ,
          higherOrderKernelArithmeticFourierInput m η N R α n) - 1‖
        ≤ Cmain * η ^ (2 * m) +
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
    dsimp [T]
    apply (le_div_iff₀ hRpos).2
    have hsizeq :=
      mul_le_mul_of_nonneg_right hsize (le_of_lt hq₀pos)
    nlinarith [hsizeq, hR', hq₀ge]
  obtain ⟨Cmain, hCmain, hmajorFourier⟩ :=
    higherOrderKernel_major_arc_central_fourier_bound
      m hm η N (R : ℝ) (q₀ : ℝ) β
      hη hηle hR' hsize hq₀pos hq₀R hβ
  obtain ⟨Ccentral, hCcentral, hcentralPoisson⟩ :=
    higherOrderKernel_major_arc_central_poisson_bound
      m hm η N (R : ℝ) α β a₀ q₀ hq₀ ha₀ hη hηle hR' hsize hq₀R hβ hα
  have hcentralOne :
      ‖higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α
          (a₀, q₀) - 1‖ ≤
        Cmain * η ^ (2 * m) + Ccentral / T ^ m := by
    calc
      ‖higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α
            (a₀, q₀) - 1‖ =
          ‖(higherOrderKernelFareyPoissonTerm
                m hm η N (R : ℝ) α (a₀, q₀) -
              higherOrderKernelFourier m hm (T * |β|)) +
            (higherOrderKernelFourier m hm (T * |β|) - 1)‖ := by
              congr 1
              abel
      _ ≤
          ‖higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α
              (a₀, q₀) - higherOrderKernelFourier m hm (T * |β|)‖ +
          ‖higherOrderKernelFourier m hm (T * |β|) - 1‖ :=
        norm_add_le _ _
      _ ≤ Ccentral / T ^ m + Cmain * η ^ (2 * m) :=
        add_le_add (by simpa [T] using hcentralPoisson) hmajorFourier
      _ = Cmain * η ^ (2 * m) + Ccentral / T ^ m := by ring
  obtain ⟨Cnoncentral, hCnoncentral, hnoncentral⟩ :=
    higherOrderKernel_major_arc_noncentral_poisson_sum_bound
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
  have hq₀Rnat : q₀ ≤ R := by exact_mod_cast hq₀R
  have hcenter :
      (a₀, q₀) ∈ Goldbach.Notes.Note0001.g4FareyPairs R :=
    higherOrderKernelFareyPairs_mem_of_reduced hq₀ ha₀ hcop₀ hq₀Rnat
  have hglobal :
      (∑' n : ℤ,
        higherOrderKernelArithmeticFourierInput m η N R α n) =
        higherOrderKernelFareyPoissonSum m hm R η N α :=
    higherOrderKernelArithmeticFourierInput_tsum_eq_fareyPoissonSum
      m hm hη hNpos R α
  have hsplit :=
    higherOrderKernelFareyPoissonSum_eq_central_add_noncentral
      m hm R η N α a₀ q₀ hcenter
  have hmajor :
      ‖(∑' n : ℤ,
          higherOrderKernelArithmeticFourierInput m η N R α n) - 1‖
        ≤ Cmain * η ^ (2 * m) +
          4 * (R : ℝ) ^ 2 *
            ((Cnoncentral + Ccentral) / L ^ m) := by
    rw [hglobal, hsplit]
    calc
      ‖(higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α
            (a₀, q₀) +
          higherOrderKernelFareyNoncentralPoissonSum
            m hm R η N α a₀ q₀) - 1‖
          ≤
        ‖higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α
            (a₀, q₀) - 1‖ +
          ‖higherOrderKernelFareyNoncentralPoissonSum
            m hm R η N α a₀ q₀‖ := by
              have heq :
                  (higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α
                      (a₀, q₀) +
                    higherOrderKernelFareyNoncentralPoissonSum
                      m hm R η N α a₀ q₀) - 1 =
                  (higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α
                      (a₀, q₀) - 1) +
                    higherOrderKernelFareyNoncentralPoissonSum
                      m hm R η N α a₀ q₀ := by ring
              rw [heq]
              exact norm_add_le _ _
      _ ≤
        (Cmain * η ^ (2 * m) + Ccentral / T ^ m) +
          4 * (R : ℝ) ^ 2 * (Cnoncentral / L ^ m) :=
        add_le_add hcentralOne (by simpa [L] using hnoncentral)
      _ =
        Cmain * η ^ (2 * m) +
          (Ccentral / T ^ m +
            4 * (R : ℝ) ^ 2 * (Cnoncentral / L ^ m)) := by ring
      _ ≤
        Cmain * η ^ (2 * m) +
          4 * (R : ℝ) ^ 2 *
            ((Cnoncentral + Ccentral) / L ^ m) :=
        by nlinarith [hcombined]
  refine ⟨Cmain, Cnoncentral + Ccentral, hCmain,
    add_pos hCnoncentral hCcentral, ?_⟩
  simpa [L] using hmajor

/-! ### Uniform higher-order minor-arc bound -/

/-- The higher-order arithmetic Fourier transform is uniformly bounded
by a constant central Fourier amplitude plus the rapid-decay Farey tail.
This is stronger than the same estimate restricted to the minor arcs. -/
theorem higherOrderKernel_minor_arc_arithmetic_fourier_bound
    (m : ℕ) (hm : 2 ≤ m)
    (η N α : ℝ) (R : ℕ)
    (hη : 0 < η) (hN : 0 < N) (hR : 1 ≤ R)
    (hsize : 10 * (R : ℝ) ^ 2 ≤ η * N) :
    ∃ Cbase Ctail : ℝ, 0 < Cbase ∧ 0 < Ctail ∧
      ‖(∑' n : ℤ,
          higherOrderKernelArithmeticFourierInput m η N R α n)‖ ≤
        Cbase +
          4 * (R : ℝ) ^ 2 *
            (Ctail / (((1 / 2 : ℝ) *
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
  have hq₀R : (q₀ : ℝ) ≤ (R : ℝ) := by exact_mod_cast hq₀Nat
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
    higherOrderKernel_poisson_central_frequency_bound_periodic
      m hm T δ hT
  obtain ⟨Cfourier, hCfourier, hfourierDecay⟩ :=
    higherOrderKernel_fourier_rapid_decay m hm 0
  have htermEq :
      higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α
          (a₀, q₀) =
        higherOrderKernelPoissonSeries m T δ := by
    simp [higherOrderKernelFareyPoissonTerm, T, δ]
  have hcentralPoisson :
      ‖higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α
          (a₀, q₀) -
        higherOrderKernelFourier m hm
          (T * |δ - (round δ : ℝ)|)‖ ≤ Ccentral / T ^ m := by
    rw [htermEq]
    simpa [higherOrderKernelPoissonSeries] using hcentral
  have hfourier :
      ‖higherOrderKernelFourier m hm
          (T * |δ - (round δ : ℝ)|)‖ ≤ Cfourier := by
    have h := hfourierDecay (T * |δ - (round δ : ℝ)|)
    simpa using h
  have hcentralNorm :
      ‖higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α
          (a₀, q₀)‖ ≤ Cfourier + Ccentral / T ^ m := by
    calc
      ‖higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α
            (a₀, q₀)‖ =
          ‖(higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α
                (a₀, q₀) -
              higherOrderKernelFourier m hm
                (T * |δ - (round δ : ℝ)|)) +
            higherOrderKernelFourier m hm
              (T * |δ - (round δ : ℝ)|)‖ := by
                congr 1
                abel
      _ ≤
          ‖higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α
              (a₀, q₀) -
            higherOrderKernelFourier m hm
              (T * |δ - (round δ : ℝ)|)‖ +
          ‖higherOrderKernelFourier m hm
            (T * |δ - (round δ : ℝ)|)‖ :=
        norm_add_le _ _
      _ ≤ Ccentral / T ^ m + Cfourier :=
        add_le_add hcentralPoisson hfourier
      _ = Cfourier + Ccentral / T ^ m := by ring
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
    higherOrderKernel_minor_arc_noncentral_poisson_sum_bound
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
          4 * (R : ℝ) ^ 2 * (Cnoncentral / L ^ m) ≤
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
    higherOrderKernelFareyPairs_mem_of_reduced hq₀ ha₀ hcop₀ hq₀Nat
  have hglobal :
      (∑' n : ℤ,
        higherOrderKernelArithmeticFourierInput m η N R α n) =
        higherOrderKernelFareyPoissonSum m hm R η N α :=
    higherOrderKernelArithmeticFourierInput_tsum_eq_fareyPoissonSum
      m hm hη hN R α
  have hsplit :=
    higherOrderKernelFareyPoissonSum_eq_central_add_noncentral
      m hm R η N α a₀ q₀ hcenter
  have hnoncentralBound :
      ‖higherOrderKernelFareyNoncentralPoissonSum
          m hm R η N α a₀ q₀‖ ≤
        4 * (R : ℝ) ^ 2 * (Cnoncentral / L ^ m) := by
    simpa [L] using hnoncentral
  have hminor :
      ‖(∑' n : ℤ,
          higherOrderKernelArithmeticFourierInput m η N R α n)‖ ≤
        Cfourier +
          4 * (R : ℝ) ^ 2 *
            ((Cnoncentral + Ccentral) / L ^ m) := by
    rw [hglobal, hsplit]
    calc
      ‖higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α
            (a₀, q₀) +
          higherOrderKernelFareyNoncentralPoissonSum
            m hm R η N α a₀ q₀‖ ≤
        ‖higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α
            (a₀, q₀)‖ +
          ‖higherOrderKernelFareyNoncentralPoissonSum
            m hm R η N α a₀ q₀‖ :=
          norm_add_le _ _
      _ ≤ (Cfourier + Ccentral / T ^ m) +
          4 * (R : ℝ) ^ 2 * (Cnoncentral / L ^ m) :=
        add_le_add hcentralNorm hnoncentralBound
      _ = Cfourier +
          (Ccentral / T ^ m +
            4 * (R : ℝ) ^ 2 * (Cnoncentral / L ^ m)) := by ring
      _ ≤ Cfourier +
          4 * (R : ℝ) ^ 2 *
            ((Cnoncentral + Ccentral) / L ^ m) := by
              linarith [hcombined]
  refine ⟨Cfourier, Cnoncentral + Ccentral,
    hCfourier, add_pos hCnoncentral hCcentral, ?_⟩
  simpa [L] using hminor



/-! ### Arbitrary-order Fourier tails and Poisson decay -/

/-- The noncentral Fourier frequencies of the actual higher-order
kernel have arbitrary polynomial decay. -/
theorem higherOrderKernelFourier_off_center_decay_order
    (m : ℕ) (hm : 2 ≤ m) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T β : ℝ), 1 ≤ T → |β| ≤ 1 / 2 →
        ∀ k : ℤ, k ≠ 0 →
          ‖higherOrderKernelFourier m hm
              (T * ((k : ℝ) - β))‖ ≤
            C / (T * |(k : ℝ)| / 2) ^ A := by
  obtain ⟨C, hC, hdecay⟩ :=
    higherOrderKernel_fourier_rapid_decay m hm A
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
  have hpow : (T * |(k : ℝ)| / 2) ^ A ≤ |x| ^ A :=
    pow_le_pow_left₀ (le_of_lt hdenpos) hxlower A
  have hraw : |x| ^ A *
      ‖higherOrderKernelFourier m hm x‖ ≤ C := by
    simpa [x] using hdecay x
  have hbound :
      ‖higherOrderKernelFourier m hm x‖ ≤ C / |x| ^ A :=
    (le_div_iff₀ (pow_pos hxpos A)).2 (by simpa [mul_comm] using hraw)
  have hcompare :
      C / |x| ^ A ≤ C / (T * |(k : ℝ)| / 2) ^ A :=
    div_le_div_of_nonneg_left (le_of_lt hC)
      (pow_pos hdenpos A) hpow
  simpa [x] using le_trans hbound hcompare

/-- The noncentral higher-order Fourier frequencies are absolutely summable. -/
theorem higherOrderKernelFourier_off_center_summable_order
    (m : ℕ) (hm : 2 ≤ m) (A : ℕ) (hA : 1 < A)
    (T β : ℝ) (hT : 1 ≤ T) (hβ : |β| ≤ 1 / 2) :
    Summable (fun k : ℤ =>
      if k = 0 then 0 else
        ‖higherOrderKernelFourier m hm
          (T * ((k : ℝ) - β))‖) := by
  obtain ⟨C, hC, hbound⟩ :=
    higherOrderKernelFourier_off_center_decay_order m hm A
  have hAR : (1 : ℝ) < (A : ℝ) := by
    exact_mod_cast hA
  have hTpos : 0 < T := by linarith
  have hmajor : Summable (fun k : ℤ =>
      C * (2 / T) ^ A * |(k : ℝ)| ^ (-(A : ℝ))) :=
    (Real.summable_abs_int_rpow hAR).mul_left _
  refine Summable.of_nonneg_of_le
    (f := fun k : ℤ =>
      C * (2 / T) ^ A * |(k : ℝ)| ^ (-(A : ℝ)))
    (g := fun k : ℤ =>
      if k = 0 then 0 else
        ‖higherOrderKernelFourier m hm
          (T * ((k : ℝ) - β))‖) ?_ ?_ hmajor
  · intro k
    positivity
  · intro k
    by_cases hk : k = 0
    · simp [hk]
      positivity
    · have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
      have hkr : 0 < |(k : ℝ)| := abs_pos.mpr hkR
      have hfactor :
          C / (T * |(k : ℝ)| / 2) ^ A =
            C * (2 / T) ^ A * |(k : ℝ)| ^ (-(A : ℝ)) := by
        rw [Real.rpow_neg hkr.le, Real.rpow_natCast]
        field_simp [ne_of_gt hTpos, ne_of_gt hkr]
        have hbase :
            (T * |(k : ℝ)| / 2) * (2 / T) = |(k : ℝ)| := by
          field_simp [ne_of_gt hTpos]
          <;> ring
        calc
          |(k : ℝ)| ^ A =
              ((T * |(k : ℝ)| / 2) * (2 / T)) ^ A := by rw [hbase]
          _ = (T * |(k : ℝ)| / 2) ^ A * (2 / T) ^ A := by
            rw [mul_pow]
      simpa only [if_neg hk] using
        (hbound T β hT hβ k hk).trans_eq hfactor

/-- A uniform constant bounds the total absolute mass of all
noncentral higher-order Fourier frequencies for T ≥ 1. -/
theorem higherOrderKernelFourier_off_center_tsum_uniform_bound_order
    (m : ℕ) (hm : 2 ≤ m) (A : ℕ) (hA : 1 < A) :
    ∃ D : ℝ, 0 < D ∧
      ∀ (T β : ℝ), 1 ≤ T → |β| ≤ 1 / 2 →
        (∑' k : ℤ,
          if k = 0 then 0 else
            ‖higherOrderKernelFourier m hm
              (T * ((k : ℝ) - β))‖) ≤
          D * (2 / T) ^ A := by
  obtain ⟨C, hC, hpoint⟩ :=
    higherOrderKernelFourier_off_center_decay_order m hm A
  have hAR : (1 : ℝ) < (A : ℝ) := by
    exact_mod_cast hA
  have hseries : Summable (fun k : ℤ =>
      |(k : ℝ)| ^ (-(A : ℝ))) :=
    Real.summable_abs_int_rpow hAR
  let S : ℝ := ∑' k : ℤ, |(k : ℝ)| ^ (-(A : ℝ))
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
      C * (2 / T) ^ A * |(k : ℝ)| ^ (-(A : ℝ))) :=
    hseries.mul_left (C * (2 / T) ^ A)
  have hsum : Summable (fun k : ℤ =>
      if k = 0 then 0 else
        ‖higherOrderKernelFourier m hm
          (T * ((k : ℝ) - β))‖) :=
    higherOrderKernelFourier_off_center_summable_order m hm A hA T β hT hβ
  have hpointwise : ∀ k : ℤ,
      (if k = 0 then 0 else
        ‖higherOrderKernelFourier m hm
          (T * ((k : ℝ) - β))‖) ≤
          C * (2 / T) ^ A * |(k : ℝ)| ^ (-(A : ℝ)) := by
    intro k
    by_cases hk : k = 0
    · simp [hk]
      positivity
    · have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
      have hkr : 0 < |(k : ℝ)| := abs_pos.mpr hkR
      have hfactor :
          C / (T * |(k : ℝ)| / 2) ^ A =
            C * (2 / T) ^ A * |(k : ℝ)| ^ (-(A : ℝ)) := by
        rw [Real.rpow_neg hkr.le, Real.rpow_natCast]
        field_simp [ne_of_gt hTpos, ne_of_gt hkr]
        have hbase :
            (T * |(k : ℝ)| / 2) * (2 / T) = |(k : ℝ)| := by
          field_simp [ne_of_gt hTpos]
          <;> ring
        calc
          |(k : ℝ)| ^ A =
              ((T * |(k : ℝ)| / 2) * (2 / T)) ^ A := by rw [hbase]
          _ = (T * |(k : ℝ)| / 2) ^ A * (2 / T) ^ A := by
            rw [mul_pow]
      simpa only [if_neg hk] using
        (hpoint T β hT hβ k hk).trans_eq hfactor
  have hsum_le : (∑' k : ℤ,
      if k = 0 then 0 else
        ‖higherOrderKernelFourier m hm
          (T * ((k : ℝ) - β))‖) ≤
      ∑' k : ℤ, C * (2 / T) ^ A * |(k : ℝ)| ^ (-(A : ℝ)) :=
    hsum.tsum_le_tsum hpointwise hmajor
  have hsum_factor :
      (∑' k : ℤ,
        C * (2 / T) ^ A * |(k : ℝ)| ^ (-(A : ℝ))) =
        C * (2 / T) ^ A * S := by
    dsimp [S]
    simpa [mul_assoc] using
      hseries.tsum_mul_left (C * (2 / T) ^ A)
  calc
    (∑' k : ℤ,
      if k = 0 then 0 else
        ‖higherOrderKernelFourier m hm
          (T * ((k : ℝ) - β))‖)
        ≤ ∑' k : ℤ,
          C * (2 / T) ^ A * |(k : ℝ)| ^ (-(A : ℝ)) :=
      hsum_le
    _ = C * (2 / T) ^ A * S := hsum_factor
    _ ≤ D * (2 / T) ^ A := by
      dsimp [D]
      have hscale : 0 ≤ C * (2 / T) ^ A := by positivity
      have hSle : S ≤ S + 1 := by linarith
      calc
        C * (2 / T) ^ A * S ≤
            C * (2 / T) ^ A * (S + 1) :=
          mul_le_mul_of_nonneg_left hSle hscale
        _ = C * (S + 1) * (2 / T) ^ A := by ring

/-- A single constant controls the central Poisson aliasing error
for every scale T ≥ 1 and every centered frequency |β| ≤ 1/2. -/
theorem higherOrderKernel_poisson_central_frequency_bound_uniform_order
    (m : ℕ) (hm : 2 ≤ m) (A : ℕ) (hA : 1 < A) :
    ∃ D : ℝ, 0 < D ∧
      ∀ (T β : ℝ), 1 ≤ T → |β| ≤ 1 / 2 →
        ‖higherOrderKernelPoissonSeries m T β -
          higherOrderKernelFourier m hm (T * |β|)‖ ≤ D / T ^ A := by
  obtain ⟨D, hD, hD_bound⟩ :=
    higherOrderKernelFourier_off_center_tsum_uniform_bound_order m hm A hA
  refine ⟨D * 2 ^ A, by positivity, fun T β hT hβ => ?_⟩
  have hTpos : 0 < T := by linarith
  let F : ℤ → ℂ := fun k =>
    higherOrderKernelFourier m hm (T * ((k : ℝ) - β))
  let central : ℤ → ℂ := fun k => if k = 0 then F k else 0
  let tail : ℤ → ℂ := fun k => if k = 0 then 0 else F k
  have hcentral : HasSum central (F 0) := by
    refine hasSum_single (α := ℂ) (0 : ℤ) ?_
    intro k hk
    simp [central, hk]
  have htail_norm : Summable (fun k : ℤ => ‖tail k‖) := by
    exact (higherOrderKernelFourier_off_center_summable_order
      m hm A hA T β hT hβ).congr fun k => by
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
      _ = F 0 + ∑' k : ℤ, tail k := by rw [hcentral.tsum_eq]
  have hpoisson_sum :
      higherOrderKernelPoissonSeries m T β =
        F 0 + ∑' k : ℤ, tail k := by
    change (∑' n : ℤ, higherOrderKernelPoissonInput m T β n) =
      F 0 + ∑' k : ℤ, tail k
    rw [higherOrderKernel_poisson_exact m hm T β hTpos]
    exact hfourier_sum
  have hcentral_frequency :
      F 0 = higherOrderKernelFourier m hm (T * |β|) := by
    dsimp [F]
    have harg : T * (((0 : ℤ) : ℝ) - β) = -(T * β) := by ring
    rw [harg]
    by_cases hβ_nonneg : 0 ≤ β
    · rw [abs_of_nonneg hβ_nonneg]
      exact higherOrderKernelFourier_even m hm (T * β)
    · have hβ_neg : β < 0 := lt_of_not_ge hβ_nonneg
      rw [abs_of_neg hβ_neg]
      exact congrArg (higherOrderKernelFourier m hm) (by ring)
  have herror :
      ‖higherOrderKernelPoissonSeries m T β - F 0‖ ≤
        D * (2 / T) ^ A := by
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
              ‖higherOrderKernelFourier m hm
                (T * ((k : ℝ) - β))‖) := by
            apply tsum_congr
            intro k
            by_cases hk : k = 0 <;> simp [tail, F, hk]
      _ ≤ D * (2 / T) ^ A := hD_bound T β hT hβ
  calc
    ‖higherOrderKernelPoissonSeries m T β -
        higherOrderKernelFourier m hm (T * |β|)‖ =
      ‖higherOrderKernelPoissonSeries m T β - F 0‖ := by
        rw [hcentral_frequency]
    _ ≤ D * (2 / T) ^ A := herror
    _ = D * 2 ^ A / T ^ A := by
      rw [div_pow]
      ring

/-- A uniform central Poisson estimate after reducing β modulo integers. -/
theorem higherOrderKernel_poisson_central_frequency_bound_periodic_uniform_order
    (m : ℕ) (hm : 2 ≤ m) (A : ℕ) (hA : 1 < A) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T β : ℝ), 1 ≤ T →
        ‖higherOrderKernelPoissonSeries m T β -
          higherOrderKernelFourier m hm
            (T * |β - (round β : ℝ)|)‖ ≤ C / T ^ A := by
  obtain ⟨C, hC, hcentral⟩ :=
    higherOrderKernel_poisson_central_frequency_bound_uniform_order m hm A hA
  refine ⟨C, hC, fun T β hT => ?_⟩
  let β₀ : ℝ := β - (round β : ℝ)
  have hβ₀ : |β₀| ≤ 1 / 2 := by
    simpa [β₀] using
      Goldbach.Notes.Note0001.g4_abs_sub_round_le_half β
  have hperiod :
      higherOrderKernelPoissonSeries m T β =
        higherOrderKernelPoissonSeries m T β₀ := by
    have h := higherOrderKernelPoissonSeries_int_periodic m T β₀ (round β)
    have hβ : β₀ + (round β : ℝ) = β := by
      dsimp [β₀]
      ring
    rw [← hβ]
    exact h
  rw [hperiod]
  simpa [β₀] using hcentral T β₀ hT hβ₀

/-- A uniform rapid-decay bound for the complete periodized higher-order
Poisson series away from the nearest integer frequency. -/
theorem higherOrderKernel_poisson_series_rapid_decay_uniform_order
    (m : ℕ) (hm : 2 ≤ m) (A : ℕ) (hA : 1 < A) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T β L : ℝ), 1 ≤ T → 0 < L → L ≤ T →
        L ≤ T * |β - (round β : ℝ)| →
        ‖higherOrderKernelPoissonSeries m T β‖ ≤ C / L ^ A := by
  obtain ⟨Ctail, hCtail, htail⟩ :=
    higherOrderKernel_poisson_central_frequency_bound_periodic_uniform_order m hm A hA
  obtain ⟨Cdecay, hCdecay, hdecay⟩ :=
    higherOrderKernel_fourier_rapid_decay m hm A
  refine ⟨Ctail + Cdecay, add_pos hCtail hCdecay,
    fun T β L hT hL hLT hfreq => ?_⟩
  let x : ℝ := T * |β - (round β : ℝ)|
  have hxpos : 0 < x := by
    dsimp [x]
    exact lt_of_lt_of_le hL hfreq
  have hraw :
      |x| ^ A * ‖higherOrderKernelFourier m hm x‖ ≤ Cdecay := by
    simpa [x] using hdecay (T * |β - (round β : ℝ)|)
  have hfourier :
      ‖higherOrderKernelFourier m hm x‖ ≤ Cdecay / L ^ A := by
    have hbound :
        ‖higherOrderKernelFourier m hm x‖ ≤ Cdecay / x ^ A :=
      (le_div_iff₀ (pow_pos hxpos A)).2
        (by simpa [abs_of_pos hxpos, mul_comm] using hraw)
    have hpow : L ^ A ≤ x ^ A :=
      pow_le_pow_left₀ (le_of_lt hL) hfreq A
    exact le_trans hbound
      (div_le_div_of_nonneg_left (le_of_lt hCdecay)
        (pow_pos hL A) hpow)
  have htailT :
      ‖higherOrderKernelPoissonSeries m T β -
        higherOrderKernelFourier
          m hm (T * |β - (round β : ℝ)|)‖ ≤
        Ctail / T ^ A := by
    simpa [higherOrderKernelPoissonSeries] using htail T β hT
  have htail' :
      ‖higherOrderKernelPoissonSeries m T β -
        higherOrderKernelFourier m hm x‖ ≤ Ctail / L ^ A := by
    have hpow : L ^ A ≤ T ^ A :=
      pow_le_pow_left₀ (le_of_lt hL) hLT A
    have hscaled := le_trans htailT
      (div_le_div_of_nonneg_left (le_of_lt hCtail)
        (pow_pos hL A) hpow)
    simpa [x] using hscaled
  calc
    ‖higherOrderKernelPoissonSeries m T β‖ ≤
        ‖higherOrderKernelPoissonSeries m T β -
            higherOrderKernelFourier m hm x‖ +
          ‖higherOrderKernelFourier m hm x‖ := by
            calc
              _ = ‖(higherOrderKernelPoissonSeries m T β -
                    higherOrderKernelFourier m hm x) +
                    higherOrderKernelFourier m hm x‖ := by
                      congr 1
                      abel
              _ ≤ _ := norm_add_le _ _
    _ ≤ Ctail / L ^ A + Cdecay / L ^ A :=
      add_le_add htail' hfourier
    _ = (Ctail + Cdecay) / L ^ A := by rw [add_div]





/-! ### Arbitrary-order major-arc and minor-arc estimates -/

/-- One constant controls every noncentral higher-order Farey term
on a fixed major arc. -/
theorem higherOrderKernel_major_arc_noncentral_term_bound_uniform_order
    (m : ℕ) (hm : 2 ≤ m) (A : ℕ) (hA : 1 < A)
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
        ‖higherOrderKernelFareyPoissonTerm m hm η N R α (a, q)‖ ≤
          C / (((9 / 10 : ℝ) * (η * N / R ^ 2)) ^ A) := by
  obtain ⟨C, hC, hrapid⟩ :=
    higherOrderKernel_poisson_series_rapid_decay_uniform_order m hm A hA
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
  simpa [higherOrderKernelFareyPoissonTerm, T, δ, L] using hpoint

/-- One constant controls every noncentral higher-order Farey term
when the selected rational is nearest to α. -/
theorem higherOrderKernel_minor_arc_noncentral_term_bound_uniform_order
    (m : ℕ) (hm : 2 ≤ m) (A : ℕ) (hA : 1 < A)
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
        ‖higherOrderKernelFareyPoissonTerm m hm η N R α (a, q)‖ ≤
          C / (((1 / 2 : ℝ) * (η * N / R ^ 2)) ^ A) := by
  obtain ⟨C, hC, hrapid⟩ :=
    higherOrderKernel_poisson_series_rapid_decay_uniform_order m hm A hA
  refine ⟨C, hC, ?_⟩
  intro a q hq ha hcop hqR hpair
  let T : ℝ := η * N * (q : ℝ) / R
  let L : ℝ := (1 / 2 : ℝ) * (η * N / R ^ 2)
  let δ : ℝ := (a : ℝ) / (q : ℝ) - α
  have hRpos : 0 < R := by linarith
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast hq
  have hqge : 1 ≤ (q : ℝ) := by
    exact_mod_cast (show 1 ≤ q by omega)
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
  simpa [higherOrderKernelFareyPoissonTerm, T, δ, L] using hpoint

/-- Aggregate the uniform major-arc term estimate over every
noncentral reduced Farey fraction. -/
theorem higherOrderKernel_major_arc_noncentral_poisson_sum_bound_order
    (m : ℕ) (hm : 2 ≤ m) (A : ℕ) (hA : 1 < A)
    (η N α β : ℝ) (R : ℕ) (a₀ q₀ : ℕ)
    (hq₀ : 0 < q₀) (ha₀ : a₀ < q₀)
    (hcop₀ : Nat.Coprime a₀ q₀)
    (hη : 0 < η) (hηle : η ≤ 1) (hR : 1 ≤ R)
    (hsize : 10 * (R : ℝ) ^ 2 ≤ η * N)
    (hq₀R : (q₀ : ℝ) ≤ R)
    (hβ : |β| ≤ (R : ℝ) / ((q₀ : ℝ) * N))
    (hα : α = (a₀ : ℝ) / (q₀ : ℝ) + β) :
    ∃ C : ℝ, 0 < C ∧
      ‖higherOrderKernelFareyNoncentralPoissonSum
          m hm R η N α a₀ q₀‖ ≤
        4 * (R : ℝ) ^ 2 *
          (C / (((9 / 10 : ℝ) *
            (η * N / (R : ℝ) ^ 2)) ^ A)) := by
  obtain ⟨C, hC, huniform⟩ :=
    higherOrderKernel_major_arc_noncentral_term_bound_uniform_order
      m hm A hA η N (R : ℝ) α β a₀ q₀ hq₀ ha₀ hcop₀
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
      ∀ p ∈ higherOrderKernelFareyNoncentralPairs R a₀ q₀,
        ‖higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α p‖
          ≤ C / L ^ A := by
    intro p hp
    have hpfilter :
        p ∈ (Goldbach.Notes.Note0001.g4FareyPairs R).filter
          (fun p => p ≠ (a₀, q₀)) := by
      change p ∈ higherOrderKernelFareyNoncentralPairs R a₀ q₀ at hp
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
    have hqR : (p.2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hqNat
    have hterm := huniform p.1 p.2 hqpos hap hcop hqR hpair
    simpa [L] using hterm
  have hsum :=
    g4_norm_sum_le_card_mul_of_forall
      (higherOrderKernelFareyNoncentralPairs R a₀ q₀)
      (fun p =>
        higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α p)
      (C / L ^ A)
      (le_of_lt (by positivity))
      hpoint
  have hsubset :
      higherOrderKernelFareyNoncentralPairs R a₀ q₀ ⊆
        Goldbach.Notes.Note0001.g4FareyPairs R := by
    intro p hp
    change p ∈
      (Goldbach.Notes.Note0001.g4FareyPairs R).filter
        (fun p => p ≠ (a₀, q₀)) at hp
    exact (Finset.mem_filter.mp hp).1
  have hcardNat := Finset.card_le_card hsubset
  have hcardReal :
      ((higherOrderKernelFareyNoncentralPairs R a₀ q₀).card : ℝ) ≤
        ((Goldbach.Notes.Note0001.g4FareyPairs R).card : ℝ) := by
    exact_mod_cast hcardNat
  have hcard :
      ((higherOrderKernelFareyNoncentralPairs R a₀ q₀).card : ℝ) ≤
        4 * (R : ℝ) ^ 2 :=
    le_trans hcardReal
      (Goldbach.Notes.Note0001.g4FareyPairs_card_le_four_R_sq hR)
  refine ⟨C, hC, ?_⟩
  change
    ‖∑ p ∈ higherOrderKernelFareyNoncentralPairs R a₀ q₀,
        higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α p‖ ≤
      4 * (R : ℝ) ^ 2 * (C / L ^ A)
  calc
    ‖∑ p ∈ higherOrderKernelFareyNoncentralPairs R a₀ q₀,
        higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α p‖ ≤
        ((higherOrderKernelFareyNoncentralPairs R a₀ q₀).card : ℝ) *
          (C / L ^ A) := hsum
    _ ≤ 4 * (R : ℝ) ^ 2 * (C / L ^ A) :=
      mul_le_mul_of_nonneg_right hcard (le_of_lt (by positivity))

/-- Aggregate the uniform minor-arc term estimate over every
noncentral reduced Farey fraction. -/
theorem higherOrderKernel_minor_arc_noncentral_poisson_sum_bound_order
    (m : ℕ) (hm : 2 ≤ m) (A : ℕ) (hA : 1 < A)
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
      ‖higherOrderKernelFareyNoncentralPoissonSum
          m hm R η N α a₀ q₀‖ ≤
        4 * (R : ℝ) ^ 2 *
          (C / (((1 / 2 : ℝ) *
            (η * N / (R : ℝ) ^ 2)) ^ A)) := by
  obtain ⟨C, hC, huniform⟩ :=
    higherOrderKernel_minor_arc_noncentral_term_bound_uniform_order
      m hm A hA η N (R : ℝ) α a₀ q₀ hq₀ ha₀ hcop₀ hη hN
      (by exact_mod_cast hR) hsize hq₀R hnearest
  let L : ℝ := (1 / 2 : ℝ) * (η * N / (R : ℝ) ^ 2)
  have hR' : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hRpos : 0 < (R : ℝ) := lt_of_lt_of_le (by norm_num) hR'
  have hηNpos : 0 < η * N := mul_pos hη hN
  have hL : 0 < L := by
    dsimp [L]
    exact mul_pos (by norm_num) (div_pos hηNpos (sq_pos_of_pos hRpos))
  have hpoint :
      ∀ p ∈ higherOrderKernelFareyNoncentralPairs R a₀ q₀,
        ‖higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α p‖
          ≤ C / L ^ A := by
    intro p hp
    have hpfilter :
        p ∈ (Goldbach.Notes.Note0001.g4FareyPairs R).filter
          (fun p => p ≠ (a₀, q₀)) := by
      change p ∈ higherOrderKernelFareyNoncentralPairs R a₀ q₀ at hp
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
    have hqR : (p.2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hqNat
    have hterm := huniform p.1 p.2 hqpos hap hcop hqR hpair
    simpa [L] using hterm
  have hsum :=
    g4_norm_sum_le_card_mul_of_forall
      (higherOrderKernelFareyNoncentralPairs R a₀ q₀)
      (fun p =>
        higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α p)
      (C / L ^ A)
      (le_of_lt (by positivity))
      hpoint
  have hsubset :
      higherOrderKernelFareyNoncentralPairs R a₀ q₀ ⊆
        Goldbach.Notes.Note0001.g4FareyPairs R := by
    intro p hp
    change p ∈
      (Goldbach.Notes.Note0001.g4FareyPairs R).filter
        (fun p => p ≠ (a₀, q₀)) at hp
    exact (Finset.mem_filter.mp hp).1
  have hcardNat := Finset.card_le_card hsubset
  have hcardReal :
      ((higherOrderKernelFareyNoncentralPairs R a₀ q₀).card : ℝ) ≤
        ((Goldbach.Notes.Note0001.g4FareyPairs R).card : ℝ) := by
    exact_mod_cast hcardNat
  have hcard :
      ((higherOrderKernelFareyNoncentralPairs R a₀ q₀).card : ℝ) ≤
        4 * (R : ℝ) ^ 2 :=
    le_trans hcardReal
      (Goldbach.Notes.Note0001.g4FareyPairs_card_le_four_R_sq hR)
  refine ⟨C, hC, ?_⟩
  change
    ‖∑ p ∈ higherOrderKernelFareyNoncentralPairs R a₀ q₀,
        higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α p‖ ≤
      4 * (R : ℝ) ^ 2 * (C / L ^ A)
  calc
    ‖∑ p ∈ higherOrderKernelFareyNoncentralPairs R a₀ q₀,
        higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α p‖ ≤
        ((higherOrderKernelFareyNoncentralPairs R a₀ q₀).card : ℝ) *
          (C / L ^ A) := hsum
    _ ≤ 4 * (R : ℝ) ^ 2 * (C / L ^ A) :=
      mul_le_mul_of_nonneg_right hcard (le_of_lt (by positivity))



/-! ### Central major-arc Taylor control and the complete major-arc bound -/

/-- On a major arc, the central rational's Poisson term differs
from its central Fourier value by the uniform aliasing tail; its central
Fourier frequency is at most η, so moment cancellation gives the
O(η^(2m)) contribution. -/
theorem higherOrderKernel_major_arc_central_poisson_bound_order
    (m : ℕ) (hm : 2 ≤ m) (A : ℕ) (hA : 1 < A)
    (η N R α β : ℝ) (a₀ q₀ : ℕ)
    (hq₀ : 0 < q₀) (ha₀ : a₀ < q₀)
    (hη : 0 < η) (hηle : η ≤ 1) (hR : 1 ≤ R)
    (hsize : 10 * (R : ℝ) ^ 2 ≤ η * N)
    (hq₀R : (q₀ : ℝ) ≤ R)
    (hβ : |β| ≤ (R : ℝ) / ((q₀ : ℝ) * N))
    (hα : α = (a₀ : ℝ) / (q₀ : ℝ) + β) :
    ∃ C : ℝ, 0 < C ∧
      ‖higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α
          (a₀, q₀) -
        higherOrderKernelFourier m hm
          ((η * N * (q₀ : ℝ) / (R : ℝ)) * |β|)‖ ≤
        C / (η * N * (q₀ : ℝ) / (R : ℝ)) ^ A := by
  have hR' : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hRpos : 0 < (R : ℝ) := lt_of_lt_of_le (by norm_num) hR'
  have hNpos : 0 < N := by nlinarith [hsize, hR', hη]
  have hq₀pos : 0 < (q₀ : ℝ) := by exact_mod_cast hq₀
  have hq₀ge : (1 : ℝ) ≤ (q₀ : ℝ) := by
    exact_mod_cast (show 1 ≤ q₀ by omega)
  have hηNpos : 0 < η * N := mul_pos hη hNpos
  let T : ℝ := η * N * (q₀ : ℝ) / (R : ℝ)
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
  have hηN_le_N : η * N ≤ N := by
    simpa using
      mul_le_mul_of_nonneg_right hηle (le_of_lt hNpos)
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
  have hfrequency : (a₀ : ℝ) / (q₀ : ℝ) - α = -β := by
    rw [hα]
    ring
  obtain ⟨Ccentral, hCcentral, hcentral⟩ :=
    higherOrderKernel_poisson_central_frequency_bound_periodic_uniform_order m hm A hA
  have htermEq :
      higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α
          (a₀, q₀) =
        higherOrderKernelPoissonSeries m T (-β) := by
    simp [higherOrderKernelFareyPoissonTerm, T, hfrequency]
  have hfrequency_abs :
      |(-β) - (round (-β) : ℝ)| = |β| := by
    rw [hround]
    simp
  refine ⟨Ccentral, hCcentral, ?_⟩
  rw [htermEq]
  simpa [T, hfrequency_abs] using hcentral T (-β) hT


/-- The full arithmetic Fourier transform has the higher-order
major-arc approximation: its main error is O(η^(2m)), with all
noncentral rational contributions in the rapid-decay remainder. -/
theorem higherOrderKernel_major_arc_arithmetic_fourier_bound_order
    (m : ℕ) (hm : 2 ≤ m) (A : ℕ) (hA : 1 < A)
    (η N α β : ℝ) (R : ℕ) (a₀ q₀ : ℕ)
    (hq₀ : 0 < q₀) (ha₀ : a₀ < q₀)
    (hcop₀ : Nat.Coprime a₀ q₀)
    (hη : 0 < η) (hηle : η ≤ 1)
    (hR : 1 ≤ R)
    (hsize : 10 * (R : ℝ) ^ 2 ≤ η * N)
    (hq₀R : (q₀ : ℝ) ≤ R)
    (hβ : |β| ≤ (R : ℝ) / ((q₀ : ℝ) * N))
    (hα : α = (a₀ : ℝ) / (q₀ : ℝ) + β) :
    ∃ Cmain Ctail : ℝ, 0 ≤ Cmain ∧ 0 < Ctail ∧
      ‖(∑' n : ℤ,
          higherOrderKernelArithmeticFourierInput m η N R α n) - 1‖
        ≤ Cmain * η ^ (2 * m) +
          4 * (R : ℝ) ^ 2 *
            (Ctail /
              (((9 / 10 : ℝ) *
                (η * N / (R : ℝ) ^ 2)) ^ A)) := by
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
    dsimp [T]
    apply (le_div_iff₀ hRpos).2
    have hsizeq :=
      mul_le_mul_of_nonneg_right hsize (le_of_lt hq₀pos)
    nlinarith [hsizeq, hR', hq₀ge]
  obtain ⟨Cmain, hCmain, hmajorFourier⟩ :=
    higherOrderKernel_major_arc_central_fourier_bound
      m hm η N (R : ℝ) (q₀ : ℝ) β
      hη hηle hR' hsize hq₀pos hq₀R hβ
  obtain ⟨Ccentral, hCcentral, hcentralPoisson⟩ :=
    higherOrderKernel_major_arc_central_poisson_bound_order
      m hm A hA η N (R : ℝ) α β a₀ q₀ hq₀ ha₀ hη hηle hR' hsize hq₀R hβ hα
  have hcentralOne :
      ‖higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α
          (a₀, q₀) - 1‖ ≤
        Cmain * η ^ (2 * m) + Ccentral / T ^ A := by
    calc
      ‖higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α
            (a₀, q₀) - 1‖ =
          ‖(higherOrderKernelFareyPoissonTerm
                m hm η N (R : ℝ) α (a₀, q₀) -
              higherOrderKernelFourier m hm (T * |β|)) +
            (higherOrderKernelFourier m hm (T * |β|) - 1)‖ := by
              congr 1
              abel
      _ ≤
          ‖higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α
              (a₀, q₀) - higherOrderKernelFourier m hm (T * |β|)‖ +
          ‖higherOrderKernelFourier m hm (T * |β|) - 1‖ :=
        norm_add_le _ _
      _ ≤ Ccentral / T ^ A + Cmain * η ^ (2 * m) :=
        add_le_add (by simpa [T] using hcentralPoisson) hmajorFourier
      _ = Cmain * η ^ (2 * m) + Ccentral / T ^ A := by ring
  obtain ⟨Cnoncentral, hCnoncentral, hnoncentral⟩ :=
    higherOrderKernel_major_arc_noncentral_poisson_sum_bound_order
      m hm A hA η N α β R a₀ q₀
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
          (η * N / (R : ℝ) ^ 2) *
            ((q₀ : ℝ) * (R : ℝ)) :=
        (by
          simpa only [mul_comm] using
            mul_le_mul_of_nonneg_left hq₀Rlarge hscale_nonneg)
      _ = η * N * (q₀ : ℝ) / (R : ℝ) := by
        field_simp [ne_of_gt hRpos]
        <;> ring
  have hpow : L ^ A ≤ T ^ A :=
    pow_le_pow_left₀ (le_of_lt hLpos) hLT A
  have hcentralTail :
      Ccentral / T ^ A ≤
        4 * (R : ℝ) ^ 2 * (Ccentral / L ^ A) := by
    calc
      Ccentral / T ^ A ≤ Ccentral / L ^ A :=
        div_le_div_of_nonneg_left
          (le_of_lt hCcentral) (pow_pos hLpos A) hpow
      _ ≤ 4 * (R : ℝ) ^ 2 * (Ccentral / L ^ A) := by
        have hfactor : (1 : ℝ) ≤ 4 * (R : ℝ) ^ 2 := by
          nlinarith [hR']
        have hratio_nonneg : 0 ≤ Ccentral / L ^ A := by positivity
        simpa using
          (mul_le_mul_of_nonneg_right hfactor hratio_nonneg)
  have hcombined :
      Ccentral / T ^ A +
          4 * (R : ℝ) ^ 2 * (Cnoncentral / L ^ A)
        ≤
      4 * (R : ℝ) ^ 2 *
          ((Cnoncentral + Ccentral) / L ^ A) := by
    calc
      Ccentral / T ^ A +
          4 * (R : ℝ) ^ 2 * (Cnoncentral / L ^ A)
          ≤
        4 * (R : ℝ) ^ 2 * (Ccentral / L ^ A) +
          4 * (R : ℝ) ^ 2 * (Cnoncentral / L ^ A) :=
        add_le_add hcentralTail le_rfl
      _ = 4 * (R : ℝ) ^ 2 *
          ((Cnoncentral + Ccentral) / L ^ A) := by ring
  have hq₀Rnat : q₀ ≤ R := by exact_mod_cast hq₀R
  have hcenter :
      (a₀, q₀) ∈ Goldbach.Notes.Note0001.g4FareyPairs R :=
    higherOrderKernelFareyPairs_mem_of_reduced hq₀ ha₀ hcop₀ hq₀Rnat
  have hglobal :
      (∑' n : ℤ,
        higherOrderKernelArithmeticFourierInput m η N R α n) =
        higherOrderKernelFareyPoissonSum m hm R η N α :=
    higherOrderKernelArithmeticFourierInput_tsum_eq_fareyPoissonSum
      m hm hη hNpos R α
  have hsplit :=
    higherOrderKernelFareyPoissonSum_eq_central_add_noncentral
      m hm R η N α a₀ q₀ hcenter
  have hmajor :
      ‖(∑' n : ℤ,
          higherOrderKernelArithmeticFourierInput m η N R α n) - 1‖
        ≤ Cmain * η ^ (2 * m) +
          4 * (R : ℝ) ^ 2 *
            ((Cnoncentral + Ccentral) / L ^ A) := by
    rw [hglobal, hsplit]
    calc
      ‖(higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α
            (a₀, q₀) +
          higherOrderKernelFareyNoncentralPoissonSum
            m hm R η N α a₀ q₀) - 1‖
          ≤
        ‖higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α
            (a₀, q₀) - 1‖ +
          ‖higherOrderKernelFareyNoncentralPoissonSum
            m hm R η N α a₀ q₀‖ := by
              have heq :
                  (higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α
                      (a₀, q₀) +
                    higherOrderKernelFareyNoncentralPoissonSum
                      m hm R η N α a₀ q₀) - 1 =
                  (higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α
                      (a₀, q₀) - 1) +
                    higherOrderKernelFareyNoncentralPoissonSum
                      m hm R η N α a₀ q₀ := by ring
              rw [heq]
              exact norm_add_le _ _
      _ ≤
        (Cmain * η ^ (2 * m) + Ccentral / T ^ A) +
          4 * (R : ℝ) ^ 2 * (Cnoncentral / L ^ A) :=
        add_le_add hcentralOne (by simpa [L] using hnoncentral)
      _ =
        Cmain * η ^ (2 * m) +
          (Ccentral / T ^ A +
            4 * (R : ℝ) ^ 2 * (Cnoncentral / L ^ A)) := by ring
      _ ≤
        Cmain * η ^ (2 * m) +
          4 * (R : ℝ) ^ 2 *
            ((Cnoncentral + Ccentral) / L ^ A) :=
        by nlinarith [hcombined]
  refine ⟨Cmain, Cnoncentral + Ccentral, hCmain,
    add_pos hCnoncentral hCcentral, ?_⟩
  simpa [L] using hmajor

/-! ### Uniform higher-order minor-arc bound -/

/-- The higher-order arithmetic Fourier transform is uniformly bounded
by a constant central Fourier amplitude plus the rapid-decay Farey tail.
This is stronger than the same estimate restricted to the minor arcs. -/
theorem higherOrderKernel_minor_arc_arithmetic_fourier_bound_order
    (m : ℕ) (hm : 2 ≤ m) (A : ℕ) (hA : 1 < A)
    (η N α : ℝ) (R : ℕ)
    (hη : 0 < η) (hN : 0 < N) (hR : 1 ≤ R)
    (hsize : 10 * (R : ℝ) ^ 2 ≤ η * N) :
    ∃ Cbase Ctail : ℝ, 0 < Cbase ∧ 0 < Ctail ∧
      ‖(∑' n : ℤ,
          higherOrderKernelArithmeticFourierInput m η N R α n)‖ ≤
        Cbase +
          4 * (R : ℝ) ^ 2 *
            (Ctail / (((1 / 2 : ℝ) *
              (η * N / (R : ℝ) ^ 2)) ^ A)) := by
  classical
  obtain ⟨a₀, q₀, hq₀, hq₀Nat, ha₀, hcop₀, hnearest⟩ :=
    Goldbach.Notes.Note0001.g4_exists_nearest_farey_fraction
      (R := R) hR α
  have hR' : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hRpos : 0 < (R : ℝ) := lt_of_lt_of_le (by norm_num) hR'
  have hq₀pos : 0 < (q₀ : ℝ) := by exact_mod_cast hq₀
  have hq₀ge : (1 : ℝ) ≤ (q₀ : ℝ) := by
    exact_mod_cast (show 1 ≤ q₀ by omega)
  have hq₀R : (q₀ : ℝ) ≤ (R : ℝ) := by exact_mod_cast hq₀Nat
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
    higherOrderKernel_poisson_central_frequency_bound_periodic_uniform_order m hm A hA
  obtain ⟨Cfourier, hCfourier, hfourierDecay⟩ :=
    higherOrderKernel_fourier_rapid_decay m hm 0
  have htermEq :
      higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α
          (a₀, q₀) =
        higherOrderKernelPoissonSeries m T δ := by
    simp [higherOrderKernelFareyPoissonTerm, T, δ]
  have hcentralPoisson :
      ‖higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α
          (a₀, q₀) -
        higherOrderKernelFourier m hm
          (T * |δ - (round δ : ℝ)|)‖ ≤ Ccentral / T ^ A := by
    rw [htermEq]
    simpa [higherOrderKernelPoissonSeries] using hcentral T δ hT
  have hfourier :
      ‖higherOrderKernelFourier m hm
          (T * |δ - (round δ : ℝ)|)‖ ≤ Cfourier := by
    have h := hfourierDecay (T * |δ - (round δ : ℝ)|)
    simpa using h
  have hcentralNorm :
      ‖higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α
          (a₀, q₀)‖ ≤ Cfourier + Ccentral / T ^ A := by
    calc
      ‖higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α
            (a₀, q₀)‖ =
          ‖(higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α
                (a₀, q₀) -
              higherOrderKernelFourier m hm
                (T * |δ - (round δ : ℝ)|)) +
            higherOrderKernelFourier m hm
              (T * |δ - (round δ : ℝ)|)‖ := by
                congr 1
                abel
      _ ≤
          ‖higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α
              (a₀, q₀) -
            higherOrderKernelFourier m hm
              (T * |δ - (round δ : ℝ)|)‖ +
          ‖higherOrderKernelFourier m hm
            (T * |δ - (round δ : ℝ)|)‖ :=
        norm_add_le _ _
      _ ≤ Ccentral / T ^ A + Cfourier :=
        add_le_add hcentralPoisson hfourier
      _ = Cfourier + Ccentral / T ^ A := by ring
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
    higherOrderKernel_minor_arc_noncentral_poisson_sum_bound_order
      m hm A hA η N α R a₀ q₀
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
  have hpow : L ^ A ≤ T ^ A :=
    pow_le_pow_left₀ (le_of_lt hLpos) hLT A
  have hcentralTail :
      Ccentral / T ^ A ≤
        4 * (R : ℝ) ^ 2 * (Ccentral / L ^ A) := by
    calc
      Ccentral / T ^ A ≤ Ccentral / L ^ A :=
        div_le_div_of_nonneg_left
          (le_of_lt hCcentral) (pow_pos hLpos A) hpow
      _ ≤ 4 * (R : ℝ) ^ 2 * (Ccentral / L ^ A) := by
        have hfactor : (1 : ℝ) ≤ 4 * (R : ℝ) ^ 2 := by
          nlinarith [hR']
        have hratio_nonneg : 0 ≤ Ccentral / L ^ A := by positivity
        simpa using
          (mul_le_mul_of_nonneg_right hfactor hratio_nonneg)
  have hcombined :
      Ccentral / T ^ A +
          4 * (R : ℝ) ^ 2 * (Cnoncentral / L ^ A) ≤
        4 * (R : ℝ) ^ 2 *
          ((Cnoncentral + Ccentral) / L ^ A) := by
    calc
      Ccentral / T ^ A +
          4 * (R : ℝ) ^ 2 * (Cnoncentral / L ^ A)
          ≤
        4 * (R : ℝ) ^ 2 * (Ccentral / L ^ A) +
          4 * (R : ℝ) ^ 2 * (Cnoncentral / L ^ A) :=
        add_le_add hcentralTail le_rfl
      _ = 4 * (R : ℝ) ^ 2 *
          ((Cnoncentral + Ccentral) / L ^ A) := by ring
  have hcenter :
      (a₀, q₀) ∈ Goldbach.Notes.Note0001.g4FareyPairs R :=
    higherOrderKernelFareyPairs_mem_of_reduced hq₀ ha₀ hcop₀ hq₀Nat
  have hglobal :
      (∑' n : ℤ,
        higherOrderKernelArithmeticFourierInput m η N R α n) =
        higherOrderKernelFareyPoissonSum m hm R η N α :=
    higherOrderKernelArithmeticFourierInput_tsum_eq_fareyPoissonSum
      m hm hη hN R α
  have hsplit :=
    higherOrderKernelFareyPoissonSum_eq_central_add_noncentral
      m hm R η N α a₀ q₀ hcenter
  have hnoncentralBound :
      ‖higherOrderKernelFareyNoncentralPoissonSum
          m hm R η N α a₀ q₀‖ ≤
        4 * (R : ℝ) ^ 2 * (Cnoncentral / L ^ A) := by
    simpa [L] using hnoncentral
  have hminor :
      ‖(∑' n : ℤ,
          higherOrderKernelArithmeticFourierInput m η N R α n)‖ ≤
        Cfourier +
          4 * (R : ℝ) ^ 2 *
            ((Cnoncentral + Ccentral) / L ^ A) := by
    rw [hglobal, hsplit]
    calc
      ‖higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α
            (a₀, q₀) +
          higherOrderKernelFareyNoncentralPoissonSum
            m hm R η N α a₀ q₀‖ ≤
        ‖higherOrderKernelFareyPoissonTerm m hm η N (R : ℝ) α
            (a₀, q₀)‖ +
          ‖higherOrderKernelFareyNoncentralPoissonSum
            m hm R η N α a₀ q₀‖ :=
          norm_add_le _ _
      _ ≤ (Cfourier + Ccentral / T ^ A) +
          4 * (R : ℝ) ^ 2 * (Cnoncentral / L ^ A) :=
        add_le_add hcentralNorm hnoncentralBound
      _ = Cfourier +
          (Ccentral / T ^ A +
            4 * (R : ℝ) ^ 2 * (Cnoncentral / L ^ A)) := by ring
      _ ≤ Cfourier +
          4 * (R : ℝ) ^ 2 *
            ((Cnoncentral + Ccentral) / L ^ A) := by
              linarith [hcombined]
  refine ⟨Cfourier, Cnoncentral + Ccentral,
    hCfourier, add_pos hCnoncentral hCcentral, ?_⟩
  simpa [L] using hminor



/-! ### The general-m parameter choice -/

/-! ### Real lifts of the torus major and minor arcs -/

/-- Each individual rational Poisson contribution is periodic in the
real representative of the torus frequency. -/
theorem higherOrderKernelFareyPoissonTerm_int_periodic
    (m : ℕ) (hm : 2 ≤ m) (η N R α : ℝ)
    (p : ℕ × ℕ) (z : ℤ) :
    higherOrderKernelFareyPoissonTerm m hm η N R
        (α + (z : ℝ)) p =
      higherOrderKernelFareyPoissonTerm m hm η N R α p := by
  unfold higherOrderKernelFareyPoissonTerm
  have harg :
      (p.1 : ℝ) / (p.2 : ℝ) - (α + (z : ℝ)) =
        ((p.1 : ℝ) / (p.2 : ℝ) - α) + ((-z : ℤ) : ℝ) := by
    push_cast
    ring
  rw [harg]
  exact higherOrderKernelPoissonSeries_int_periodic
    m (η * N * (p.2 : ℝ) / R)
      ((p.1 : ℝ) / (p.2 : ℝ) - α) (-z)

/-- The complete finite Farey--Poisson sum is periodic in α. -/
theorem higherOrderKernelFareyPoissonSum_int_periodic
    (m : ℕ) (hm : 2 ≤ m) (R : ℕ) (η N α : ℝ) (z : ℤ) :
    higherOrderKernelFareyPoissonSum m hm R η N
        (α + (z : ℝ)) =
      higherOrderKernelFareyPoissonSum m hm R η N α := by
  unfold higherOrderKernelFareyPoissonSum
  apply Finset.sum_congr rfl
  intro p hp
  exact higherOrderKernelFareyPoissonTerm_int_periodic
    m hm η N (R : ℝ) α p z

/-- The full arithmetic Fourier transform is periodic under integer
translations, by its exact finite Farey--Poisson representation. -/
theorem higherOrderKernelArithmeticFourierInput_tsum_int_periodic
    (m : ℕ) (hm : 2 ≤ m) (η N : ℝ) (R : ℕ)
    (α : ℝ) (z : ℤ)
    (hη : 0 < η) (hN : 0 < N) :
    (∑' n : ℤ,
      higherOrderKernelArithmeticFourierInput m η N R
        (α + (z : ℝ)) n) =
      ∑' n : ℤ,
        higherOrderKernelArithmeticFourierInput m η N R α n := by
  rw [higherOrderKernelArithmeticFourierInput_tsum_eq_fareyPoissonSum
        m hm hη hN R (α + (z : ℝ)),
      higherOrderKernelArithmeticFourierInput_tsum_eq_fareyPoissonSum
        m hm hη hN R α]
  exact higherOrderKernelFareyPoissonSum_int_periodic
    m hm R η N α z

/-- The major-arc estimate on the torus, stated for a real lift.
The local real-coordinate theorem applies after translating the lift
by the integer supplied by the major-arc predicate. -/
theorem higherOrderKernel_major_arc_arithmetic_fourier_bound_of_lift_order
    (m : ℕ) (hm : 2 ≤ m) (A : ℕ) (hA : 1 < A)
    (η N α : ℝ) (R : ℕ)
    (hη : 0 < η) (hηle : η ≤ 1) (hR : 1 ≤ R)
    (hsize : 10 * (R : ℝ) ^ 2 ≤ η * N)
    (hmem : _root_.g4MajorArcLift R N α) :
    ∃ Cmain Ctail : ℝ, 0 ≤ Cmain ∧ 0 < Ctail ∧
      ‖(∑' n : ℤ,
          higherOrderKernelArithmeticFourierInput m η N R α n) - 1‖
        ≤ Cmain * η ^ (2 * m) +
          4 * (R : ℝ) ^ 2 *
            (Ctail /
              (((9 / 10 : ℝ) *
                (η * N / (R : ℝ) ^ 2)) ^ A)) := by
  obtain ⟨a₀, q₀, k, hq₀, hq₀R, ha₀, hcop₀, hdist⟩ := hmem
  let β : ℝ :=
    α - (a₀ : ℝ) / (q₀ : ℝ) - (k : ℝ)
  have hβ : |β| ≤ (R : ℝ) / ((q₀ : ℝ) * N) := by
    simpa [β] using hdist
  have hαlocal :
      α - (k : ℝ) = (a₀ : ℝ) / (q₀ : ℝ) + β := by
    dsimp [β]
    ring
  have hq₀Rreal : (q₀ : ℝ) ≤ (R : ℝ) := by
    exact_mod_cast hq₀R
  have hNpos : 0 < N := by
    have hR' : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    nlinarith [hsize, hR', hη]
  obtain ⟨Cmain, Ctail, hCmain, hCtail, hlocal⟩ :=
    higherOrderKernel_major_arc_arithmetic_fourier_bound_order
      m hm A hA η N (α - (k : ℝ)) β R a₀ q₀
      hq₀ ha₀ hcop₀ hη hηle hR hsize hq₀Rreal hβ hαlocal
  have hperiod :
      (∑' n : ℤ,
          higherOrderKernelArithmeticFourierInput m η N R α n) =
        ∑' n : ℤ,
          higherOrderKernelArithmeticFourierInput m η N R
            (α - (k : ℝ)) n := by
    have h := higherOrderKernelArithmeticFourierInput_tsum_int_periodic
      m hm η N R (α - (k : ℝ)) k hη hNpos
    have hk : α - (k : ℝ) + (k : ℝ) = α := by ring
    simpa only [hk] using h
  refine ⟨Cmain, Ctail, hCmain, hCtail, ?_⟩
  rw [hperiod]
  exact hlocal

/-- The uniform minor-arc estimate, explicitly restricted to the
complement of the major arcs. The proved bound in fact holds for every α. -/
theorem higherOrderKernel_minor_arc_arithmetic_fourier_bound_of_lift_order
    (m : ℕ) (hm : 2 ≤ m) (A : ℕ) (hA : 1 < A)
    (η N α : ℝ) (R : ℕ)
    (hη : 0 < η) (hN : 0 < N) (hR : 1 ≤ R)
    (hsize : 10 * (R : ℝ) ^ 2 ≤ η * N)
    (hminor : _root_.g4MinorArcLift R N α) :
    ∃ Cbase Ctail : ℝ, 0 < Cbase ∧ 0 < Ctail ∧
      ‖(∑' n : ℤ,
          higherOrderKernelArithmeticFourierInput m η N R α n)‖ ≤
        Cbase +
          4 * (R : ℝ) ^ 2 *
            (Ctail /
              (((1 / 2 : ℝ) *
                (η * N / (R : ℝ) ^ 2)) ^ A)) :=
  higherOrderKernel_minor_arc_arithmetic_fourier_bound_order
    m hm A hA η N α R hη hN hR hsize


/-- The general higher-order smoothing parameter
η = R^(-1/(4m)), written as the inverse of a positive real power. -/
noncomputable def higherOrderKernelEtaChoice (m R : ℕ) : ℝ :=
  (((R : ℝ) ^ (1 / (4 * (m : ℝ))))⁻¹)

/-- The general-m parameter is positive for every positive cutoff. -/
theorem higherOrderKernel_eta_choice_pos
    {m R : ℕ} (hR : 1 ≤ R) :
    0 < higherOrderKernelEtaChoice m R := by
  have hRpos : 0 < (R : ℝ) := by
    exact_mod_cast (show 0 < R by omega)
  unfold higherOrderKernelEtaChoice
  exact inv_pos.mpr (Real.rpow_pos_of_pos hRpos _)

/-- For m ≥ 2 and R ≥ 1, the selected smoothing parameter satisfies
the required upper bound η ≤ 1. -/
theorem higherOrderKernel_eta_choice_le_one
    {m R : ℕ} (hm : 2 ≤ m) (hR : 1 ≤ R) :
    higherOrderKernelEtaChoice m R ≤ 1 := by
  have hRreal : (1 : ℝ) ≤ (R : ℝ) := by
    exact_mod_cast hR
  have hRpos : 0 < (R : ℝ) := lt_of_lt_of_le (by norm_num) hRreal
  have hmpos : 0 < (m : ℝ) := by
    exact_mod_cast (show 0 < m by omega)
  have hexp : 0 < 1 / (4 * (m : ℝ)) := by positivity
  have hdenpos :
      0 < (R : ℝ) ^ (1 / (4 * (m : ℝ))) :=
    Real.rpow_pos_of_pos hRpos _
  have hden :
      1 ≤ (R : ℝ) ^ (1 / (4 * (m : ℝ))) :=
    Real.one_le_rpow hRreal hexp.le
  have hfrac :
      1 / ((R : ℝ) ^ (1 / (4 * (m : ℝ)))) ≤ 1 :=
    (div_le_one₀ hdenpos).2 hden
  simpa [higherOrderKernelEtaChoice, one_div] using hfrac

/-- The selected η makes R²/η exactly R^(2+1/(4m)). -/
theorem higherOrderKernel_eta_scaled_R_rpow
    {m R : ℕ} (hR : 1 ≤ R) :
    (R : ℝ) ^ 2 / higherOrderKernelEtaChoice m R =
      (R : ℝ) ^ ((2 : ℝ) + 1 / (4 * (m : ℝ))) := by
  have hRpos : 0 < (R : ℝ) := by
    exact_mod_cast (show 0 < R by omega)
  unfold higherOrderKernelEtaChoice
  rw [div_eq_mul_inv]
  simp only [inv_inv]
  rw [← Real.rpow_natCast]
  rw [← Real.rpow_add hRpos]
  norm_num

/-- With η = R^(-1/(4m)), the analytic size condition
10 R² ≤ ηN is equivalent to 10 R^(2+1/(4m)) ≤ N. -/
theorem higherOrderKernel_eta_choice_size_iff
    {m R : ℕ} {N : ℝ} (hR : 1 ≤ R) :
    10 * (R : ℝ) ^ 2 ≤ higherOrderKernelEtaChoice m R * N ↔
      10 * (R : ℝ) ^ ((2 : ℝ) + 1 / (4 * (m : ℝ))) ≤ N := by
  have hηpos : 0 < higherOrderKernelEtaChoice m R :=
    higherOrderKernel_eta_choice_pos (m := m) (R := R) hR
  have hscale := higherOrderKernel_eta_scaled_R_rpow (m := m) (R := R) hR
  constructor
  · intro h
    have hmul :
        10 * (R : ℝ) ^ 2 ≤ N * higherOrderKernelEtaChoice m R := by
      nlinarith [h]
    have hdiv :
        (10 * (R : ℝ) ^ 2) / higherOrderKernelEtaChoice m R ≤ N :=
      (div_le_iff₀ hηpos).2 hmul
    calc
      10 * (R : ℝ) ^ ((2 : ℝ) + 1 / (4 * (m : ℝ))) =
          (10 * (R : ℝ) ^ 2) / higherOrderKernelEtaChoice m R := by
            rw [← hscale]
            ring
      _ ≤ N := hdiv
  · intro h
    have hdiv :
        (10 * (R : ℝ) ^ 2) / higherOrderKernelEtaChoice m R ≤ N := by
      calc
        (10 * (R : ℝ) ^ 2) / higherOrderKernelEtaChoice m R =
            10 * ((R : ℝ) ^ 2 / higherOrderKernelEtaChoice m R) := by ring
        _ = 10 * (R : ℝ) ^ ((2 : ℝ) + 1 / (4 * (m : ℝ))) := by
          rw [hscale]
        _ ≤ N := h
    have hmul :
        10 * (R : ℝ) ^ 2 ≤ N * higherOrderKernelEtaChoice m R :=
      (div_le_iff₀ hηpos).1 hdiv
    nlinarith [hmul]

/-- Under the general-m parameter choice, the leading major-arc
error η^(2m) is exactly R^(-1/2). -/
theorem higherOrderKernel_eta_choice_even_power
    {m R : ℕ} (hm : 2 ≤ m) (hR : 1 ≤ R) :
    higherOrderKernelEtaChoice m R ^ (2 * m) =
      ((R : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
  have hRpos : 0 < (R : ℝ) := by
    exact_mod_cast (show 0 < R by omega)
  have hmpos : 0 < (m : ℝ) := by
    exact_mod_cast (show 0 < m by omega)
  have hexp :
      (1 / (4 * (m : ℝ))) * ((2 * m : ℕ) : ℝ) =
        (1 / 2 : ℝ) := by
    push_cast
    field_simp [ne_of_gt hmpos]
    <;> ring
  have hpower :
      ((R : ℝ) ^ (1 / (4 * (m : ℝ)))) ^ (2 * m) =
        (R : ℝ) ^ (1 / 2 : ℝ) := by
    calc
      ((R : ℝ) ^ (1 / (4 * (m : ℝ)))) ^ (2 * m) =
          ((R : ℝ) ^ (1 / (4 * (m : ℝ)))) ^
            ((2 * m : ℕ) : ℝ) := by
              rw [← Real.rpow_natCast]
      _ = (R : ℝ) ^
            ((1 / (4 * (m : ℝ))) * ((2 * m : ℕ) : ℝ)) := by
              rw [← Real.rpow_mul (le_of_lt hRpos)]
      _ = (R : ℝ) ^ (1 / 2 : ℝ) := by rw [hexp]
  calc
    higherOrderKernelEtaChoice m R ^ (2 * m) =
        (((R : ℝ) ^ (1 / (4 * (m : ℝ)))) ^ (2 * m))⁻¹ := by
          simp [higherOrderKernelEtaChoice, inv_pow]
    _ = ((R : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by rw [hpower]

/-! ### The asymptotic power-parameter regime -/

/-- For 0 < θ < 4m/(8m+1), the explicit threshold
N₀ = 10^(1/(1-θ(2+1/(4m)))) gives
1 ≤ N^θ and 10(N^θ)^(2+1/(4m)) ≤ N. -/
theorem higherOrderKernel_power_parameter_condition_of_large
    (m : ℕ) (hm : 2 ≤ m) (θ N : ℝ)
    (hθpos : 0 < θ)
    (hθlt : θ < (4 * (m : ℝ)) / (8 * (m : ℝ) + 1))
    (hNlarge :
      (10 : ℝ) ^ (1 /
        (1 - θ * (2 + 1 / (4 * (m : ℝ))))) ≤ N) :
    1 ≤ N ^ θ ∧
      10 * (N ^ θ) ^ ((2 : ℝ) + 1 / (4 * (m : ℝ))) ≤ N := by
  have hmpos : 0 < (m : ℝ) := by
    exact_mod_cast (show 0 < m by omega)
  let p : ℝ := 2 + 1 / (4 * (m : ℝ))
  have hp_eq :
      p = (8 * (m : ℝ) + 1) / (4 * (m : ℝ)) := by
    dsimp [p]
    field_simp [ne_of_gt hmpos]
    <;> ring
  have hthetaMul :
      θ * (8 * (m : ℝ) + 1) < 4 * (m : ℝ) :=
    (lt_div_iff₀ (by positivity : 0 < 8 * (m : ℝ) + 1)).1 hθlt
  have hθp : θ * p < 1 := by
    rw [hp_eq]
    calc
      θ * ((8 * (m : ℝ) + 1) / (4 * (m : ℝ))) =
          (θ * (8 * (m : ℝ) + 1)) / (4 * (m : ℝ)) := by ring
      _ < 1 :=
        (div_lt_iff₀ (by positivity : 0 < 4 * (m : ℝ))).2
          (by simpa using hthetaMul)
  let δ : ℝ := 1 - θ * p
  have hδ : 0 < δ := by
    dsimp [δ]
    linarith
  have hN₀gt1 : 1 < (10 : ℝ) ^ (1 / δ) :=
    Real.one_lt_rpow (by norm_num) (by positivity)
  have hNlarge' :
      (10 : ℝ) ^ (1 / δ) ≤ N := by
    simpa [δ, p] using hNlarge
  have hNpos : 0 < N :=
    lt_of_lt_of_le (by positivity) hNlarge'
  have hNgt1 : 1 < N :=
    lt_of_lt_of_le hN₀gt1 hNlarge'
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
          hNlarge' hδ.le
  have hsum : θ * p + δ = 1 := by
    dsimp [δ]
    ring
  have hfactor : N ^ (θ * p) * N ^ δ = N := by
    rw [← Real.rpow_add hNpos]
    rw [hsum]
    simp
  have hmain : 10 * N ^ (θ * p) ≤ N := by
    calc
      10 * N ^ (θ * p) = N ^ (θ * p) * 10 := by ring
      _ ≤ N ^ (θ * p) * N ^ δ :=
        mul_le_mul_of_nonneg_left h10le
          (le_of_lt (Real.rpow_pos_of_pos hNpos _))
      _ = N := hfactor
  have hscaled :
      10 * (N ^ θ) ^ p ≤ N := by
    calc
      10 * (N ^ θ) ^ p = 10 * N ^ (θ * p) := by
        rw [← Real.rpow_mul (le_of_lt hNpos) θ p]
      _ ≤ N := hmain
  refine ⟨Real.one_le_rpow hNgt1.le hθpos.le, ?_⟩
  simpa [p] using hscaled

/-- For every fixed 0 < θ < 4m/(8m+1), the general-m
power-parameter inequalities hold for all sufficiently large N. -/
theorem higherOrderKernel_power_parameter_condition_eventually
    (m : ℕ) (hm : 2 ≤ m) (θ : ℝ)
    (hθpos : 0 < θ)
    (hθlt : θ < (4 * (m : ℝ)) / (8 * (m : ℝ) + 1)) :
    ∃ N₀ : ℝ, 0 < N₀ ∧
      ∀ N : ℝ, N₀ ≤ N →
        1 ≤ N ^ θ ∧
          10 * (N ^ θ) ^ ((2 : ℝ) + 1 / (4 * (m : ℝ))) ≤ N := by
  refine
    ⟨(10 : ℝ) ^ (1 /
      (1 - θ * (2 + 1 / (4 * (m : ℝ))))), by positivity, ?_⟩
  intro N hNlarge
  exact higherOrderKernel_power_parameter_condition_of_large
    m hm θ N hθpos hθlt hNlarge

/-- The general-m power condition remains valid for an integer
Farey cutoff R no larger than the real scale N^θ. -/
theorem higherOrderKernel_power_parameter_condition_of_cutoff_le
    (m : ℕ) (hm : 2 ≤ m) (θ N : ℝ) (R : ℕ)
    (hθpos : 0 < θ)
    (hθlt : θ < (4 * (m : ℝ)) / (8 * (m : ℝ) + 1))
    (hNlarge :
      (10 : ℝ) ^ (1 /
        (1 - θ * (2 + 1 / (4 * (m : ℝ))))) ≤ N)
    (hRle : (R : ℝ) ≤ N ^ θ) :
    10 * (R : ℝ) ^ ((2 : ℝ) + 1 / (4 * (m : ℝ))) ≤ N := by
  have hRpow :
      (R : ℝ) ^ ((2 : ℝ) + 1 / (4 * (m : ℝ))) ≤
        (N ^ θ) ^ ((2 : ℝ) + 1 / (4 * (m : ℝ))) :=
    Real.rpow_le_rpow (by positivity) hRle (by positivity)
  have hNpow :=
    (higherOrderKernel_power_parameter_condition_of_large
      m hm θ N hθpos hθlt hNlarge).2
  calc
    10 * (R : ℝ) ^ ((2 : ℝ) + 1 / (4 * (m : ℝ))) ≤
        10 * (N ^ θ) ^ ((2 : ℝ) + 1 / (4 * (m : ℝ))) :=
      mul_le_mul_of_nonneg_left hRpow (by norm_num)
    _ ≤ N := hNpow

/-- The final parameter choice supplies all side conditions needed
by the higher-order major- and minor-arc estimates. -/
theorem higherOrderKernel_power_parameter_size_condition
    (m : ℕ) (hm : 2 ≤ m) (θ N : ℝ) (R : ℕ)
    (hθpos : 0 < θ)
    (hθlt : θ < (4 * (m : ℝ)) / (8 * (m : ℝ) + 1))
    (hNlarge :
      (10 : ℝ) ^ (1 /
        (1 - θ * (2 + 1 / (4 * (m : ℝ))))) ≤ N)
    (hR : 1 ≤ R)
    (hRle : (R : ℝ) ≤ N ^ θ) :
    0 < higherOrderKernelEtaChoice m R ∧
      higherOrderKernelEtaChoice m R ≤ 1 ∧
      10 * (R : ℝ) ^ 2 ≤ higherOrderKernelEtaChoice m R * N := by
  have hRpow :=
    higherOrderKernel_power_parameter_condition_of_cutoff_le
      m hm θ N R hθpos hθlt hNlarge hRle
  have hηpos := higherOrderKernel_eta_choice_pos (m := m) (R := R) hR
  have hηle := higherOrderKernel_eta_choice_le_one hm hR
  have hsize :
      10 * (R : ℝ) ^ 2 ≤ higherOrderKernelEtaChoice m R * N :=
    (higherOrderKernel_eta_choice_size_iff hR).2 hRpow
  exact ⟨hηpos, hηle, hsize⟩

/-- A concrete integer cutoff is obtained by taking
R = floor(N^θ). It satisfies 1 ≤ R ≤ N^θ and all analytic
side conditions from the final general-m parameter regime. -/
theorem higherOrderKernel_power_parameter_floor_cutoff
    (m : ℕ) (hm : 2 ≤ m) (θ N : ℝ)
    (hθpos : 0 < θ)
    (hθlt : θ < (4 * (m : ℝ)) / (8 * (m : ℝ) + 1))
    (hNlarge :
      (10 : ℝ) ^ (1 /
        (1 - θ * (2 + 1 / (4 * (m : ℝ))))) ≤ N) :
    ∃ R : ℕ, 1 ≤ R ∧ (R : ℝ) ≤ N ^ θ ∧
      0 < higherOrderKernelEtaChoice m R ∧
      higherOrderKernelEtaChoice m R ≤ 1 ∧
      10 * (R : ℝ) ^ 2 ≤ higherOrderKernelEtaChoice m R * N := by
  have hNtheta :=
    (higherOrderKernel_power_parameter_condition_of_large
      m hm θ N hθpos hθlt hNlarge).1
  let R : ℕ := Nat.floor (N ^ θ)
  have hRpos : 0 < R := by
    dsimp [R]
    exact Nat.floor_pos.mpr hNtheta
  have hR : 1 ≤ R := by omega
  have hNpos : 0 < N := by
    have hthreshold :
        0 < (10 : ℝ) ^ (1 /
          (1 - θ * (2 + 1 / (4 * (m : ℝ))))) :=
      Real.rpow_pos_of_pos (by norm_num) _
    exact lt_of_lt_of_le hthreshold hNlarge
  have hRle : (R : ℝ) ≤ N ^ θ := by
    dsimp [R]
    exact Nat.floor_le (Real.rpow_nonneg (le_of_lt hNpos) θ)
  obtain ⟨hηpos, hηle, hsize⟩ :=
    higherOrderKernel_power_parameter_size_condition
      m hm θ N R hθpos hθlt hNlarge hR hRle
  exact ⟨R, hR, hRle, hηpos, hηle, hsize⟩


/-- Major-arc estimate with η selected by the final general-m
power-parameter regime. -/
theorem higherOrderKernel_power_parameter_major_arc_bound_order
    (m : ℕ) (hm : 2 ≤ m) (A : ℕ) (hA : 1 < A)
    (θ N α β : ℝ) (R : ℕ) (a₀ q₀ : ℕ)
    (hθpos : 0 < θ)
    (hθlt : θ < (4 * (m : ℝ)) / (8 * (m : ℝ) + 1))
    (hNlarge :
      (10 : ℝ) ^ (1 /
        (1 - θ * (2 + 1 / (4 * (m : ℝ))))) ≤ N)
    (hR : 1 ≤ R)
    (hRle : (R : ℝ) ≤ N ^ θ)
    (hq₀ : 0 < q₀) (ha₀ : a₀ < q₀)
    (hcop₀ : Nat.Coprime a₀ q₀)
    (hq₀R : (q₀ : ℝ) ≤ R)
    (hβ : |β| ≤ (R : ℝ) / ((q₀ : ℝ) * N))
    (hα : α = (a₀ : ℝ) / (q₀ : ℝ) + β) :
    ∃ Cmain Ctail : ℝ, 0 ≤ Cmain ∧ 0 < Ctail ∧
      ‖(∑' n : ℤ,
          higherOrderKernelArithmeticFourierInput m
            (higherOrderKernelEtaChoice m R) N R α n) - 1‖
        ≤ Cmain * (higherOrderKernelEtaChoice m R) ^ (2 * m) +
          4 * (R : ℝ) ^ 2 *
            (Ctail /
              (((9 / 10 : ℝ) *
                (higherOrderKernelEtaChoice m R * N / (R : ℝ) ^ 2)) ^ A)) := by
  obtain ⟨hηpos, hηle, hsize⟩ :=
    higherOrderKernel_power_parameter_size_condition
      m hm θ N R hθpos hθlt hNlarge hR hRle
  exact higherOrderKernel_major_arc_arithmetic_fourier_bound_order
    m hm A hA (higherOrderKernelEtaChoice m R) N α β R a₀ q₀
    hq₀ ha₀ hcop₀ hηpos hηle hR hsize hq₀R hβ hα

/-- Uniform minor-arc estimate with η selected by the final general-m
power-parameter regime. -/
theorem higherOrderKernel_power_parameter_minor_arc_bound_order
    (m : ℕ) (hm : 2 ≤ m) (A : ℕ) (hA : 1 < A)
    (θ N α : ℝ) (R : ℕ)
    (hθpos : 0 < θ)
    (hθlt : θ < (4 * (m : ℝ)) / (8 * (m : ℝ) + 1))
    (hNlarge :
      (10 : ℝ) ^ (1 /
        (1 - θ * (2 + 1 / (4 * (m : ℝ))))) ≤ N)
    (hR : 1 ≤ R)
    (hRle : (R : ℝ) ≤ N ^ θ) :
    ∃ Cbase Ctail : ℝ, 0 < Cbase ∧ 0 < Ctail ∧
      ‖(∑' n : ℤ,
          higherOrderKernelArithmeticFourierInput m
            (higherOrderKernelEtaChoice m R) N R α n)‖ ≤
        Cbase +
          4 * (R : ℝ) ^ 2 *
            (Ctail /
              (((1 / 2 : ℝ) *
                (higherOrderKernelEtaChoice m R * N / (R : ℝ) ^ 2)) ^ A)) := by
  obtain ⟨hηpos, hηle, hsize⟩ :=
    higherOrderKernel_power_parameter_size_condition
      m hm θ N R hθpos hθlt hNlarge hR hRle
  have hNpos : 0 < N := by
    have hthreshold :
        0 < (10 : ℝ) ^ (1 /
          (1 - θ * (2 + 1 / (4 * (m : ℝ))))) :=
      Real.rpow_pos_of_pos (by norm_num) _
    exact lt_of_lt_of_le hthreshold hNlarge
  exact higherOrderKernel_minor_arc_arithmetic_fourier_bound_order
    m hm A hA (higherOrderKernelEtaChoice m R) N α R
    hηpos hNpos hR hsize

/-- The final general-m parameter regime yields the major-arc
approximation for every real lift of a torus major-arc point. -/
theorem higherOrderKernel_power_parameter_major_arc_bound_of_lift_order
    (m : ℕ) (hm : 2 ≤ m) (A : ℕ) (hA : 1 < A)
    (θ N α : ℝ) (R : ℕ)
    (hθpos : 0 < θ)
    (hθlt : θ < (4 * (m : ℝ)) / (8 * (m : ℝ) + 1))
    (hNlarge :
      (10 : ℝ) ^ (1 /
        (1 - θ * (2 + 1 / (4 * (m : ℝ))))) ≤ N)
    (hR : 1 ≤ R)
    (hRle : (R : ℝ) ≤ N ^ θ)
    (hmem : _root_.g4MajorArcLift R N α) :
    ∃ Cmain Ctail : ℝ, 0 ≤ Cmain ∧ 0 < Ctail ∧
      ‖(∑' n : ℤ,
          higherOrderKernelArithmeticFourierInput m
            (higherOrderKernelEtaChoice m R) N R α n) - 1‖
        ≤ Cmain * (higherOrderKernelEtaChoice m R) ^ (2 * m) +
          4 * (R : ℝ) ^ 2 *
            (Ctail /
              (((9 / 10 : ℝ) *
                (higherOrderKernelEtaChoice m R * N / (R : ℝ) ^ 2)) ^ A)) := by
  obtain ⟨hηpos, hηle, hsize⟩ :=
    higherOrderKernel_power_parameter_size_condition
      m hm θ N R hθpos hθlt hNlarge hR hRle
  exact higherOrderKernel_major_arc_arithmetic_fourier_bound_of_lift_order
    m hm A hA (higherOrderKernelEtaChoice m R) N α R
    hηpos hηle hR hsize hmem

/-- The final general-m parameter regime yields the uniform
minor-arc estimate on the complement of the torus major arcs. -/
theorem higherOrderKernel_power_parameter_minor_arc_bound_of_lift_order
    (m : ℕ) (hm : 2 ≤ m) (A : ℕ) (hA : 1 < A)
    (θ N α : ℝ) (R : ℕ)
    (hθpos : 0 < θ)
    (hθlt : θ < (4 * (m : ℝ)) / (8 * (m : ℝ) + 1))
    (hNlarge :
      (10 : ℝ) ^ (1 /
        (1 - θ * (2 + 1 / (4 * (m : ℝ))))) ≤ N)
    (hR : 1 ≤ R)
    (hRle : (R : ℝ) ≤ N ^ θ)
    (hminor : _root_.g4MinorArcLift R N α) :
    ∃ Cbase Ctail : ℝ, 0 < Cbase ∧ 0 < Ctail ∧
      ‖(∑' n : ℤ,
          higherOrderKernelArithmeticFourierInput m
            (higherOrderKernelEtaChoice m R) N R α n)‖ ≤
        Cbase +
          4 * (R : ℝ) ^ 2 *
            (Ctail /
              (((1 / 2 : ℝ) *
                (higherOrderKernelEtaChoice m R * N / (R : ℝ) ^ 2)) ^ A)) := by
  obtain ⟨hηpos, hηle, hsize⟩ :=
    higherOrderKernel_power_parameter_size_condition
      m hm θ N R hθpos hθlt hNlarge hR hRle
  have hNpos : 0 < N := by
    have hthreshold :
        0 < (10 : ℝ) ^ (1 /
          (1 - θ * (2 + 1 / (4 * (m : ℝ))))) :=
      Real.rpow_pos_of_pos (by norm_num) _
    exact lt_of_lt_of_le hthreshold hNlarge
  exact higherOrderKernel_minor_arc_arithmetic_fourier_bound_of_lift_order
    m hm A hA (higherOrderKernelEtaChoice m R) N α R
    hηpos hNpos hR hsize hminor


/-- The admissible exponent in Note 0002 converges to one half as
the cancellation order m tends to infinity. -/
theorem higherOrderKernel_parameter_exponent_tendsto :
    Tendsto
      (fun m : ℕ =>
        (4 * (m : ℝ)) / (8 * (m : ℝ) + 1))
      atTop (𝓝 (1 / 2 : ℝ)) := by
  have h :=
    tendsto_add_mul_div_add_mul_atTop_nhds
      (0 : ℝ) (1 : ℝ) (4 : ℝ) (d := (8 : ℝ))
      (by norm_num : (8 : ℝ) ≠ 0)
  have hfun :
      (fun m : ℕ =>
        (4 * (m : ℝ)) / (8 * (m : ℝ) + 1)) =
      (fun m : ℕ =>
        (0 + 4 * (m : ℝ)) / (1 + 8 * (m : ℝ))) := by
    funext m
    ring
  rw [hfun]
  have hlim : (1 / 2 : ℝ) = 4 / 8 := by norm_num
  rw [hlim]
  exact h


end Goldbach.Notes.Note0002
