import Mathlib
import Goldbach.Notes.Note0001

/-!
# Research Note 0002: higher-order moment-cancelling kernels

This first module formalizes the interpolation spine of the note:
the equally spaced squared dilation nodes are distinct, the barycentric
weights are the evaluations at zero of the Lagrange basis, and those
weights reproduce evaluation at zero for every polynomial of degree
less than the number of nodes. The resulting weighted node-moment
cancellations through degree m-1 are proved explicitly below.

The higher moment formula, positivity of the central plateau, and the
uniform Fourier/major-arc/minor-arc estimates remain separate obligations.
-/

open Polynomial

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

end Goldbach.Notes.Note0002
