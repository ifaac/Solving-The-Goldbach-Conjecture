import Mathlib

/-!
# Research Note 0076: complementary divisor partition

This module proves the exact finite partition identity underlying
the complementary-divisor representation in Section 1 of Note 0076.
The arithmetic input that the full Möbius sum over divisors of an
integer greater than one is zero is kept as an explicit premise here;
the analytic RH estimates and modular-resonance bounds are separate.
-/

namespace Goldbach.Notes.Note0076

/--
Partition a finite divisor set into the terms at most U and the
terms greater than U. If the total sum is zero, the large-divisor
sum is the negative of the small-divisor sum.
-/
theorem finite_complementary_divisor_split
    (D : Finset ℕ) (U : ℕ) (μ : ℕ → ℤ)
    (htotal : (∑ d ∈ D, μ d) = 0) :
    (∑ d ∈ D.filter (fun d => U < d), μ d) =
      -(∑ d ∈ D.filter (fun d => d ≤ U), μ d) := by
  classical
  let Dlarge := D.filter (fun d => U < d)
  let Dsmall := D.filter (fun d => d ≤ U)
  have hdisj : Disjoint Dlarge Dsmall := by
    refine Finset.disjoint_left.mpr ?_
    intro d hdlarge hdsmall
    exact (not_lt_of_ge (Finset.mem_filter.mp hdsmall).2)
      (Finset.mem_filter.mp hdlarge).2
  have hunion : Dlarge ∪ Dsmall = D := by
    ext d
    constructor
    · intro hd
      rcases Finset.mem_union.mp hd with hlarge | hsmall
      · exact (Finset.mem_filter.mp hlarge).1
      · exact (Finset.mem_filter.mp hsmall).1
    · intro hd
      by_cases h : U < d
      · exact Finset.mem_union.mpr
          (Or.inl (Finset.mem_filter.mpr ⟨hd, h⟩))
      · have hsmall : d ≤ U := le_of_not_gt h
        exact Finset.mem_union.mpr
          (Or.inr (Finset.mem_filter.mpr ⟨hd, hsmall⟩))
  have hsum :
      (∑ d ∈ Dlarge, μ d) + (∑ d ∈ Dsmall, μ d) = 0 := by
    calc
      (∑ d ∈ Dlarge, μ d) + (∑ d ∈ Dsmall, μ d) =
          ∑ d ∈ Dlarge ∪ Dsmall, μ d := by
            rw [← Finset.sum_union hdisj]
      _ = ∑ d ∈ D, μ d := by rw [hunion]
      _ = 0 := htotal
  change (∑ d ∈ Dlarge, μ d) =
    -(∑ d ∈ Dsmall, μ d)
  linarith

/--
The divisor-specific form used for c_U(m). It makes the required
Möbius divisor-sum identity explicit rather than hiding it.
-/
theorem complementary_mobius_divisor_split
    (m U : ℕ) (μ : ℕ → ℤ)
    (hmobius : (∑ d ∈ Nat.divisors m, μ d) = 0) :
    (∑ d ∈ (Nat.divisors m).filter (fun d => U < d), μ d) =
      -(∑ d ∈ (Nat.divisors m).filter (fun d => d ≤ U), μ d) := by
  exact finite_complementary_divisor_split
    (Nat.divisors m) U μ hmobius

end Goldbach.Notes.Note0076
