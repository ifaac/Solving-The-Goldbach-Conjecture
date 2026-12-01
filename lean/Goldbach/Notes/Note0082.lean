import Mathlib

/-!
# Research Note 0082: finite Abel summation identity

This module proves the exact one-dimensional finite summation-by-parts
identity used as the algebraic foundation of Section 3 of Note 0082.
It is not the analytic two-variable kernel estimate, the RH bound for
cofactor partial sums, nor the three-region derivative analysis.
-/

namespace Goldbach.Notes.Note0082

/-- The prefix sum of a sequence through index N. -/
def prefixSum (c : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (N + 1), c i

/--
Finite Abel summation: a weighted sum is expressed through prefix
sums and first differences of the weight.
-/
theorem finite_abel_summation (c f : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ Finset.range (N + 1), c i * f i) =
      prefixSum c N * f N +
        ∑ i ∈ Finset.range N,
          prefixSum c i * (f i - f (i + 1)) := by
  induction N with
  | zero =>
      simp [prefixSum]
  | succ N ih =>
      have hprefix :
          prefixSum c (N + 1) = prefixSum c N + c (N + 1) := by
        simp [prefixSum, Finset.sum_range_succ]
      calc
        (∑ i ∈ Finset.range ((N + 1) + 1), c i * f i) =
            (∑ i ∈ Finset.range (N + 1), c i * f i) +
              c (N + 1) * f (N + 1) := by
                rw [Finset.sum_range_succ]
        _ =
            prefixSum c (N + 1) * f (N + 1) +
              ∑ i ∈ Finset.range (N + 1),
                prefixSum c i * (f i - f (i + 1)) := by
                rw [ih, Finset.sum_range_succ, hprefix]
                ring

end Goldbach.Notes.Note0082
