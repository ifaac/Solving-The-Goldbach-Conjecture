import Mathlib

/-!
# Research Note 0068: induced-modulus arithmetic

This module formalizes the arithmetic inequality for the two induced
moduli in Section 3 of Note 0068. The parametrization of all rational
centres, the GRH additive-twist estimate, and the aggregate
low-induced-modulus contribution remain separate obligations.
-/

namespace Goldbach.Notes.Note0068

/-- The additive modulus induced by multiplying a rational point
by the integer u and reducing the resulting fraction. -/
def inducedModulus (q u : ℕ) : ℕ :=
  q / Nat.gcd q u

/--
If u and v are coprime, the product of their common divisors
with q divides q. This is the exact divisibility input behind
the lower bound for the product of the induced moduli.
-/
theorem gcd_product_divides_modulus
    {q u v : ℕ}
    (hcop : Nat.Coprime u v) :
    Nat.gcd q u * Nat.gcd q v ∣ q := by
  have hcop₁ : Nat.Coprime (Nat.gcd q u) v :=
    Nat.Coprime.of_dvd_left (Nat.gcd_dvd_right q u) hcop
  have hcop₂ : Nat.Coprime (Nat.gcd q u) (Nat.gcd q v) :=
    Nat.Coprime.of_dvd_right (Nat.gcd_dvd_right q v) hcop₁
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop₂
    (Nat.gcd_dvd_left q u) (Nat.gcd_dvd_left q v)

/--
For coprime u and v, the product of the induced moduli is at least q:
(q/(q,u)) (q/(q,v)) ≥ q. This is equation (3.2) of Note 0068.
-/
theorem induced_moduli_product_ge
    {q u v : ℕ}
    (hq : 0 < q)
    (hcop : Nat.Coprime u v) :
    q ≤ inducedModulus q u * inducedModulus q v := by
  let d₁ := Nat.gcd q u
  let d₂ := Nat.gcd q v
  have hd₁q : d₁ ∣ q := by
    exact Nat.gcd_dvd_left q u
  have hd₂q : d₂ ∣ q := by
    exact Nat.gcd_dvd_left q v
  have hprod : d₁ * d₂ ∣ q := by
    exact gcd_product_divides_modulus hcop
  have hd₁pos : 0 < d₁ := by
    dsimp [d₁]
    exact Nat.gcd_pos_of_pos_left _ hq
  have hd₂pos : 0 < d₂ := by
    dsimp [d₂]
    exact Nat.gcd_pos_of_pos_left _ hq
  have hprodpos : 0 < d₁ * d₂ := Nat.mul_pos hd₁pos hd₂pos
  have hprodle : d₁ * d₂ ≤ q := Nat.le_of_dvd hq hprod
  have hquotpos : 0 < q / (d₁ * d₂) :=
    Nat.div_pos hprodle hprodpos
  have hquotge : 1 ≤ q / (d₁ * d₂) :=
    Nat.succ_le_iff.mpr hquotpos
  have hmul : q * 1 ≤ q * (q / (d₁ * d₂)) :=
    Nat.mul_le_mul_left q hquotge
  have hquotprod :
      q / d₁ * (q / d₂) = q * (q / (d₁ * d₂)) := by
    calc
      q / d₁ * (q / d₂) = q * q / (d₁ * d₂) :=
        Nat.div_mul_div_comm hd₁q hd₂q
      _ = q * (q / (d₁ * d₂)) :=
        Nat.mul_div_assoc q hprod
  have hresult : q ≤ q / d₁ * (q / d₂) := by
    calc
      q = q * 1 := by simp
      _ ≤ q * (q / (d₁ * d₂)) := hmul
      _ = q / d₁ * (q / d₂) := hquotprod.symm
  simpa [inducedModulus, d₁, d₂] using hresult

end Goldbach.Notes.Note0068
