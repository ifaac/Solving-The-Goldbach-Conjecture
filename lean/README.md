# Goldbach formalization

All formal Lean proofs for this repository live in this directory.

## Required verification

Run every Lake command from this directory. From the repository root:

~~~sh
cd lean
lake update
lake exe cache get
lake build
~~~

The GitHub Actions workflow uses `lake-package-directory: ./lean` and
runs the same `lake build` command with `./lean/` as its working
directory.

## Current formal coverage

- `Goldbach/UpperTail/Arithmetic.lean`: proves the rigid-diagonal
  product-collision lemma. Under the prime and short-cofactor
  hypotheses, `b₁p₁=b₂p₂` forces `b₁=b₂` and `p₁=p₂`. It also
  proves positivity of the actual real upper-tail denominator from
  `n ≤ A*q`, `A ≤ a`, `q ≥ 0`, and `0 < b*p`.
- `Goldbach/UpperTail/KernelAlgebra.lean`: proves the exact
  additive-phase factorization, Laplace exponent separation,
  reciprocal substitution, denominator identity, the real-part
  vanishing of the zero-frequency pole, and the sine formula for the
  real projection of the oscillatory phase.

These are kernel-checked theorems, not numerical tests. The RH
Mertens estimate, prime number theorem error terms, bounded-variation
estimates, and the resulting (o(n)) Goldbach discrepancy are not
assumed as axioms and are not yet formalized. They must be added as
proved theorems or explicitly stated conditional hypotheses; they
must never be smuggled into the environment as unproved axioms.

No `sorry`, `admit`, or user-defined axiom is permitted.
