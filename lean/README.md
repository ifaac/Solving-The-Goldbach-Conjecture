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

The GitHub Actions workflow uses `./lean/` as its working directory and runs
`lake build` there.

## Repository-wide note formalization

The complete note-by-note acceptance rules, 82-note inventory, status vocabulary,
and dependency-driven execution order are maintained in
[FORMALIZATION_STATUS.md](FORMALIZATION_STATUS.md).

A successful build validates only the Lean declarations it compiles. It does not
certify a research note unless that note's complete proof obligations are formalized
and included in the build. No complete PDF note is currently certified as fully
formalized.

## Last previously verified build

The last fully completed successful build before the new Note 0072 module was added is
[Lean CI run 46560031673](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/actions/runs/46560031673),
at commit
[c86a370](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/commit/c86a37072d41fdd18ab84b82d07ea2c8d2f24b80).
Its `Build every formal proof` step completed with 18,256 Lake jobs.

That build certifies only the Lean source at that commit. It does not verify the
separate PDF/TeX arguments.

## Current formal coverage

- `Goldbach/UpperTail/Arithmetic.lean` proves:
  - positivity of a positive integer strictly below a prime not being divisible by it;
  - the prime-divisibility consequences of a product collision;
  - the rigid-diagonal product-collision conclusion;
  - positivity of the real upper-tail denominator under its stated inequalities.

- `Goldbach/UpperTail/KernelAlgebra.lean` proves:
  - additivity and integer dilation of the additive character;
  - reciprocal-phase factorization;
  - Laplace-exponent separation;
  - denominator substitution and its converse;
  - the real-part and sine-projection identities;
  - the finite geometric-sum identity;
  - the exact finite upper-tail geometric-kernel identity;
  - the algebraic pole-sign conversion.

These are verified building blocks, not complete analytic estimates.

## Initial Note 0072 formalization

`Goldbach/Notes/Note0072.lean` now contains the supporting theorem
`no_short_cofactor_representation`. It formalizes the elementary fact that
cofactors bounded by a common cutoff cannot produce a linear-form value larger
than the corresponding cutoff bound.

This is only the elementary support contradiction used in Section 2 of Note 0072.
It does not yet formalize the reciprocal-residue converse, Fourier decomposition,
geometric-kernel magnitude bounds, Chebyshev prime sums, the two prime-pair
summations, or the final sublinear estimate. The new module remains **pending CI**
until the current build reports success.

## Remaining formalization

The complete low-prime-pair estimate in Note 0072 is not yet a Lean theorem.
Neither are the RH cofactor/Mertens estimates, prime-sum replacement errors,
analytic pole expansion, three continuous-region estimates, two-variable Abel
summation, or discrete prime-sampling errors in Notes 0075–0082.

The full upper-tail estimate and Goldbach remain unproved in this repository.

No RH/GRH or ratios hypothesis may be hidden in an axiom. Any such input must
either be imported from a compatible, formally verified development or remain an
explicit theorem hypothesis until proved.

No `sorry`, `admit`, or user-defined axiom is permitted.
