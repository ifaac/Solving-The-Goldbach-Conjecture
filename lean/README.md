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

## Repository-wide mathematical audit

The [repository-wide audit](../REPOSITORY_AUDIT.md) inventories all 82 numbered notes,
README-only claims, external dependencies, rational certificates, verifier scripts,
and CI evidence. The separate [note formalization ledger](FORMALIZATION_STATUS.md)
tracks complete-note Lean status.

## Latest verified Lean build

The latest completed successful Lean build is
[CI run 46562333735](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/actions/runs/46562333735),
at commit
[`ddd263c`](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/commit/ddd263c0afcea4c8b41351322d37b83f2abe2a93).
The forbidden-placeholder/user-axiom scan and **Build every formal proof** step
succeeded; `lake build` completed all 18,258 Lake jobs.

This certifies the Lean declarations present in that commit only. It does not
verify any PDF/TeX research-note argument merely because the note uses a related
algebraic identity.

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

- `Goldbach/Notes/Note0072.lean` proves only the supporting lemma
  `no_short_cofactor_representation`: cofactors bounded by a common cutoff
  cannot produce a linear-form value larger than the corresponding cutoff bound.

These are supporting declarations, not complete research-note proofs. In particular,
the full Note 0072 low-prime-pair estimate is not a Lean theorem. The reciprocal-residue
converse, Fourier decomposition, geometric-kernel magnitude bounds, divisor-sum
estimate, Chebyshev prime sums, two prime-pair summations, and final sublinear limit
still need complete Lean formalization.

## Remaining formalization

Not yet formalized as complete Lean results are the RH cofactor/Mertens estimates,
prime-sum replacement errors, analytic pole expansion, three continuous-region
estimates, two-variable Abel summation, and discrete prime-sampling errors in Notes
0073–0082. No complete note in the repository currently meets the formalization
acceptance standard.

No RH/GRH or ratios hypothesis may be hidden in an axiom. Any such input must
either be imported from a compatible, pinned, formally verified development or remain
an explicit theorem hypothesis until proved.

No `sorry`, `admit`, or user-defined axiom is permitted.
