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

The complete Note 0001 development passed the forbidden-placeholder/user-axiom
scan and **Build every formal proof** (`lake build`) in
[CI run 47162213160](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/actions/runs/47162213160),
which validated PR-head commit
[`d9f6871`](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/commit/d9f68712c1c26315f29295559e9930871c06af9f).
The exact Note 0001 source from that verified commit is now on `main` in merge
commit
[`77b105f`](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/commit/77b105f88a50f9f978500c7bc4b7bc0c4f2d3ece).
The push-triggered verification on the merge commit also passed in
[run 47162539378](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/actions/runs/47162539378).

The clean Note 0002 pull-request branch also passes the forbidden-placeholder/user-axiom
scan and full `lake build` in [PR CI run 47171878219](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/actions/runs/47171878219),
on commit [`f30f83c`](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/commit/f30f83c925f016186335c084275a77f74bbe5e48).
This is a PR-head verification, not yet a change merged to `main`.

The successful full build certifies the Lean declarations imported by
`Goldbach.lean` in the verified PR-head tree. It does not prove the strong
Goldbach conjecture or any research-note result that is not formalized in the
compiled Lean project.

## Current formal coverage

- `Goldbach/Notes/Note0001.lean` is **FORMALIZED**. It proves the explicit
  normalized compactly-supported smooth bump and fourth-order kernel; support,
  plateau, outer-annulus, mass and moment identities; the `L¹` and
  all-orders derivative bounds; scaled-moment change of variables; Schwartz
  Fourier decay and Taylor estimates; shifted Poisson summation and its
  uniform central-frequency approximation; the finite Ramanujan-weighted
  coefficient and reduced-residue/Farey–Poisson expansion; noncentral
  major/minor-arc decay; and the final major-arc and minor-arc Fourier bounds.

- `Goldbach/Notes/Note0002.lean` is **PARTIAL**. It proves the Lagrange
  interpolation identity for the equally spaced squared nodes, the exact
  first non-cancelled node moment, and defines the actual signed higher-order
  kernel as a finite combination of normalized dilates. The PR-head build
  verifies its smoothness, evenness, compact support, unit mass, cancellation
  of all lower positive even moments, and exact first surviving even moment.
  The central-plateau positivity and the Fourier/Poisson and major/minor-arc
  estimates have not yet been formalized.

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
0073–0082. Aside from Note 0001, no other complete note in the repository currently
meets the formalization acceptance standard.

No RH/GRH or ratios hypothesis may be hidden in an axiom. Any such input must
either be imported from a compatible, pinned, formally verified development or remain
an explicit theorem hypothesis until proved.

No `sorry`, `admit`, or user-defined axiom is permitted.
