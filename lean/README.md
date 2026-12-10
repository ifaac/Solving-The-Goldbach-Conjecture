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

Note 0001 passed the forbidden-placeholder/user-axiom scan and full `lake build`
on `main` in [CI run 47162539378](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/actions/runs/47162539378),
on merge commit [`77b105f`](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/commit/77b105f88a50f9f978500c7bc4b7bc0c4f2d3ece).

Note 0002 passed the same scan and full pinned `lake build` on exact PR-head
commit [`3185535`](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/commit/31855359144a1d019049e688bfeb5af9883bedb8)
in [CI run 47217133062](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/actions/runs/47217133062).
Its Markdown check passed in [run 47217133472](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/actions/runs/47217133472).
The verified source was squash-merged into `main` as commit
[`e310d43`](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/commit/e310d4326961504569c586b84bd377708625daa3).
The post-merge `main` Lean verification also passed the forbidden-placeholder/user-axiom scan and full pinned `lake build` in [run 47218873221](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/actions/runs/47218873221) on commit [`407ce34`](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/commit/407ce347cb78b7c31acfe5078faf92dc5187e079).

A successful full build certifies the Lean declarations imported by
`Goldbach.lean` in the exact verified tree. It does not prove the strong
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

- `Goldbach/Notes/Note0002.lean` is **FORMALIZED**. It proves the squared-node
  ordering and Lagrange interpolation identities; exact mass, cancellation
  and first surviving moment; smoothness, evenness and compact support of the
  actual signed kernel; the resolvent identity, inverse-scale positivity,
  positive central plateau and sign change. It also proves the actual
  Schwartz Fourier transform, the order-`2m` Taylor estimate, arbitrary-order
  Fourier decay and exact frequency-shifted Poisson summation with uniform
  central and off-centre bounds. The arithmetic section proves the exact
  Ramanujan-weighted finite Farey--Poisson expansion, arbitrary-order
  major/minor-arc estimates and real-lift periodicity. Finally, it proves
  `η = R^(-1/(4m))`, the equivalent size condition, the floor cutoff,
  `0 < θ < 4m/(8m+1)`, and convergence of the exponent to `1/2`.
  The complete source passed the forbidden-placeholder/user-axiom scan and
  full `lake build` in [run 47217133062](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/actions/runs/47217133062)
  on verified PR-head commit [`3185535`](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/commit/31855359144a1d019049e688bfeb5af9883bedb8),
  then was merged to `main` in [`e310d43`](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/commit/e310d4326961504569c586b84bd377708625daa3).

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

- `Goldbach/Notes/Note0072.lean` contains supporting proofs for the short-cofactor
  contradiction, low-range numerator and complementary-gap inequalities, separated
  product gap, exact finite geometric-kernel identity, and the vanishing-reciprocal
  decomposition. It proves the additive-character unit norm, the trivial and
  reciprocal-distance finite-kernel bounds (including the unnormalised
  `pq / (2 * min L (pq - L))` form), the sine-chord lower bound, Chebyshev
  logarithmic prime sums, their weighted and nested variants, and the
  reciprocal-weighted near-square prime-pair majorant.

These are supporting declarations, not a complete research-note proof. The full
Note 0072 low-prime-pair estimate is not a Lean theorem. The reciprocal-residue
converse, full Fourier decomposition, divisor-sum estimate, bound for the
cofactor-weight sum and its insertion into the double sum, restricted prime-pair
aggregation, and final quantitative sublinear limit still need complete Lean
formalization.

## Remaining formalization

Not yet formalized as complete Lean results are the RH cofactor/Mertens estimates,
prime-sum replacement errors, analytic pole expansion, three continuous-region
estimates, two-variable Abel summation, and discrete prime-sampling errors in Notes
0073–0082. Aside from Notes 0001 and 0002, no other complete note in the repository currently
meets the formalization acceptance standard.

No RH/GRH or ratios hypothesis may be hidden in an axiom. Any such input must
either be imported from a compatible, pinned, formally verified development or remain
an explicit theorem hypothesis until proved.

No `sorry`, `admit`, or user-defined axiom is permitted.
