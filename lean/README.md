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



## Repository-wide note formalization

The complete note-by-note acceptance rules, 82-note inventory, status vocabulary, and
dependency-driven execution order are maintained in
[FORMALIZATION_STATUS.md](FORMALIZATION_STATUS.md). A successful build validates only the
Lean declarations it compiles; it does not certify a research note unless that note's
complete proof obligations are formalized and included in the build. No complete PDF note
is currently certified as fully formalized.

## Latest verified build

The [Lean CI run on 1 December 2026](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/actions/runs/46560031673)
built the project successfully at commit
[`c86a370`](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/commit/c86a37072d41fdd18ab84b82d07ea2c8d2f24b80).
The `Build every formal proof` step completed successfully:
`Build completed successfully (18256 jobs).`

This confirms that the Lean declarations present in that commit compile
under the pinned Lean 4.36.0 / Mathlib v4.36.0 toolchain. It does not
verify the separate PDF/TeX research-note arguments.

## Current formal coverage

- `Goldbach/UpperTail/Arithmetic.lean`:
  - proves `not_dvd_of_pos_lt`;
  - proves that a product collision forces each relevant prime factor
    to divide the opposite factor;
  - proves the rigid-diagonal conclusion
    `product_collision_is_diagonal`;
  - proves positivity of the real upper-tail denominator from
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



## Repository-wide note formalization

The complete note-by-note acceptance rules, 82-note inventory, status vocabulary, and
dependency-driven execution order are maintained in
[FORMALIZATION_STATUS.md](FORMALIZATION_STATUS.md). A successful build validates only the
Lean declarations it compiles; it does not certify a research note unless that note's
complete proof obligations are formalized and included in the build. No complete PDF note
is currently certified as fully formalized.

## Latest verified build

The [Lean CI run on 1 December 2026](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/actions/runs/46560031673)
built the project successfully at commit
[`c86a370`](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/commit/c86a37072d41fdd18ab84b82d07ea2c8d2f24b80).
The `Build every formal proof` step completed successfully:
`Build completed successfully (18256 jobs).`

This confirms that the Lean declarations present in that commit compile
under the pinned Lean 4.36.0 / Mathlib v4.36.0 toolchain. It does not
verify the separate PDF/TeX research-note arguments.

## Current formal coverage

- `Goldbach/UpperTail/Arithmetic.lean`:
  - proves `not_dvd_of_pos_lt`;
  - proves that a product collision forces each relevant prime factor
    to divide the opposite factor;
  - proves the rigid-diagonal conclusion
    `product_collision_is_diagonal`;
  - proves positivity of the real upper-tail denominator from
    n \leq A q`$, # Goldbach formalization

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



## Repository-wide note formalization

The complete note-by-note acceptance rules, 82-note inventory, status vocabulary, and
dependency-driven execution order are maintained in
[FORMALIZATION_STATUS.md](FORMALIZATION_STATUS.md). A successful build validates only the
Lean declarations it compiles; it does not certify a research note unless that note's
complete proof obligations are formalized and included in the build. No complete PDF note
is currently certified as fully formalized.

## Latest verified build

The [Lean CI run on 1 December 2026](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/actions/runs/46560031673)
built the project successfully at commit
[`c86a370`](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/commit/c86a37072d41fdd18ab84b82d07ea2c8d2f24b80).
The `Build every formal proof` step completed successfully:
`Build completed successfully (18256 jobs).`

This confirms that the Lean declarations present in that commit compile
under the pinned Lean 4.36.0 / Mathlib v4.36.0 toolchain. It does not
verify the separate PDF/TeX research-note arguments.

## Current formal coverage

- `Goldbach/UpperTail/Arithmetic.lean`:
  - proves `not_dvd_of_pos_lt`;
  - proves that a product collision forces each relevant prime factor
    to divide the opposite factor;
  - proves the rigid-diagonal conclusion
    `product_collision_is_diagonal`;
  - proves positivity of the real upper-tail denominator from
    A \leq a`$, # Goldbach formalization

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



## Repository-wide note formalization

The complete note-by-note acceptance rules, 82-note inventory, status vocabulary, and
dependency-driven execution order are maintained in
[FORMALIZATION_STATUS.md](FORMALIZATION_STATUS.md). A successful build validates only the
Lean declarations it compiles; it does not certify a research note unless that note's
complete proof obligations are formalized and included in the build. No complete PDF note
is currently certified as fully formalized.

## Latest verified build

The [Lean CI run on 1 December 2026](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/actions/runs/46560031673)
built the project successfully at commit
[`c86a370`](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/commit/c86a37072d41fdd18ab84b82d07ea2c8d2f24b80).
The `Build every formal proof` step completed successfully:
`Build completed successfully (18256 jobs).`

This confirms that the Lean declarations present in that commit compile
under the pinned Lean 4.36.0 / Mathlib v4.36.0 toolchain. It does not
verify the separate PDF/TeX research-note arguments.

## Current formal coverage

- `Goldbach/UpperTail/Arithmetic.lean`:
  - proves `not_dvd_of_pos_lt`;
  - proves that a product collision forces each relevant prime factor
    to divide the opposite factor;
  - proves the rigid-diagonal conclusion
    `product_collision_is_diagonal`;
  - proves positivity of the real upper-tail denominator from
    q \geq 0`$, and # Goldbach formalization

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



## Repository-wide note formalization

The complete note-by-note acceptance rules, 82-note inventory, status vocabulary, and
dependency-driven execution order are maintained in
[FORMALIZATION_STATUS.md](FORMALIZATION_STATUS.md). A successful build validates only the
Lean declarations it compiles; it does not certify a research note unless that note's
complete proof obligations are formalized and included in the build. No complete PDF note
is currently certified as fully formalized.

## Latest verified build

The [Lean CI run on 1 December 2026](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/actions/runs/46560031673)
built the project successfully at commit
[`c86a370`](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/commit/c86a37072d41fdd18ab84b82d07ea2c8d2f24b80).
The `Build every formal proof` step completed successfully:
`Build completed successfully (18256 jobs).`

This confirms that the Lean declarations present in that commit compile
under the pinned Lean 4.36.0 / Mathlib v4.36.0 toolchain. It does not
verify the separate PDF/TeX research-note arguments.

## Current formal coverage

- `Goldbach/UpperTail/Arithmetic.lean`:
  - proves `not_dvd_of_pos_lt`;
  - proves that a product collision forces each relevant prime factor
    to divide the opposite factor;
  - proves the rigid-diagonal conclusion
    `product_collision_is_diagonal`;
  - proves positivity of the real upper-tail denominator from
    0 < bp`$.

- `Goldbach/UpperTail/KernelAlgebra.lean`:
  - defines the additive character and proves its addition law;
  - proves the reciprocal-phase factorization, Laplace-exponent
    separation, denominator substitution, and reciprocal-substitution
    equivalence;
  - proves the zero-frequency pole has vanishing real part and
    establishes the sine formula for the real projection of the
    oscillatory phase;
  - proves integer dilation of the additive character
    (`e_nat_mul`);
  - proves the finite geometric-sum identity
    (`geometric_sum_mul_one_sub`);
  - proves the exact finite upper-tail kernel identity
    (`upper_tail_geometric_sum`):
    $$
    \left(\sum_{h=0}^{p-1}
    e\!\left(\frac{hL}{pq}\right)\right)
    \left(1-e\!\left(\frac{L}{pq}\right)\right)
    =1-e\!\left(\frac{L}{q}\right).
    $$
  - proves the algebraic pole-sign conversion
    (`upper_tail_pole_sign_conversion`):
    $$
    \frac{z-1}{-d}=\frac{1-z}{d}.
    $$

The finite-kernel theorem is an exact algebraic identity. It does not,
by itself, prove the analytic expansion of that kernel into a pole plus
a remainder, nor does the generic sign-conversion identity establish
the full analytic estimates in the corresponding research notes.

## Not yet formalized

The low-prime-pair estimate claimed in Note 0072—including its prime-pair
bounds and final # Goldbach formalization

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



## Repository-wide note formalization

The complete note-by-note acceptance rules, 82-note inventory, status vocabulary, and
dependency-driven execution order are maintained in
[FORMALIZATION_STATUS.md](FORMALIZATION_STATUS.md). A successful build validates only the
Lean declarations it compiles; it does not certify a research note unless that note's
complete proof obligations are formalized and included in the build. No complete PDF note
is currently certified as fully formalized.

## Latest verified build

The [Lean CI run on 1 December 2026](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/actions/runs/46560031673)
built the project successfully at commit
[`c86a370`](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/commit/c86a37072d41fdd18ab84b82d07ea2c8d2f24b80).
The `Build every formal proof` step completed successfully:
`Build completed successfully (18256 jobs).`

This confirms that the Lean declarations present in that commit compile
under the pinned Lean 4.36.0 / Mathlib v4.36.0 toolchain. It does not
verify the separate PDF/TeX research-note arguments.

## Current formal coverage

- `Goldbach/UpperTail/Arithmetic.lean`:
  - proves `not_dvd_of_pos_lt`;
  - proves that a product collision forces each relevant prime factor
    to divide the opposite factor;
  - proves the rigid-diagonal conclusion
    `product_collision_is_diagonal`;
  - proves positivity of the real upper-tail denominator from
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



## Repository-wide note formalization

The complete note-by-note acceptance rules, 82-note inventory, status vocabulary, and
dependency-driven execution order are maintained in
[FORMALIZATION_STATUS.md](FORMALIZATION_STATUS.md). A successful build validates only the
Lean declarations it compiles; it does not certify a research note unless that note's
complete proof obligations are formalized and included in the build. No complete PDF note
is currently certified as fully formalized.

## Latest verified build

The [Lean CI run on 1 December 2026](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/actions/runs/46560031673)
built the project successfully at commit
[`c86a370`](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/commit/c86a37072d41fdd18ab84b82d07ea2c8d2f24b80).
The `Build every formal proof` step completed successfully:
`Build completed successfully (18256 jobs).`

This confirms that the Lean declarations present in that commit compile
under the pinned Lean 4.36.0 / Mathlib v4.36.0 toolchain. It does not
verify the separate PDF/TeX research-note arguments.

## Current formal coverage

- `Goldbach/UpperTail/Arithmetic.lean`:
  - proves `not_dvd_of_pos_lt`;
  - proves that a product collision forces each relevant prime factor
    to divide the opposite factor;
  - proves the rigid-diagonal conclusion
    `product_collision_is_diagonal`;
  - proves positivity of the real upper-tail denominator from
    n \leq A q`$, # Goldbach formalization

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



## Repository-wide note formalization

The complete note-by-note acceptance rules, 82-note inventory, status vocabulary, and
dependency-driven execution order are maintained in
[FORMALIZATION_STATUS.md](FORMALIZATION_STATUS.md). A successful build validates only the
Lean declarations it compiles; it does not certify a research note unless that note's
complete proof obligations are formalized and included in the build. No complete PDF note
is currently certified as fully formalized.

## Latest verified build

The [Lean CI run on 1 December 2026](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/actions/runs/46560031673)
built the project successfully at commit
[`c86a370`](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/commit/c86a37072d41fdd18ab84b82d07ea2c8d2f24b80).
The `Build every formal proof` step completed successfully:
`Build completed successfully (18256 jobs).`

This confirms that the Lean declarations present in that commit compile
under the pinned Lean 4.36.0 / Mathlib v4.36.0 toolchain. It does not
verify the separate PDF/TeX research-note arguments.

## Current formal coverage

- `Goldbach/UpperTail/Arithmetic.lean`:
  - proves `not_dvd_of_pos_lt`;
  - proves that a product collision forces each relevant prime factor
    to divide the opposite factor;
  - proves the rigid-diagonal conclusion
    `product_collision_is_diagonal`;
  - proves positivity of the real upper-tail denominator from
    A \leq a`$, # Goldbach formalization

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



## Repository-wide note formalization

The complete note-by-note acceptance rules, 82-note inventory, status vocabulary, and
dependency-driven execution order are maintained in
[FORMALIZATION_STATUS.md](FORMALIZATION_STATUS.md). A successful build validates only the
Lean declarations it compiles; it does not certify a research note unless that note's
complete proof obligations are formalized and included in the build. No complete PDF note
is currently certified as fully formalized.

## Latest verified build

The [Lean CI run on 1 December 2026](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/actions/runs/46560031673)
built the project successfully at commit
[`c86a370`](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/commit/c86a37072d41fdd18ab84b82d07ea2c8d2f24b80).
The `Build every formal proof` step completed successfully:
`Build completed successfully (18256 jobs).`

This confirms that the Lean declarations present in that commit compile
under the pinned Lean 4.36.0 / Mathlib v4.36.0 toolchain. It does not
verify the separate PDF/TeX research-note arguments.

## Current formal coverage

- `Goldbach/UpperTail/Arithmetic.lean`:
  - proves `not_dvd_of_pos_lt`;
  - proves that a product collision forces each relevant prime factor
    to divide the opposite factor;
  - proves the rigid-diagonal conclusion
    `product_collision_is_diagonal`;
  - proves positivity of the real upper-tail denominator from
    q \geq 0`$, and # Goldbach formalization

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



## Repository-wide note formalization

The complete note-by-note acceptance rules, 82-note inventory, status vocabulary, and
dependency-driven execution order are maintained in
[FORMALIZATION_STATUS.md](FORMALIZATION_STATUS.md). A successful build validates only the
Lean declarations it compiles; it does not certify a research note unless that note's
complete proof obligations are formalized and included in the build. No complete PDF note
is currently certified as fully formalized.

## Latest verified build

The [Lean CI run on 1 December 2026](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/actions/runs/46560031673)
built the project successfully at commit
[`c86a370`](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/commit/c86a37072d41fdd18ab84b82d07ea2c8d2f24b80).
The `Build every formal proof` step completed successfully:
`Build completed successfully (18256 jobs).`

This confirms that the Lean declarations present in that commit compile
under the pinned Lean 4.36.0 / Mathlib v4.36.0 toolchain. It does not
verify the separate PDF/TeX research-note arguments.

## Current formal coverage

- `Goldbach/UpperTail/Arithmetic.lean`:
  - proves `not_dvd_of_pos_lt`;
  - proves that a product collision forces each relevant prime factor
    to divide the opposite factor;
  - proves the rigid-diagonal conclusion
    `product_collision_is_diagonal`;
  - proves positivity of the real upper-tail denominator from
    0 < bp`$.

- `Goldbach/UpperTail/KernelAlgebra.lean`:
  - defines the additive character and proves its addition law;
  - proves the reciprocal-phase factorization, Laplace-exponent
    separation, denominator substitution, and reciprocal-substitution
    equivalence;
  - proves the zero-frequency pole has vanishing real part and
    establishes the sine formula for the real projection of the
    oscillatory phase;
  - proves integer dilation of the additive character
    (`e_nat_mul`);
  - proves the finite geometric-sum identity
    (`geometric_sum_mul_one_sub`);
  - proves the exact finite upper-tail kernel identity
    (`upper_tail_geometric_sum`):
    $$
    \left(\sum_{h=0}^{p-1}
    e\!\left(\frac{hL}{pq}\right)\right)
    \left(1-e\!\left(\frac{L}{pq}\right)\right)
    =1-e\!\left(\frac{L}{q}\right).
    $$
  - proves the algebraic pole-sign conversion
    (`upper_tail_pole_sign_conversion`):
    $$
    \frac{z-1}{-d}=\frac{1-z}{d}.
    $$

The finite-kernel theorem is an exact algebraic identity. It does not,
by itself, prove the analytic expansion of that kernel into a pole plus
a remainder, nor does the generic sign-conversion identity establish
the full analytic estimates in the corresponding research notes.

## Not yet formalized

The low-prime-pair estimate claimed in Note 0072—including its prime-pair
bounds and o(n)`$ summation—is not yet formalized as a complete Lean
derivation. Also not formalized are the RH cofactor/Mertens estimates,
prime-sum replacement errors, analytic pole expansion, the three
continuous-region estimates, the two-variable Abel summation argument,
and the discrete prime-sampling errors in Notes 0075–0082. In particular,
neither the Note 0072 low-prime-pair # Goldbach formalization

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



## Repository-wide note formalization

The complete note-by-note acceptance rules, 82-note inventory, status vocabulary, and
dependency-driven execution order are maintained in
[FORMALIZATION_STATUS.md](FORMALIZATION_STATUS.md). A successful build validates only the
Lean declarations it compiles; it does not certify a research note unless that note's
complete proof obligations are formalized and included in the build. No complete PDF note
is currently certified as fully formalized.

## Latest verified build

The [Lean CI run on 1 December 2026](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/actions/runs/46560031673)
built the project successfully at commit
[`c86a370`](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/commit/c86a37072d41fdd18ab84b82d07ea2c8d2f24b80).
The `Build every formal proof` step completed successfully:
`Build completed successfully (18256 jobs).`

This confirms that the Lean declarations present in that commit compile
under the pinned Lean 4.36.0 / Mathlib v4.36.0 toolchain. It does not
verify the separate PDF/TeX research-note arguments.

## Current formal coverage

- `Goldbach/UpperTail/Arithmetic.lean`:
  - proves `not_dvd_of_pos_lt`;
  - proves that a product collision forces each relevant prime factor
    to divide the opposite factor;
  - proves the rigid-diagonal conclusion
    `product_collision_is_diagonal`;
  - proves positivity of the real upper-tail denominator from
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



## Repository-wide note formalization

The complete note-by-note acceptance rules, 82-note inventory, status vocabulary, and
dependency-driven execution order are maintained in
[FORMALIZATION_STATUS.md](FORMALIZATION_STATUS.md). A successful build validates only the
Lean declarations it compiles; it does not certify a research note unless that note's
complete proof obligations are formalized and included in the build. No complete PDF note
is currently certified as fully formalized.

## Latest verified build

The [Lean CI run on 1 December 2026](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/actions/runs/46560031673)
built the project successfully at commit
[`c86a370`](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/commit/c86a37072d41fdd18ab84b82d07ea2c8d2f24b80).
The `Build every formal proof` step completed successfully:
`Build completed successfully (18256 jobs).`

This confirms that the Lean declarations present in that commit compile
under the pinned Lean 4.36.0 / Mathlib v4.36.0 toolchain. It does not
verify the separate PDF/TeX research-note arguments.

## Current formal coverage

- `Goldbach/UpperTail/Arithmetic.lean`:
  - proves `not_dvd_of_pos_lt`;
  - proves that a product collision forces each relevant prime factor
    to divide the opposite factor;
  - proves the rigid-diagonal conclusion
    `product_collision_is_diagonal`;
  - proves positivity of the real upper-tail denominator from
    n \leq A q`$, # Goldbach formalization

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



## Repository-wide note formalization

The complete note-by-note acceptance rules, 82-note inventory, status vocabulary, and
dependency-driven execution order are maintained in
[FORMALIZATION_STATUS.md](FORMALIZATION_STATUS.md). A successful build validates only the
Lean declarations it compiles; it does not certify a research note unless that note's
complete proof obligations are formalized and included in the build. No complete PDF note
is currently certified as fully formalized.

## Latest verified build

The [Lean CI run on 1 December 2026](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/actions/runs/46560031673)
built the project successfully at commit
[`c86a370`](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/commit/c86a37072d41fdd18ab84b82d07ea2c8d2f24b80).
The `Build every formal proof` step completed successfully:
`Build completed successfully (18256 jobs).`

This confirms that the Lean declarations present in that commit compile
under the pinned Lean 4.36.0 / Mathlib v4.36.0 toolchain. It does not
verify the separate PDF/TeX research-note arguments.

## Current formal coverage

- `Goldbach/UpperTail/Arithmetic.lean`:
  - proves `not_dvd_of_pos_lt`;
  - proves that a product collision forces each relevant prime factor
    to divide the opposite factor;
  - proves the rigid-diagonal conclusion
    `product_collision_is_diagonal`;
  - proves positivity of the real upper-tail denominator from
    A \leq a`$, # Goldbach formalization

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



## Repository-wide note formalization

The complete note-by-note acceptance rules, 82-note inventory, status vocabulary, and
dependency-driven execution order are maintained in
[FORMALIZATION_STATUS.md](FORMALIZATION_STATUS.md). A successful build validates only the
Lean declarations it compiles; it does not certify a research note unless that note's
complete proof obligations are formalized and included in the build. No complete PDF note
is currently certified as fully formalized.

## Latest verified build

The [Lean CI run on 1 December 2026](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/actions/runs/46560031673)
built the project successfully at commit
[`c86a370`](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/commit/c86a37072d41fdd18ab84b82d07ea2c8d2f24b80).
The `Build every formal proof` step completed successfully:
`Build completed successfully (18256 jobs).`

This confirms that the Lean declarations present in that commit compile
under the pinned Lean 4.36.0 / Mathlib v4.36.0 toolchain. It does not
verify the separate PDF/TeX research-note arguments.

## Current formal coverage

- `Goldbach/UpperTail/Arithmetic.lean`:
  - proves `not_dvd_of_pos_lt`;
  - proves that a product collision forces each relevant prime factor
    to divide the opposite factor;
  - proves the rigid-diagonal conclusion
    `product_collision_is_diagonal`;
  - proves positivity of the real upper-tail denominator from
    q \geq 0`$, and # Goldbach formalization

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



## Repository-wide note formalization

The complete note-by-note acceptance rules, 82-note inventory, status vocabulary, and
dependency-driven execution order are maintained in
[FORMALIZATION_STATUS.md](FORMALIZATION_STATUS.md). A successful build validates only the
Lean declarations it compiles; it does not certify a research note unless that note's
complete proof obligations are formalized and included in the build. No complete PDF note
is currently certified as fully formalized.

## Latest verified build

The [Lean CI run on 1 December 2026](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/actions/runs/46560031673)
built the project successfully at commit
[`c86a370`](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/commit/c86a37072d41fdd18ab84b82d07ea2c8d2f24b80).
The `Build every formal proof` step completed successfully:
`Build completed successfully (18256 jobs).`

This confirms that the Lean declarations present in that commit compile
under the pinned Lean 4.36.0 / Mathlib v4.36.0 toolchain. It does not
verify the separate PDF/TeX research-note arguments.

## Current formal coverage

- `Goldbach/UpperTail/Arithmetic.lean`:
  - proves `not_dvd_of_pos_lt`;
  - proves that a product collision forces each relevant prime factor
    to divide the opposite factor;
  - proves the rigid-diagonal conclusion
    `product_collision_is_diagonal`;
  - proves positivity of the real upper-tail denominator from
    0 < bp`$.

- `Goldbach/UpperTail/KernelAlgebra.lean`:
  - defines the additive character and proves its addition law;
  - proves the reciprocal-phase factorization, Laplace-exponent
    separation, denominator substitution, and reciprocal-substitution
    equivalence;
  - proves the zero-frequency pole has vanishing real part and
    establishes the sine formula for the real projection of the
    oscillatory phase;
  - proves integer dilation of the additive character
    (`e_nat_mul`);
  - proves the finite geometric-sum identity
    (`geometric_sum_mul_one_sub`);
  - proves the exact finite upper-tail kernel identity
    (`upper_tail_geometric_sum`):
    $$
    \left(\sum_{h=0}^{p-1}
    e\!\left(\frac{hL}{pq}\right)\right)
    \left(1-e\!\left(\frac{L}{pq}\right)\right)
    =1-e\!\left(\frac{L}{q}\right).
    $$
  - proves the algebraic pole-sign conversion
    (`upper_tail_pole_sign_conversion`):
    $$
    \frac{z-1}{-d}=\frac{1-z}{d}.
    $$

The finite-kernel theorem is an exact algebraic identity. It does not,
by itself, prove the analytic expansion of that kernel into a pole plus
a remainder, nor does the generic sign-conversion identity establish
the full analytic estimates in the corresponding research notes.

## Not yet formalized

The low-prime-pair estimate claimed in Note 0072—including its prime-pair
bounds and final # Goldbach formalization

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



## Repository-wide note formalization

The complete note-by-note acceptance rules, 82-note inventory, status vocabulary, and
dependency-driven execution order are maintained in
[FORMALIZATION_STATUS.md](FORMALIZATION_STATUS.md). A successful build validates only the
Lean declarations it compiles; it does not certify a research note unless that note's
complete proof obligations are formalized and included in the build. No complete PDF note
is currently certified as fully formalized.

## Latest verified build

The [Lean CI run on 1 December 2026](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/actions/runs/46560031673)
built the project successfully at commit
[`c86a370`](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/commit/c86a37072d41fdd18ab84b82d07ea2c8d2f24b80).
The `Build every formal proof` step completed successfully:
`Build completed successfully (18256 jobs).`

This confirms that the Lean declarations present in that commit compile
under the pinned Lean 4.36.0 / Mathlib v4.36.0 toolchain. It does not
verify the separate PDF/TeX research-note arguments.

## Current formal coverage

- `Goldbach/UpperTail/Arithmetic.lean`:
  - proves `not_dvd_of_pos_lt`;
  - proves that a product collision forces each relevant prime factor
    to divide the opposite factor;
  - proves the rigid-diagonal conclusion
    `product_collision_is_diagonal`;
  - proves positivity of the real upper-tail denominator from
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



## Repository-wide note formalization

The complete note-by-note acceptance rules, 82-note inventory, status vocabulary, and
dependency-driven execution order are maintained in
[FORMALIZATION_STATUS.md](FORMALIZATION_STATUS.md). A successful build validates only the
Lean declarations it compiles; it does not certify a research note unless that note's
complete proof obligations are formalized and included in the build. No complete PDF note
is currently certified as fully formalized.

## Latest verified build

The [Lean CI run on 1 December 2026](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/actions/runs/46560031673)
built the project successfully at commit
[`c86a370`](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/commit/c86a37072d41fdd18ab84b82d07ea2c8d2f24b80).
The `Build every formal proof` step completed successfully:
`Build completed successfully (18256 jobs).`

This confirms that the Lean declarations present in that commit compile
under the pinned Lean 4.36.0 / Mathlib v4.36.0 toolchain. It does not
verify the separate PDF/TeX research-note arguments.

## Current formal coverage

- `Goldbach/UpperTail/Arithmetic.lean`:
  - proves `not_dvd_of_pos_lt`;
  - proves that a product collision forces each relevant prime factor
    to divide the opposite factor;
  - proves the rigid-diagonal conclusion
    `product_collision_is_diagonal`;
  - proves positivity of the real upper-tail denominator from
    n \leq A q`$, # Goldbach formalization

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



## Repository-wide note formalization

The complete note-by-note acceptance rules, 82-note inventory, status vocabulary, and
dependency-driven execution order are maintained in
[FORMALIZATION_STATUS.md](FORMALIZATION_STATUS.md). A successful build validates only the
Lean declarations it compiles; it does not certify a research note unless that note's
complete proof obligations are formalized and included in the build. No complete PDF note
is currently certified as fully formalized.

## Latest verified build

The [Lean CI run on 1 December 2026](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/actions/runs/46560031673)
built the project successfully at commit
[`c86a370`](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/commit/c86a37072d41fdd18ab84b82d07ea2c8d2f24b80).
The `Build every formal proof` step completed successfully:
`Build completed successfully (18256 jobs).`

This confirms that the Lean declarations present in that commit compile
under the pinned Lean 4.36.0 / Mathlib v4.36.0 toolchain. It does not
verify the separate PDF/TeX research-note arguments.

## Current formal coverage

- `Goldbach/UpperTail/Arithmetic.lean`:
  - proves `not_dvd_of_pos_lt`;
  - proves that a product collision forces each relevant prime factor
    to divide the opposite factor;
  - proves the rigid-diagonal conclusion
    `product_collision_is_diagonal`;
  - proves positivity of the real upper-tail denominator from
    A \leq a`$, # Goldbach formalization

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



## Repository-wide note formalization

The complete note-by-note acceptance rules, 82-note inventory, status vocabulary, and
dependency-driven execution order are maintained in
[FORMALIZATION_STATUS.md](FORMALIZATION_STATUS.md). A successful build validates only the
Lean declarations it compiles; it does not certify a research note unless that note's
complete proof obligations are formalized and included in the build. No complete PDF note
is currently certified as fully formalized.

## Latest verified build

The [Lean CI run on 1 December 2026](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/actions/runs/46560031673)
built the project successfully at commit
[`c86a370`](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/commit/c86a37072d41fdd18ab84b82d07ea2c8d2f24b80).
The `Build every formal proof` step completed successfully:
`Build completed successfully (18256 jobs).`

This confirms that the Lean declarations present in that commit compile
under the pinned Lean 4.36.0 / Mathlib v4.36.0 toolchain. It does not
verify the separate PDF/TeX research-note arguments.

## Current formal coverage

- `Goldbach/UpperTail/Arithmetic.lean`:
  - proves `not_dvd_of_pos_lt`;
  - proves that a product collision forces each relevant prime factor
    to divide the opposite factor;
  - proves the rigid-diagonal conclusion
    `product_collision_is_diagonal`;
  - proves positivity of the real upper-tail denominator from
    q \geq 0`$, and # Goldbach formalization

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



## Repository-wide note formalization

The complete note-by-note acceptance rules, 82-note inventory, status vocabulary, and
dependency-driven execution order are maintained in
[FORMALIZATION_STATUS.md](FORMALIZATION_STATUS.md). A successful build validates only the
Lean declarations it compiles; it does not certify a research note unless that note's
complete proof obligations are formalized and included in the build. No complete PDF note
is currently certified as fully formalized.

## Latest verified build

The [Lean CI run on 1 December 2026](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/actions/runs/46560031673)
built the project successfully at commit
[`c86a370`](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/commit/c86a37072d41fdd18ab84b82d07ea2c8d2f24b80).
The `Build every formal proof` step completed successfully:
`Build completed successfully (18256 jobs).`

This confirms that the Lean declarations present in that commit compile
under the pinned Lean 4.36.0 / Mathlib v4.36.0 toolchain. It does not
verify the separate PDF/TeX research-note arguments.

## Current formal coverage

- `Goldbach/UpperTail/Arithmetic.lean`:
  - proves `not_dvd_of_pos_lt`;
  - proves that a product collision forces each relevant prime factor
    to divide the opposite factor;
  - proves the rigid-diagonal conclusion
    `product_collision_is_diagonal`;
  - proves positivity of the real upper-tail denominator from
    0 < bp`$.

- `Goldbach/UpperTail/KernelAlgebra.lean`:
  - defines the additive character and proves its addition law;
  - proves the reciprocal-phase factorization, Laplace-exponent
    separation, denominator substitution, and reciprocal-substitution
    equivalence;
  - proves the zero-frequency pole has vanishing real part and
    establishes the sine formula for the real projection of the
    oscillatory phase;
  - proves integer dilation of the additive character
    (`e_nat_mul`);
  - proves the finite geometric-sum identity
    (`geometric_sum_mul_one_sub`);
  - proves the exact finite upper-tail kernel identity
    (`upper_tail_geometric_sum`):
    $$
    \left(\sum_{h=0}^{p-1}
    e\!\left(\frac{hL}{pq}\right)\right)
    \left(1-e\!\left(\frac{L}{pq}\right)\right)
    =1-e\!\left(\frac{L}{q}\right).
    $$
  - proves the algebraic pole-sign conversion
    (`upper_tail_pole_sign_conversion`):
    $$
    \frac{z-1}{-d}=\frac{1-z}{d}.
    $$

The finite-kernel theorem is an exact algebraic identity. It does not,
by itself, prove the analytic expansion of that kernel into a pole plus
a remainder, nor does the generic sign-conversion identity establish
the full analytic estimates in the corresponding research notes.

## Not yet formalized

The low-prime-pair estimate claimed in Note 0072—including its prime-pair
bounds and o(n)`$ summation—is not yet formalized as a complete Lean
derivation. Also not formalized are the RH cofactor/Mertens estimates,
prime-sum replacement errors, analytic pole expansion, the three
continuous-region estimates, the two-variable Abel summation argument,
and the discrete prime-sampling errors in Notes 0075–0082. In particular,
neither the Note 0072 o(n)`$ estimate nor the continuous
$o(n)$ estimate claimed in Note 0082 is currently a Lean theorem, and
the discrete upper-tail contribution remains unresolved. Consequently, the current Lean build is a verified
algebraic foundation, **not** a formal proof of the full upper-tail
estimate or of Goldbach.

No RH/GRH or ratios hypothesis is to be hidden in an axiom. Any such
input must either be imported from a compatible, formally verified
development or kept explicit as a theorem hypothesis until proved.

No `sorry`, `admit`, or user-defined axiom is permitted.
