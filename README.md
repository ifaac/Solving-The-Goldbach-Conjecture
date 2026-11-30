# Solving the Goldbach Conjecture

**Status (30 November 2026): this repository does not contain a proof of the strong Goldbach conjecture.** The Dirichlet-GRH premise used by Li–Liu is now discharged by the formally verified theorem for all Dirichlet (L)-functions; Note 0045 records the exact implication to their \\mathrm{GRH}(N). The separate spectral Hypothesis S/R is not proved. Notes 0036–0041 analyze a stronger full-operator-norm route; Notes 0042–0043 isolate the Goldbach-vector target and show that its exact support removes all difference lines and higher sum lines. Note 0044 rules out a generic rank/Hilbert–Schmidt shortcut to directional non-concentration. The remaining Goldbach-specific estimate is open. Verified certificates are evidence for their stated finite inequalities only, not for the conjecture itself.

## Mathematical notes

- [0001 — Fourth-order smoothing kernel (PDF)](docs/0001-fourth-order-smoothing-kernel.pdf)
- [0001 — LaTeX source](docs/0001-fourth-order-smoothing-kernel.tex)
- [0002 — Higher-order moment-cancelling kernels (PDF)](docs/0002-higher-order-moment-kernel.pdf)
- [0002 — LaTeX source](docs/0002-higher-order-moment-kernel.tex)
- [0003 — Higher-order archimedean moment expansion (PDF)](docs/0003-high-order-archimedean-moment-expansion.pdf)
- [0003 — LaTeX source](docs/0003-high-order-archimedean-moment-expansion.tex)
- [0004 — Sign-split zero-pair decomposition (PDF)](docs/0004-sign-split-zero-pair-decomposition.pdf)
- [0004 — LaTeX source](docs/0004-sign-split-zero-pair-decomposition.tex)
- [0005 — Signed-kernel major-arc lemma (PDF)](docs/0005-signed-kernel-major-arc-lemma.pdf)
- [0005 — LaTeX source](docs/0005-signed-kernel-major-arc-lemma.tex)
- [0006 — Fixed-scale second-moment estimate (PDF)](docs/0006-fixed-scale-second-moment.pdf)
- [0006 — LaTeX source](docs/0006-fixed-scale-second-moment.tex)
- [0007 — Singular-series truncation estimate (PDF)](docs/0007-singular-series-truncation.pdf)
- [0007 — LaTeX source](docs/0007-singular-series-truncation.tex)
- [0008 — Truncated singular series and exceptional zero pairs (PDF)](docs/0008-truncated-singular-series-exceptional-pairs.pdf)
- [0008 — LaTeX source](docs/0008-truncated-singular-series-exceptional-pairs.tex)
- [0009 — Higher-order archimedean factor (PDF)](docs/0009-higher-order-archimedean-factor.pdf)
- [0009 — LaTeX source](docs/0009-higher-order-archimedean-factor.tex)
- [0010 — Fourier-to-explicit-formula bridge (LaTeX)](docs/0010-fourier-explicit-formula-bridge.tex)
- [0011 — Minor-arc fourth-moment target (LaTeX)](docs/0011-minor-arc-fourth-moment-target.tex)
- [0012 — Conditional minor-arc benchmark (LaTeX)](docs/0012-conditional-minor-arc-benchmark.tex)
- [0013 — Minor-arc bottleneck lemma (LaTeX)](docs/0013-minor-arc-bottleneck-lemma.tex)
- [0014 — Fourth-moment square-root transfer (LaTeX)](docs/0014-fourth-moment-square-root-transfer.tex)
- [0015 — Zhao–Li–Liu transfer obstruction (PDF)](docs/0015-zhao-liu-transfer-obstruction.pdf)
- [0015 — Zhao–Li–Liu transfer obstruction (LaTeX)](docs/0015-zhao-liu-transfer-obstruction.tex)
- [0016 — Zhao uniform-modulus aggregation (LaTeX)](docs/0016-zhao-uniform-modulus-aggregation.tex)
- [0017 — Zhao–Li–Liu zero-family mismatch (LaTeX)](docs/0017-zhao-liu-zero-family-mismatch.tex)
- [0018 — Zhao packet-to-density test (LaTeX)](docs/0018-zhao-packet-to-density-test.tex)
- [0019 — Zhao packet and aligned-majorization improvement (LaTeX)](docs/0019-zhao-packet-aligned-majorization.tex)
- [0020 — Position-preserving zero-measure packet model (LaTeX)](docs/0020-position-preserving-packet-model.tex) — applies Zhao’s fixed-class estimate and unrestricted union estimate only to classes whose first zero is at least the detector’s lower parameter. Zhao explicitly allows the unrestricted underlying character set to be a union of classes; the union constraints are exactly equivalent to a positive-part budget.
- [0021 — Interval-safe common-measure relaxation (LaTeX)](docs/0021-interval-safe-common-measure-relaxation.tex) — gives the exact common-order finite-prefix and uniform-tail reduction from classwise R/T caps and unrestricted aggregate budgets, without assuming a global bound on the total number of zeros.
- [0022 — Zhao positional R/T cap inputs (LaTeX)](docs/0022-zhao-positional-r-and-t-cap-inputs.tex) — separates Zhao’s fixed-class and unrestricted zero-density inequalities, derives the positional count-to-Abel caps, and records the exact weighted-kernel tail bound.
- [0023 — Countable aligned cap-mass lemma (LaTeX)](docs/0023-countable-aligned-cap-mass-lemma.tex) — proves the common-order weak-submajorization bound and reduces the uniform tail to an exact greedy fill.
- [0024 — Zhao zero-location case tree (LaTeX)](docs/0024-zhao-zero-location-case-tree.tex) — records the source's first-zero count cutoffs and justifies taking the first four ordered character classes as the exceptional prefix.
- [0025 — Shifted high-suffix T budget (PDF)](docs/0025-high-suffix-shifted-T-budget.pdf)
- [0025 — Shifted high-suffix T budget (LaTeX)](docs/0025-high-suffix-shifted-T-budget.tex) — applies Zhao’s unrestricted weighted-density estimate to classes 5 and later using their imported first-zero lower bound 0.857; in the branch λ₁,₁ ≥ 0.702 it certifies a T-only square contribution below 0.620, but does not close the full R+T packet-energy inequality.
- [0026 — High-suffix pair energy (PDF)](docs/0026-high-suffix-pair-energy.pdf)
- [0026 — High-suffix pair energy (LaTeX)](docs/0026-high-suffix-pair-energy.tex) — combines an unrestricted aggregate R-budget, a four-zero fixed-class detector split giving the uniform cap Rν ≤ 0.203883, shifted T caps and the countable aligned-cap lemma to bound classes 5 and later by 0.881664; no interval-specific class alignment is assumed, and the first four classes remain open.
- [0027 — Rankwise zero-count and cap alignment (LaTeX)](docs/0027-rankwise-zero-count-and-cap-alignment.tex) — formalizes how unrestricted zero-count bounds can generate valid rankwise class caps and records why first-zero interval rows cannot simply be treated as successive class positions.
- [0028 — Middle-case prefix caps (LaTeX)](docs/0028-middle-case-prefix-caps.tex) — separates the one-class (N*=3) and two-class (N*=4) low-zero allocations, certifies local R/T caps, and compares cutoffs 1.44 and 1.466; the independent-cap totals still exceed 1, so the position-preserving subfamily optimization remains open.
- [0029 — Pointwise minor-arc and active rankwise frontier (LaTeX)](docs/0029-pointwise-minor-arc-and-active-rankwise-frontier.tex) — separates the pointwise Fourier-coefficient target from exceptional-set bounds and records the active first-zero branch replay, its closed/open allocation counts, and remaining gaps.
- [0030 — Joint packet-energy closure in the active Goldbach branch (LaTeX)](docs/0030-active-branch-joint-packet-closure.tex) — uses Zhao's logarithmic zero cutoff to strengthen the second low-zero position and closes all feasible allocations in the [0.40, 0.60] first-zero branch.
- [0031 — Pointwise target and spectral-operator route (LaTeX)](docs/0031-pointwise-target-and-spectral-operator-route.tex) — contrasts the individual minor-arc coefficient target with Li–Liu's conditional operator-norm route.
- [0032 — Exact norm form of spectral hypothesis S (LaTeX)](docs/0032-exact-norm-form-of-spectral-hypothesis-S.tex) — derives that the existence of an admissible S-width is equivalent to \(\|T_N\|/\mathfrak S(N)\to0\) on GRH-eligible even moduli; identifies the actual unresolved analytic estimate.
- [0033 — Basis-invariant directional spectral bound (LaTeX)](docs/0033-basis-invariant-directional-spectral-bound.tex) — proves a basis-invariant Cauchy–Schwarz bound using nonzero eigenspace masses, gives an explicit eventual prime-power margin, and reduces the remaining directional route to a uniform spectral non-concentration estimate.
- [0034 — Fejér time-correlation criterion (LaTeX)](docs/0034-fejer-time-correlation-criterion.tex) — proves that the largest nonzero spectral block is bounded by a Fejér average of the Goldbach vector's unitary time-correlation; isolates a uniform long-window correlation estimate as a sufficient new input.
- [0035 — Fejér energy and effective spectral dimension (LaTeX)](docs/0035-fejer-squared-correlation-and-effective-dimension.tex) — proves a squared-correlation Fejér bound for the sum of squared spectral block masses; a uniform bounded (L^2) time-correlation energy on a ((\log N)^{8+2\varepsilon}) window would imply the required directional decay.
- [0036 — Type-II intermediate window and cumulative kernel (LaTeX)](docs/0036-type-ii-intermediate-window-and-cumulative-kernel.tex) — records Meng's unrefereed reduction of Hypothesis S to signed prime-pair cancellation on `b N^2 < X Y < N^(6 log log N)`; summarizes the outer truncation and the scope of the global absolute-value warnings.
- [0037 — Weighted Sobolev form of the Type-II discrepancy (LaTeX)](docs/0037-weighted-sobolev-form-of-type-ii-discrepancy.tex) — rewrites the arithmetic and continuous kernels as an exact quadratic-form discrepancy on a weighted Sobolev space; gives the tail transform and neighboring-cutoff coupling constraints.
- [0038 — Integer-knot compression of the Goldbach discrepancy operator (LaTeX)](docs/0038-integer-knot-compression-of-goldbach-discrepancy.tex) — proves the arithmetic operator is supported on the weighted integer-cell subspace, bounds the continuous model's bubble and mixed blocks by explicit logarithmic savings, and reduces the leading norm to a discrete cumulative prime-power matrix; that matrix estimate remains open.
- [0039 — Discrete tail-Sobolev form of the Goldbach matrix (LaTeX)](docs/0039-discrete-tail-sobolev-form-of-goldbach-matrix.tex) — takes mixed finite differences of the cell-averaged continuous model and writes the remaining matrix exactly as a signed local prime-power defect tested against discrete Sobolev tails; the uniform bilinear estimate remains open.
- [0040 — Resonant-band support of the local Goldbach defect (LaTeX)](docs/0040-resonant-band-support-of-local-goldbach-defect.tex) — uses the distributional mixed derivative of the continuous model to prove that the local defect is supported only within one lattice step of the sum/difference congruence bands (with a separately bounded-width boundary row).
- [0041 — The three-point stencil of the local Goldbach model (LaTeX)](docs/0041-three-point-stencil-of-local-goldbach-model.tex) — derives the universal unit-tent correlations 1/6, 2/3, 1/6 for neighboring resonant diagonals, giving a local asymptotic formula for the arithmetic-minus-continuous defect; the prime-pair bilinear estimate remains open.
- [0042 — Why the full spectral norm is stronger than the Goldbach target (LaTeX)](docs/0042-full-norm-versus-goldbach-directional-target.tex) — distinguishes the shifted-prime-pair strength of the full operator-norm route from the one-vector Goldbach discrepancy, and restores the directional non-concentration route as the primary target.
- [0043 — Compact support of the Goldbach Riesz vector in cumulative coordinates (LaTeX)](docs/0043-compact-support-of-goldbach-riesz-vector.tex) — derives the Riesz vector's exact support in [N/3,2N/3], evaluates its tail transform, and proves that its scalar quadratic form sees only the Goldbach sum line n+m=N, with the continuous model contributing exactly cφ S(N).
- [0044 — Why spectral dimension and Hilbert–Schmidt control do not force directional spread (LaTeX)](docs/0044-spectral-dimension-does-not-force-directional-spread.tex) — constructs simple-spectrum, full-rank finite-dimensional operators with fixed Hilbert–Schmidt norm and vanishing operator norm relative to rank, while the chosen vector remains entirely in one eigenspace; this rules out a generic rank/HS shortcut to the Fejér criteria.
- [0045 — Discharging the Dirichlet-GRH premise in the Li–Liu route (LaTeX)](docs/0045-discharging-dirichlet-grh-premise.tex) — verifies that the formally checked GRH theorem for every Dirichlet (L)-function implies Li–Liu’s \\mathrm{GRH}(N) for every even (N), leaving the additional spectral and Goldbach-specific estimates unresolved.
- [Exact rational weighted-cap verifier](scripts/verify_zhao_weighted_cap.py) — checks the sub-100 fixed-class tail constant using rational arithmetic only.
- [Exact rational Abel-envelope verifier](scripts/verify_count_envelope_abel.py) — exhaustively checks the finite cumulative-count summation-by-parts identity and a counterexample to the invalid intervalwise shortcut.
- [High-class rational cap certificate](certificates/zhao_high_class_caps.json) and [verifier](scripts/verify_zhao_high_class_caps.py) — replay all nine first-zero intervals and the uniform suffix, giving the explicit common caps a∞ ≤ 0.361836 and b∞ ≤ 0.085626.
- [Low/medium prefix-class cap certificate](certificates/zhao_prefix_class_caps.json) and [verifier](scripts/verify_zhao_prefix_class_caps.py) — replay the two remaining first-zero bands and their exact T caps.
- [Unrestricted aggregate T-budget verifier](scripts/verify_zhao_global_T_budget.py) — evaluates the rational upper bound for the union weighted sum at Λ = 733/500.
- [High-suffix shifted T-budget verifier](scripts/verify_zhao_high_suffix_T_budget.py) — exactly replays the shifted unrestricted bound and the branchwise T-square cap fill using rational arithmetic only.
- [High-suffix pair-energy verifier](scripts/verify_zhao_high_suffix_pair_energy.py) — exactly replays the aggregate detector bounds and the valid uniform-cap R+T estimate using rational arithmetic only.
- [Active unrestricted count-mesh verifier](scripts/verify_zhao_active_count_mesh.py) — checks 21 active first-zero boxes at 65 detector levels each; floating-point scans shortlist rational scales that are then replayed with rational enclosures.
- [Active rankwise R/T cap verifier](scripts/verify_zhao_active_rank_caps.py) — replays the three low-zero allocations, support caps, and countable aligned-cap greedy energy used in Note 0029.
- [Active joint packet verifier](scripts/verify_zhao_active_joint_packet.py) — builds classwise joint-mass LP bounds, rationalizes candidate duals, checks every dual inequality exactly, and closes the active branch allocations.
- [Integer-knot compression verifier](scripts/verify_goldbach_integer_knot_compression.py) — exactly checks finite truncations of the cumulative arithmetic matrix identity and the unit-cell spline orthogonality/energy identity.
- [Discrete tail-Sobolev verifier](scripts/verify_goldbach_discrete_tail_bilinear.py) — exactly checks finite local-defect telescoping, the tail-transform quadratic-form identity, and the discrete energy identity with rational toy data.
- [Three-point tent-stencil verifier](scripts/verify_goldbach_tent_stencil.py) — checks the exact rational tent correlations for offsets -3 through 3 and their unit total mass.
- [Goldbach Riesz-support verifier](scripts/verify_goldbach_riesz_support.py) — exactly checks a rational toy tail-transform identity and the finite congruence eliminations on the central support interval.
- [Spectral non-concentration obstruction verifier](scripts/verify_goldbach_spectral_nonconcentration_obstruction.py) — checks the exact finite-dimensional countermodel from Note 0044: simple spectrum, large rank, small operator-norm/HS ratio, but block concentration and effective dimension both equal to one.


## Primary references

1. G. Bhowmik and L. Grimmelt, [*The exceptional set of the Goldbach problem*](https://doi.org/10.1007/s10476-026-00191-z), *Analysis Mathematica* 52 (2026), 767–808.
2. J. Pintz, [*A new explicit formula in the additive theory of primes with applications. II. The exceptional set in Goldbach's problem*](https://arxiv.org/abs/1804.09084) (2018).
3. H. Li and Z. Liu, [*Fourth moments of prime exponential sums and exceptional sets for sums and differences of primes*](https://arxiv.org/abs/2610.26756) (2026). Their result is conditional on a uniform zero-free hypothesis: every nontrivial zero ρ of every primitive Dirichlet L-function satisfies Re(ρ) ≤ Θ for some fixed Θ < 11⁄12.
4. J. Pintz and I. Althöfer, [*The Goldbach exceptional set: an exponent 7/12 and conditional refinement*](https://arxiv.org/abs/2610.15559) (2026); the title refers to an exceptional-set bound with exponent 7⁄12, with a further conditional refinement.
5. G. Zhao, [*The exceptional set of Goldbach problem and Linnik's constant*](https://arxiv.org/abs/2511.05631) (2026), proving unconditionally that E(X) = O(X<sup>7⁄10</sup>), where E(X) counts exceptional even integers up to X.
6. L. Schiavone, [*A computer-assisted 23⁄33 + ε bound for the exceptional set in the binary Goldbach problem*](https://lorenzoschiavone.com/writing/goldbach-exceptional-set-bound/) (2026), unrefereed. It claims that, for every ε > 0, E(X) = O<sub>ε</sub>(X<sup>23⁄33 + ε</sup>). The paper itself identifies the analytic interface with Zhao and Pintz as requiring independent review.
7. S. Zhou, [*Position-Preserving Zero-Packet Optimization for the Binary Goldbach Exceptional Set*](https://doi.org/10.5281/zenodo.22072882), version 2 (August 23, 2026), unrefereed. It claims that, for every ε > 0, E(X) = O<sub>ε</sub>(X<sup>183⁄263 + ε</sup>). Its method keeps the zero positions in each character class coupled to the corresponding union constraints, deriving cross-class concentration restrictions and a finite interval-safe optimization. The accompanying [exact-replay archive](https://zenodo.org/records/22072335) lists rational certificates, source-audit notes, and Python verification scripts. The analytic argument and the finite replay both require independent checking.
