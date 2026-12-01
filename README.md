# Solving the Goldbach Conjecture

![Project abandoned](assets/goldbach-abandoned-final.svg)

**Status (1 December 2026): this repository does not contain a proof of the strong Goldbach conjecture.**

## Verification status

The [repository-wide mathematical claim audit](REPOSITORY_AUDIT.md) classifies all 82 numbered notes, the README claims, finite verifiers, rational certificates, external results, and CI evidence. Its central finding is that **no complete research note is currently certified as fully formalized in Lean**.

The [Lean project](lean/README.md) is pinned to Lean 4.36.0 and Mathlib 4.36.0. The successful [Lean CI run 46564240194](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/actions/runs/46564240194) completed `lake build` from `./lean/` with 18,258 Lake jobs. That number is the build system's job count, not the number of mathematical theorems. The build checks only the declarations imported by `lean/Goldbach.lean`: selected arithmetic lemmas, kernel-algebra identities, and one supporting Note 0072 cofactor bound. It does **not** formalize the claimed analytic results in the PDFs.

The Dirichlet-GRH theorem cited in Notes 0045–0046 is **externally** Lean-verified in the separate [leanprover-community/riemann-hypothesis project](https://github.com/leanprover-community/riemann-hypothesis). This repository has not imported that project or checked compatibility with its pinned toolchain. The [CWI finite verification](https://ir.cwi.nl/pub/4680/) covers even integers through $`10^{14}`$; with Kaniecki's published RH criterion, the cited result gives an at-most-four-primes consequence, not binary Goldbach.

The [rational certificate replay workflow](.github/workflows/verify-rational-certificates.yml) has been configured to run on script and certificate changes. Its first full replay is [run 46563837126](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/actions/runs/46563837126). Until that run finishes successfully, the verifier suite is not marked CI-replayed. Even a successful replay validates finite calculations only, not the analytic lemmas feeding them. The PDF workflow checks typesetting only.

## Current research front: Note 0072

Note 0072 presents a proposed unconditional sublinear estimate for the low-prime-pair part of the reciprocal Type-II off-diagonal. It is a partial research argument, **not** a proof of the full Goldbach conjecture. In Lean, only the supporting lemma `no_short_cofactor_representation` is currently formalized. The Fourier decomposition, geometric-kernel estimates, divisor-sum estimate, Chebyshev prime sums, two prime-pair summations, and final sublinear estimate are not yet a complete Lean theorem.

For each fixed $`\eta>0`$, the note sets

$$
X_n=\frac{n^{2/3}}{(\log n)^{1+\eta}},
\qquad
B_1=\lfloor n^{1/4}\rfloor,
\qquad
B_2=\lfloor n^{1/3}\rfloor.
$$

Its proposed low-pair conclusion is

$$
\sum_{(p,q)\in\mathcal D_n(X_n)}
(\log p)(\log q)\,O_{p,q}=o(n),
$$

where

<p align="center"><strong>𝒟<sub>n</sub>(X<sub>n</sub>) = { (<i>p</i>, <i>q</i>) ∈ 𝒟<sub>n</sub> : √<i>n</i> &lt; <i>p</i> &lt; <i>q</i> ≤ <i>X</i><sub>n</sub> }</strong></p>

This does not control the remaining large-modulus range. The full estimate $`V_n-W_n=o(n)`$ remains open.

## Known mathematical correction

The signed upper-tail pole in Notes 0075–0080 has a sign inconsistency with the exact geometric-kernel expansion in Note 0073. Write

$$
L_{a,b}=n-aq-bp,
\qquad
A_b=n-bp,
\qquad
\Delta_{a,b}=aq-n+bp=-L_{a,b}.
$$

With the positive upper-tail denominator, the pole numerator must be

$$
1-e\!\left(\frac{n-bp}{q}\right),
$$

not

$$
e\!\left(\frac{n-bp}{q}\right)-1.
$$

The real sine projection in Note 0080 consequently has the opposite sign. A global sign change does not affect a bound using only the absolute value, but it does affect the signed identities and real projection. The affected TeX notes must be corrected and regenerated only after the corrected derivation is checked. See the [full audit](REPOSITORY_AUDIT.md#specific-mathematical-defect-found).

## Formalization rule

A note is called **Lean-proved** only when its complete derivation—including all supporting estimates and limiting steps—is in `./lean/` and the full `lake build` succeeds from that directory. A PDF build, Python finite replay, external theorem, or related helper lemma does not certify the complete note. RH, GRH, and ratios assumptions must remain explicit unless discharged by a compatible, pinned, formally verified dependency.

The [Lean formalization ledger](lean/FORMALIZATION_STATUS.md) tracks complete-note status. The [repository-wide audit](REPOSITORY_AUDIT.md) records the current evidence and the remaining proof obligations.

---
## Mathematical notes

- [0001 — Fourth-order smoothing kernel (PDF)](docs/0001-fourth-order-smoothing-kernel.pdf)
- [0002 — Higher-order moment-cancelling kernels (PDF)](docs/0002-higher-order-moment-kernel.pdf)
- [0003 — Higher-order archimedean moment expansion (PDF)](docs/0003-high-order-archimedean-moment-expansion.pdf)
- [0004 — Sign-split zero-pair decomposition (PDF)](docs/0004-sign-split-zero-pair-decomposition.pdf)
- [0005 — Signed-kernel major-arc lemma (PDF)](docs/0005-signed-kernel-major-arc-lemma.pdf)
- [0006 — Fixed-scale second-moment estimate (PDF)](docs/0006-fixed-scale-second-moment.pdf)
- [0007 — Singular-series truncation estimate (PDF)](docs/0007-singular-series-truncation.pdf)
- [0008 — Truncated singular series and exceptional zero pairs (PDF)](docs/0008-truncated-singular-series-exceptional-pairs.pdf)
- [0009 — Higher-order archimedean factor (PDF)](docs/0009-higher-order-archimedean-factor.pdf)
- [0010 — Fourier-to-explicit-formula bridge (PDF)](docs/0010-fourier-explicit-formula-bridge.pdf)
- [0011 — Minor-arc fourth-moment target (PDF)](docs/0011-minor-arc-fourth-moment-target.pdf)
- [0012 — Conditional minor-arc benchmark (PDF)](docs/0012-conditional-minor-arc-benchmark.pdf)
- [0013 — Minor-arc bottleneck lemma (PDF)](docs/0013-minor-arc-bottleneck-lemma.pdf)
- [0014 — Fourth-moment square-root transfer (PDF)](docs/0014-fourth-moment-square-root-transfer.pdf)
- [0015 — Zhao–Li–Liu transfer obstruction (PDF)](docs/0015-zhao-liu-transfer-obstruction.pdf)
- [0016 — Zhao uniform-modulus aggregation (PDF)](docs/0016-zhao-uniform-modulus-aggregation.pdf)
- [0017 — Zhao–Li–Liu zero-family mismatch (PDF)](docs/0017-zhao-liu-zero-family-mismatch.pdf)
- [0018 — Zhao packet-to-density test (PDF)](docs/0018-zhao-packet-to-density-test.pdf)
- [0019 — Zhao packet and aligned-majorization improvement (PDF)](docs/0019-zhao-packet-aligned-majorization.pdf)
- [0020 — Position-preserving zero-measure packet model (PDF)](docs/0020-position-preserving-packet-model.pdf) — applies Zhao’s fixed-class estimate and unrestricted union estimate only to classes whose first zero is at least the detector’s lower parameter. Zhao explicitly allows the unrestricted underlying character set to be a union of classes; the union constraints are exactly equivalent to a positive-part budget.
- [0021 — Interval-safe common-measure relaxation (PDF)](docs/0021-interval-safe-common-measure-relaxation.pdf) — gives the exact common-order finite-prefix and uniform-tail reduction from classwise $`R/T`$ caps and unrestricted aggregate budgets, without assuming a global bound on the total number of zeros.
- [0022 — Zhao positional $`R/T`$ cap inputs (PDF)](docs/0022-zhao-positional-r-and-t-cap-inputs.pdf) — separates Zhao’s fixed-class and unrestricted zero-density inequalities, derives the positional count-to-Abel caps, and records the exact weighted-kernel tail bound.
- [0023 — Countable aligned cap-mass lemma (PDF)](docs/0023-countable-aligned-cap-mass-lemma.pdf) — proves the common-order weak-submajorization bound and reduces the uniform tail to an exact greedy fill.
- [0024 — Zhao zero-location case tree (PDF)](docs/0024-zhao-zero-location-case-tree.pdf) — records the source's first-zero count cutoffs and justifies taking the first four ordered character classes as the exceptional prefix.
- [0025 — Shifted high-suffix T budget (PDF)](docs/0025-high-suffix-shifted-T-budget.pdf) — applies Zhao’s unrestricted weighted-density estimate to classes 5 and later using their imported first-zero lower bound $`0.857`$; in the branch $`\lambda_{1,1}\geq0.702`$ it certifies a $`T`$-only square contribution below $`0.620`$, but does not close the full $`R+T`$ packet-energy inequality.
- [0026 — High-suffix pair energy (PDF)](docs/0026-high-suffix-pair-energy.pdf) — combines an unrestricted aggregate $`R`$-budget, a four-zero fixed-class detector split giving the uniform cap $`R_\nu\leq0.203883`$, shifted $`T`$ caps and the countable aligned-cap lemma to bound classes 5 and later by $`0.881664`$; no interval-specific class alignment is assumed, and the first four classes remain open.
- [0027 — Rankwise zero-count and cap alignment (PDF)](docs/0027-rankwise-zero-count-and-cap-alignment.pdf) — formalizes how unrestricted zero-count bounds can generate valid rankwise class caps and records why first-zero interval rows cannot simply be treated as successive class positions.
- [0028 — Middle-case prefix caps (PDF)](docs/0028-middle-case-prefix-caps.pdf) — $`N_*=3,4`$; $`R/T`$ caps at $`1.44`$ and $`1.466`$; $`\sum R+\sum T>1`$; unresolved: position-preserving subfamily optimization.
- [0029 — Pointwise minor-arc and active rankwise frontier (PDF)](docs/0029-pointwise-minor-arc-and-active-rankwise-frontier.pdf) — separates the pointwise Fourier-coefficient target from exceptional-set bounds and records the active first-zero branch replay, its closed/open allocation counts, and remaining gaps.
- [0030 — Joint packet-energy closure in the active Goldbach branch (PDF)](docs/0030-active-branch-joint-packet-closure.pdf) — uses Zhao's logarithmic zero cutoff to strengthen the second low-zero position and closes all feasible allocations in the $`[0.40,0.60]`$ first-zero branch.
- [0031 — Pointwise target and spectral-operator route (PDF)](docs/0031-pointwise-target-and-spectral-operator-route.pdf) — contrasts the individual minor-arc coefficient target with Li–Liu's conditional operator-norm route.
- [0032 — Exact norm form of spectral hypothesis S (PDF)](docs/0032-exact-norm-form-of-spectral-hypothesis-S.pdf) — derives that the existence of an admissible $`S`$-width is equivalent to $`\|T_N\|/\mathfrak S(N)\to0`$ for all sufficiently large even moduli; identifies the actual unresolved analytic estimate.
- [0033 — Basis-invariant directional spectral bound (PDF)](docs/0033-basis-invariant-directional-spectral-bound.pdf) — proves a basis-invariant Cauchy–Schwarz bound using nonzero eigenspace masses, gives an explicit eventual prime-power margin, and reduces the remaining directional route to a uniform spectral non-concentration estimate.
- [0034 — Fejér time-correlation criterion (PDF)](docs/0034-fejer-time-correlation-criterion.pdf) — proves that the largest nonzero spectral block is bounded by a Fejér average of the Goldbach vector's unitary time-correlation; isolates a uniform long-window correlation estimate as a sufficient new input.
- [0035 — Fejér energy and effective spectral dimension (PDF)](docs/0035-fejer-squared-correlation-and-effective-dimension.pdf) — proves a finite-window Fejér inequality for the largest nonzero spectral block mass. The sufficient hypothesis is that, uniformly for all sufficiently large even $`N`$, the integral of the squared time-correlation satisfies $`\int_{-L_N}^{L_N}|\Phi_N(t)|^2\,dt\le C_\varepsilon`$, where $`L_N=(\log N)^{8+2\varepsilon}`$ and $`C_\varepsilon`$ is independent of $`N`$. This would imply $`\rho_N^{\mathrm{block}}\ll_\varepsilon(\log N)^{-4-\varepsilon}`$ and, by Note 0033, the pointwise Goldbach conclusion. **This uniform integral bound is an unproved hypothesis; Note 0035 does not establish it.**
- [0036 — Type-II intermediate window and cumulative kernel (PDF)](docs/0036-type-ii-intermediate-window-and-cumulative-kernel.pdf) — records Meng's unrefereed reduction of Hypothesis $`S`$ to signed prime-pair cancellation on $`bN^2<XY<N^{6\log\log N}`$; summarizes the outer truncation and the scope of the global absolute-value warnings.
- [0037 — Weighted Sobolev form of the Type-II discrepancy (PDF)](docs/0037-weighted-sobolev-form-of-type-ii-discrepancy.pdf) — rewrites the arithmetic and continuous kernels as an exact quadratic-form discrepancy on a weighted Sobolev space; gives the tail transform and neighboring-cutoff coupling constraints.
- [0038 — Integer-knot compression of the Goldbach discrepancy operator (PDF)](docs/0038-integer-knot-compression-of-goldbach-discrepancy.pdf) — proves the arithmetic operator is supported on the weighted integer-cell subspace, bounds the continuous model's bubble and mixed blocks by explicit logarithmic savings, and reduces the leading norm to a discrete cumulative prime-power matrix; that matrix estimate remains open.
- [0039 — Discrete tail-Sobolev form of the Goldbach matrix (PDF)](docs/0039-discrete-tail-sobolev-form-of-goldbach-matrix.pdf) — takes mixed finite differences of the cell-averaged continuous model and writes the remaining matrix exactly as a signed local prime-power defect tested against discrete Sobolev tails; the uniform bilinear estimate remains open.
- [0040 — Resonant-band support of the local Goldbach defect (PDF)](docs/0040-resonant-band-support-of-local-goldbach-defect.pdf) — uses the distributional mixed derivative of the continuous model to prove that the local defect is supported only within one lattice step of the sum/difference congruence bands (with a separately bounded-width boundary row).
- [0041 — The three-point stencil of the local Goldbach model (PDF)](docs/0041-three-point-stencil-of-local-goldbach-model.pdf) — derives the universal unit-tent correlations $`1/6`$, $`2/3`$, $`1/6`$ for neighboring resonant diagonals, giving a local asymptotic formula for the arithmetic-minus-continuous defect; the prime-pair bilinear estimate remains open.
- [0042 — Why the full spectral norm is stronger than the Goldbach target (PDF)](docs/0042-full-norm-versus-goldbach-directional-target.pdf) — distinguishes the shifted-prime-pair strength of the full operator-norm route from the one-vector Goldbach discrepancy, and restores the directional non-concentration route as the primary target.
- [0043 — Compact support of the Goldbach Riesz vector in cumulative coordinates (PDF)](docs/0043-compact-support-of-goldbach-riesz-vector.pdf) — derives the Riesz vector's exact support in $`[N/3,2N/3]`$, evaluates its tail transform, and proves that its scalar quadratic form sees only the Goldbach sum line $`n+m=N`$, with the continuous model contributing exactly $`c_\phi\mathfrak S(N)`$.
- [0044 — Why spectral dimension and Hilbert–Schmidt control do not force directional spread (PDF)](docs/0044-spectral-dimension-does-not-force-directional-spread.pdf) — constructs simple-spectrum, full-rank finite-dimensional operators with fixed Hilbert–Schmidt norm and vanishing operator norm relative to rank, while the chosen vector remains entirely in one eigenspace; this rules out a generic rank/HS shortcut to the Fejér criteria.
- [0045 — Discharging the Dirichlet-GRH premise in the Li–Liu route (PDF)](docs/0045-discharging-dirichlet-grh-premise.pdf) — verifies that the formally checked GRH theorem for every Dirichlet $`L`$-function implies Li–Liu’s GRH(N) for every even $`N`$, leaving the additional spectral and Goldbach-specific estimates unresolved.
- [0046 — A four-prime consequence of the verified Riemann hypothesis (PDF)](docs/0046-four-prime-consequence-of-verified-rh.pdf) — combines the published $`10^{14}`$ finite binary Goldbach verification with Kaniecki’s RH criterion to deduce that every even positive integer is a sum of at most four primes; explicitly does not claim binary Goldbach.
- [0047 — An external Maier-matrix claim against the stronger spectral hypothesis R (PDF)](docs/0047-maier-matrix-claim-against-spectral-R.pdf) — records Yilin Liu’s unrefereed claim that $`R`$ fails on many moduli in every large dyadic interval under the now-discharged GRH premise; explicitly flags the proof as unaudited and distinguishes $`R`$ from the still-open $`S`$.
- [0048 — A dyadic logarithmic-derivative moment forced by spectral hypothesis S (PDF)](docs/0048-dyadic-second-moment-for-spectral-S.pdf) — records an exact primitive-conductor decomposition and the two-term $`L'/L`$ second-moment asymptotic that $`S`$ necessarily implies along powers of two; ratios-predicted and numerically reported, but not independently verified.
- [0049 — Independent expansion of the dyadic diagonal counterterms (PDF)](docs/0049-independent-dyadic-diagonal-counterterms.pdf) — derives the $`L^2`$ and $`L`$ coefficients of $`D_{2^k}(2c/L)+K_{2^k}(c/L,c/L)`$ with an $`O_c(1)`$ remainder, using Euler products, zeta Laurent expansions, and the gamma-factor derivative; it does not assume the ratios recipe.
- [0050 — Negligibility of the low-conductor tail in the dyadic moment (PDF)](docs/0050-dyadic-moment-low-conductor-tail.pdf) — uses verified Dirichlet GRH and the standard zero-counting formula to bound each primitive logarithmic derivative by $`O_c((\log N)^2)`$, using an exact one-step conductor recurrence to reduce the moment to the top $`O(\log\log N)`$ dyadic conductors with an $`O_c((\log N)^{-2})`$ tail.
- [0051 — Exact averaging of the dyadic primitive-conductor ratios terms (PDF)](docs/0051-exact-dyadic-conductor-ratios-average.pdf) — proves the finite geometric averaging identity and shows how the local $`2-2^w`$ factor and the mean conductor drop recover the global $`\log(2\pi)-\psi_0(3/4)`$ coefficient in the ratios prediction; explicitly conditional on that prediction.
- [0052 — Primitive dyadic orthogonality and short prime-polynomial diagonalization (PDF)](docs/0052-primitive-dyadic-orthogonality.pdf) — derives the exact four-residue orthogonality kernel for primitive odd characters modulo $`2^j`$, diagonalizes short polynomials below $`2^{j-2}`$, then shows that the only off-diagonal class below half-modulus is $`n+m=2^{j-1}`$, an explicit Goldbach line.
- [0053 — The dyadic Goldbach line in primitive orthogonality is only of order one (PDF)](docs/0053-dyadic-goldbach-line-upper-bound.pdf) — uses a short-interval Selberg sieve to prove the weighted off-diagonal line is $`O(1)`$ for dyadic targets, so it cannot furnish the missing $`L^2`$ term in the required primitive $`L'/L`$ moment.
- [0054 — The missing dyadic moment coefficient as a unitary saturation tail (PDF)](docs/0054-unitary-saturation-tail-for-dyadic-moment.pdf) — gives an exact Haar-unitary trace calculation whose saturated high-mode tail is $`e^{-2c}/(2c)`$, exactly the coefficient missing between the short prime-polynomial diagonal and the required primitive $`L'/L`$ moment; explicitly a model analogy, not a Dirichlet theorem.
- [0055 — The square-root exceptional-set exponent and its moment threshold (PDF)](docs/0055-the-square-root-exceptional-set-moment-threshold.pdf) — derives the Parseval inequality linking the exceptional-set count to the minor-arc fourth moment. A power saving over $`X^{5/2}`$ is needed to beat the $`X^{1/2}`$ exponent; a fourth-moment bound of $`o(X^2)`$ would force zero exceptions by this direct route. This is separate from the still-open pointwise Goldbach-directional spectral route.
- [0056 — The Li–Liu square-root exceptional-set bound after Dirichlet GRH verification (PDF)](docs/0056-li-liu-square-root-bound-from-verified-dirichlet-grh.pdf) — instantiates Li–Liu's conditional theorem at the formally verified Dirichlet-GRH endpoint; the resulting square-root exceptional-set bound does not eliminate all exceptions.
- [0057 — Structural audit of the local additive-energy proposition (PDF)](docs/0057-audit-of-local-additive-energy-proposition.pdf) — audits the local reductions in Proposition 3 and checks the quantitative compatibility of the global progression-extraction/Freiman-lift chain; the cited GRH and additive-combinatorial theorems remain external inputs, and the resulting exceptional-set bound still permits isolated exceptions.
- [0058 — The singleton obstruction for additive-energy exceptional-set bounds (PDF)](docs/0058-singleton-obstruction-for-additive-energy-methods.pdf) — proves that the local energy inequality is automatically compatible with sufficiently small exceptional sets, including a singleton, and explains why a global bound that still diverges cannot establish zero exceptions.
- [0059 — Digit-set extremizers and the quantitative ceiling of progression energy (PDF)](docs/0059-digit-set-obstruction-for-progression-energy.pdf) — verifies a base-prime digit construction whose every arithmetic-progression intersection satisfies the same logarithmic-power-12 or logarithmic-power-5 energy inequality, showing that the inequality alone cannot yield savings stronger than the log X divided by log log X scale.
- [0060 — The primitive Dirichlet Ratios hypothesis as a pointwise Goldbach bridge (PDF)](docs/0060-primitive-dirichlet-ratios-pointwise-goldbach.pdf) — shows that the primitive 2/2 Ratios Conjecture would imply the pointwise Goldbach asymptotic; the Dirichlet-GRH premise is already formally verified, so the Ratios input is the only additional hypothesis.
- [0061 — A diagonal aggregate parity-ratios criterion for the Goldbach Riesz vector (PDF)](docs/0061-aggregate-goldbach-ratios-error.pdf) — reduces the missing input to the parity-filtered mixed-derivative error tested against a countable diagonal family of rational Mellin weights and summed over primitive conductors dividing each even N; GRH is discharged by Note 0045.
- [0062 — The GRH baseline and the missing cancellation in the aggregate Goldbach error (PDF)](docs/0062-grh-baseline-for-aggregate-ratios-error.pdf) — $`\mathfrak E_N(f)\ll N^{1+2\eta+o(1)}`$; target: $`\mathfrak E_N(f)=o(N)`$.
- [0063 — A single aggregate error for the exact Goldbach sum detector (PDF)](docs/0063-exact-sum-detector-aggregate-goldbach.pdf) — uses the fixed nonseparable sum detector ($`W(u,v)=w(u+v)`$) to isolate $`m+n=N`$ exactly and reduces the pointwise Goldbach asymptotic to one truncated, parity-filtered, divisor-aggregated error $`o(N)`$; the remaining cancellation estimate is unproved.
- [0064 — The finite character projection and why the long tail carries Goldbach (PDF)](docs/0064-finite-character-projection-and-the-long-tail.pdf) — proves the exact finite orthogonality identity: primitive-conductor aggregation reconstructs the additive congruence, and Dirichlet polynomials shorter than $`\frac{N}{2}`$ cannot even see the Goldbach line. The missing term must come from the long prime/zero remainder, not free averaging over conductors.
- [0065 — A one-sided aggregate bound sufficient for binary Goldbach (PDF)](docs/0065-one-sided-aggregate-bound-for-goldbach.pdf) — gives a fixed-margin one-sided criterion above $`-2C_2N`$ sufficient for eventual Goldbach; it is weaker than the full Hardy–Littlewood asymptotic but still yields $`\gg \frac{N}{(\log N)^2}`$ prime-pair representations, much stronger than mere existence.
- [0066 — Type-II reciprocal projection and the remaining fixed-target discrepancy (PDF)](docs/0066-type-ii-reciprocal-projection-and-the-remaining-discrepancy.pdf) — proves both directions of the short-cofactor modular-inverse identity, pins the external Lean reduction to its source commit, and rewrites the residual as a signed average of two-prime linear-form correlations; the required $`o(n)`$ cancellation remains open.
- [0067 — Reciprocal Fourier diagonalization of the fixed-target Type-II sum (PDF)](docs/0067-reciprocal-fourier-diagonal-and-off-diagonal.pdf) — uses exact finite Fourier inversion and modular-inverse reciprocity to split the residual into equal-frequency diagonal and reciprocal-phase off-diagonal pieces, with per-modulus Parseval bounds and an explicit Möbius/geometric-sum formula; the cross-prime dispersion estimate and diagonal major-arc matching remain open.
- [0068 — Low induced-modulus resonances in the Type-II square (PDF)](docs/0068-low-induced-modulus-resonances-in-the-type-ii-square.pdf) — $`\displaystyle\sum_{L<u,v\le B}c_U(u)c_U(v)\int_{\mathcal R_{u,v}(n)}P_u(\alpha)P_v(\alpha)e(-n\alpha)\,d\alpha=o(n)`$ for $`q\le n^{1/20}`$; unresolved: $`\max(r_u(q),r_v(q))>n^{1/40}`$.

- [0069 — Reciprocity transfer and prime-modulus dispersion (PDF)](docs/0069-reciprocity-transfer-prime-modulus-dispersion.pdf) — $`\mathcal E_q(B;A)=\sum_{a\bmod q}^{*}E(q,a;A)e(B\bar a/q)`$; $`\sum_{B\bmod q}|\mathcal E_q(B;A)|^2=q\sum_{a\bmod q}^{*}|E(q,a;A)|^2`$; target: $`\sum_{q\asymp Q}\mathcal V(q;A)=o(\mathcal N(Q))`$.
- [0070 — Prime-residue variance from exact collision counting (PDF)](docs/0070-prime-residue-variance-collision-bound.pdf) — $`\mathcal V(q;A)=\sum_{p_1\equiv p_2\;(\bmod q)}w_{p_1}\overline{w_{p_2}}-\frac{|M|^2}{q-1}=\sum_p|w_p|^2-\frac{|M|^2}{q-1}\ (p<q)`$; $`\sum_{B\bmod q}|\mathcal E_q(B;A)|^2=q\mathcal V(q;A)`$; $`\mathcal R_{\rm centered}\ll_\varepsilon B_2^{1+2\varepsilon}n^{3/2}(\log n)^{O(1)}=n^{11/6+2\varepsilon}(\log n)^{O(1)}\not=o(n)`$; $`\mathcal R_{\rm mean}+\mathcal R_{q\mid n}\ll_\varepsilon B_2^{1+2\varepsilon}(\log n)^{O(1)}=o(n)`$.
- [0071 — Kloosterman-fraction structure in the reciprocal Type-II sum (PDF)](docs/0071-kloosterman-fraction-interface.pdf) — Reciprocal phase: $`\exp\!\left(-2\pi i\,\frac{n(k-h)\overline{p}_q}{q}\right)`$, $`\overline{p}_q\equiv p^{-1}\pmod q`$, $`\vartheta=-n(k-h)`$. Pascadi's external fixed-numerator estimate: $`\left|\sum_{\substack{1\le m,r\le R\\(m,r)=1}}\alpha_m\beta_r\exp\!\left(2\pi i\vartheta\frac{\overline m}{r}\right)\right|\ll\lVert\alpha\rVert_2\lVert\beta\rVert_2R^{1+o(1)}\left(R^{-1/12}+\frac{|\vartheta|^{1/32}}{R^{1/8}}+\frac{\sqrt{|\vartheta|}}{R}\right)`$, yielding an $`R^{-1/12+o(1)}`$ saving for $`|\vartheta|\ll R^{4/3}`$. In the actual Type-II sum, the factor $`\exp\!\left(2\pi i\,\frac{nk}{pq}\right)`$ couples $`p`$ and $`q`$, and the Fourier coefficients $`\widehat f_{n,p}(k)`$ and $`\widehat f_{n,q}(h)`$ remain frequency-dependent. The required estimate $`\sum_{\substack{P,Q\ \mathrm{dyadic}\\P,Q>\sqrt n}}\left|\mathfrak K_n(P,Q)\right|=o(n)`$ remains open.
- [0072 — A low-prime-pair bound for the reciprocal Type-II off-diagonal (PDF)](docs/0072-low-prime-pair-offdiagonal-bound.pdf) — **research argument; not yet Lean-formalized**;     $`X=n^{2/3}(\log n)^{-1-\eta}`$; $`Y=\sqrt n\log n`$; $`F_{p,q}=0\ (p<q\le X)`$; $`|D_{p,q}|\ll B_2^2(\log n)^2/(B_1q)\ (q\le Y)`$; $`|D_{p,q}|\ll B_2^2(\log n)^2/n\ (q\ge Y)`$; $`F_{p,q}\ne0\Rightarrow n/(2B_2)<q<n/(B_1+1)`$; $`\sum_{p<q\le X}(\log p)(\log q)O_{p,q}=o(n)`$.
- [0073 — RH cancellation in the cofactor moments extends the diagonal-only range (PDF)](docs/0073-rh-cofactor-moment-extension.pdf) — uses the RH Mertens bound to obtain uniform signed cofactor moments and proves an $`o(n)`$ estimate for the diagonal-only range up to a relative $`n^{-1/64}`$ of the threshold $`n/(2B_2)`$; the thin boundary layer and representation-bearing range remain open.
- [0074 — Summing the boundary denominator closes the diagonal-only range (PDF)](docs/0074-full-diagonal-only-range-to-reciprocal-threshold.pdf) — retains the pair-dependent denominator $`G_{p,q}=n-B_2(p+q)`$ and sums its reciprocal over prime pairs, extending the diagonal-only $`o(n)`$ estimate through $`q=n/(2B_2)`$; the upper tail and representation-bearing band remain open.
- [0075 — The upper-tail resolvent: an RH bound and the remaining twist (PDF)](docs/0075-upper-tail-resolvent-rh-and-twist.pdf) — proves a one-variable RH bound for the untwisted cofactor resolvent in the upper tail and isolates the remaining additive Möbius twist in the pole term; the required averaged $`o(n)`$ estimate is still open.
- [0076 — A small-divisor reduction of the upper-tail pole (PDF)](docs/0076-small-divisor-reduction-of-the-upper-tail-pole.pdf) — rewrites the cofactor tail using complementary small divisors, proves an RH bound for the zero-frequency part, and reduces the oscillatory part to a modular-resonance factor with an exact average over all nonzero residues; the weighted prime-pair estimate remains open.
- [0077 — A Laplace--Dirichlet factorization of the upper-tail pole (PDF)](docs/0077-laplace-dirichlet-factorization-of-the-upper-tail-pole.pdf) — gives an exact Laplace representation, a denominator-weighted resonance average, and an improved absolute bound $`O_\varepsilon(n^{17/16+\varepsilon}(\log n)^3)`$ for the oscillatory pole component; the zero-frequency aggregate and the full upper-tail pole estimate remain open.
- [0078 — Second-moment dispersion and the rigid diagonal (PDF)](docs/0078-second-moment-dispersion-and-rigid-diagonal.pdf) — expands the Laplace prime-sampling second moment exactly, proves that its zero-frequency diagonal consists only of $`b_1=b_2,\ p_1=p_2`$, and gives an RH reciprocal-prime kernel bound plus a near-collision count; the pointwise RH remainder accumulates to $`O_\varepsilon(n^{7/2+\varepsilon})`$, so the averaged off-diagonal estimate remains open.
- [0079 — The reciprocal-prime kernel after continuous averaging (PDF)](docs/0079-reciprocal-prime-kernel-after-continuous-averaging.pdf) — combines the phase difference with its denominator, transforms the continuous prime main term exactly, factors the two signed cofactor sums into $`S_U(u)T_U(u)`$, and proves a weighted $`T_U(u)`$ bound plus a sharper RH resolvent bound retaining $`(B_1+1-u)^{-1}`$; the resulting continuous aggregate is $`O_\varepsilon(n^{61/48+\varepsilon})`$, not yet $`o(n)`$, and the prime-sum replacement errors remain open.
- [0080 — The real projection of the upper-tail pole (PDF)](docs/0080-real-projection-of-the-upper-tail-pole.pdf) — proves the global Goldbach discrepancy is real by conjugation symmetry, projects the pole onto the sine kernel, and shows the zero-frequency $`-1`$ term is purely imaginary; obtains a uniform $`O(1/a)`$ continuous kernel and an $`O_\epsilon(n^\epsilon)`$ RH prime-sum replacement error, while the oscillatory aggregate remains open.
- [0081 — Integer-shift cancellation in the first continuous region (PDF)](docs/0081-integer-shift-cancellation-in-the-first-continuous-region.pdf) — uses the integral shift $`v=b+u`$ to remove the integer cofactor from the sine phase, proves smooth-kernel difference bounds, and applies two discrete summations by parts with RH cofactor partial sums to show the first geometric region contributes $`O_\varepsilon(n^{15/16+\varepsilon}(\log n)^2)=o(n)`$; the other two regions and prime-sum replacement errors remain open.
- [0082 — The full continuous real pole by two-variable dispersion (PDF)](docs/0082-full-continuous-real-pole-by-two-variable-dispersion.pdf) — decomposes the real continuous pole into its three exact geometric regions, proves the required four finite-difference bounds for each kernel, and applies two signed RH Abel summations to obtain $`O_\varepsilon(n^{15/16+\varepsilon}(\log n)^2)=o(n)`$ for the entire continuous main term; the discrete prime-sampling errors remain open.

- [Exact rational weighted-cap verifier](scripts/verify_zhao_weighted_cap.py) — checks the sub-100 fixed-class tail constant using rational arithmetic only.
- [Exact rational Abel-envelope verifier](scripts/verify_count_envelope_abel.py) — exhaustively checks the finite cumulative-count summation-by-parts identity and a counterexample to the invalid intervalwise shortcut.
- [High-class rational cap certificate](certificates/zhao_high_class_caps.json) and [verifier](scripts/verify_zhao_high_class_caps.py) — replay all nine first-zero intervals and the uniform suffix, giving the explicit common caps $`a_\infty\leq0.361836`$ and $`b_\infty\leq0.085626`$.
- [Low/medium prefix-class cap certificate](certificates/zhao_prefix_class_caps.json) and [verifier](scripts/verify_zhao_prefix_class_caps.py) — replay the two remaining first-zero bands and their exact $`T`$ caps.
- [Unrestricted aggregate T-budget verifier](scripts/verify_zhao_global_T_budget.py) — evaluates the rational upper bound for the union weighted sum at $`\Lambda=733/500`$.
- [High-suffix shifted T-budget verifier](scripts/verify_zhao_high_suffix_T_budget.py) — exactly replays the shifted unrestricted bound and the branchwise $`T`$-square cap fill using rational arithmetic only.
- [High-suffix pair-energy verifier](scripts/verify_zhao_high_suffix_pair_energy.py) — exactly replays the aggregate detector bounds and the valid uniform-cap $`R+T`$ estimate using rational arithmetic only.
- [Active unrestricted count-mesh verifier](scripts/verify_zhao_active_count_mesh.py) — checks 21 active first-zero boxes at 65 detector levels each; floating-point scans shortlist rational scales that are then replayed with rational enclosures.
- [Active rankwise $`R/T`$ cap verifier](scripts/verify_zhao_active_rank_caps.py) — replays the three low-zero allocations, support caps, and countable aligned-cap greedy energy used in Note 0029.
- [Active joint packet verifier](scripts/verify_zhao_active_joint_packet.py) — builds classwise joint-mass LP bounds, rationalizes candidate duals, checks every dual inequality exactly, and closes the active branch allocations.
- [Integer-knot compression verifier](scripts/verify_goldbach_integer_knot_compression.py) — exactly checks finite truncations of the cumulative arithmetic matrix identity and the unit-cell spline orthogonality/energy identity.
- [Discrete tail-Sobolev verifier](scripts/verify_goldbach_discrete_tail_bilinear.py) — exactly checks finite local-defect telescoping, the tail-transform quadratic-form identity, and the discrete energy identity with rational toy data.
- [Three-point tent-stencil verifier](scripts/verify_goldbach_tent_stencil.py) — checks the exact rational tent correlations for offsets -3 through 3 and their unit total mass.
- [Goldbach Riesz-support verifier](scripts/verify_goldbach_riesz_support.py) — exactly checks a rational toy tail-transform identity and the finite congruence eliminations on the central support interval.
- [Dyadic character-weight verifier](scripts/verify_goldbach_dyadic_character_weights.py) — checks the exact primitive odd-character counts and geometric conductor weights in Note 0048 with integer and rational arithmetic for $`2\leq k\leq256`$.
- [Dyadic ratios-average verifier](scripts/verify_goldbach_dyadic_ratios_average.py) — checks the exact finite geometric identity, normalized conductor weights, weighted drop mean, and full endpoint tail with rational arithmetic for $`1\leq m\leq256`$; it does not validate the ratios recipe.
- [Dyadic recurrence verifier](scripts/verify_goldbach_dyadic_recurrence.py) — checks the exact primitive/inherited odd-character counts, the one-step recurrence coefficients, and the complete $`2^{-R}`$ tail identity for all $`2\leq j\leq256`$.
- [Primitive dyadic orthogonality verifier](scripts/verify_goldbach_primitive_dyadic_orthogonality.py) — exhaustively checks the four-residue character kernel and exact short-support diagonalization with rational arithmetic for moduli $`8`$ through $`1024`$.
- [Unitary saturation identity verifier](scripts/verify_goldbach_unitary_saturation.py) — checks the exact finite damped trace sum and its split into linear-growth and saturated modes with rational arithmetic for $`1\leq M\leq256`$; it verifies a random-matrix model only.
- [Spectral non-concentration obstruction verifier](scripts/verify_goldbach_spectral_nonconcentration_obstruction.py) — checks the exact finite-dimensional countermodel from Note 0044: simple spectrum, large rank, small $`\frac{\lVert T\rVert_{\mathrm{op}}}{\lVert T\rVert_{\mathrm{HS}}}`$ ratio, but block concentration and effective dimension both equal to one.


## Primary references

1. G. Bhowmik and L. Grimmelt, [*The exceptional set of the Goldbach problem*](https://doi.org/10.1007/s10476-026-00191-z), *Analysis Mathematica* 52 (2026), 767–808.
2. J. Pintz, [*A new explicit formula in the additive theory of primes with applications. II. The exceptional set in Goldbach's problem*](https://arxiv.org/abs/1804.09084) (2018).
3. H. Li and Z. Liu, [*Fourth moments of prime exponential sums and exceptional sets for sums and differences of primes*](https://arxiv.org/abs/2610.26756) (2026). Their result is conditional on a uniform zero-free hypothesis: every nontrivial zero $`\rho`$ of every primitive Dirichlet $`L`$-function satisfies $`\Re(\rho)\leq\Theta<11/12`$.
4. J. Pintz and I. Althöfer, [*The Goldbach exceptional set: an exponent 7/12 and conditional refinement*](https://arxiv.org/abs/2610.15559) (2026); the title refers to an exceptional-set bound with exponent $`7/12`$, with a further conditional refinement.
5. G. Zhao, [*The exceptional set of Goldbach problem and Linnik's constant*](https://arxiv.org/abs/2511.05631) (2026), proving unconditionally that $`E(X)=O(X^{7/10})`$, where $`E(X)`$ counts exceptional even integers up to $`X`$.
6. L. Schiavone, [*A computer-assisted 23/33 + $`\varepsilon`$ bound for the exceptional set in the binary Goldbach problem*](https://lorenzoschiavone.com/writing/goldbach-exceptional-set-bound/) (2026), unrefereed. It claims that, for every $`\varepsilon>0`$, $`E(X)=O_\varepsilon(X^{23/33+\varepsilon})`$. The paper itself identifies the analytic interface with Zhao and Pintz as requiring independent review.
7. S. Zhou, [*Position-Preserving Zero-Packet Optimization for the Binary Goldbach Exceptional Set*](https://doi.org/10.5281/zenodo.22072882), version 2 (August 23, 2026), unrefereed. It claims that, for every $`\varepsilon>0`$, $`E(X)=O_\varepsilon(X^{183/263+\varepsilon})`$. Its method keeps the zero positions in each character class coupled to the corresponding union constraints, deriving cross-class concentration restrictions and a finite interval-safe optimization. The accompanying [exact-replay archive](https://zenodo.org/records/22072335) lists rational certificates, source-audit notes, and Python verification scripts. The analytic argument and the finite replay both require independent checking.
