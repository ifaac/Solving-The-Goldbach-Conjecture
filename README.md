# Solving the Goldbach Conjecture

**Status (30 November 2026): this repository does not contain a proof of the strong Goldbach conjecture.** The Dirichlet-GRH premise used by Li–Liu is discharged by the formally verified theorem for all Dirichlet $L$-functions; Note 0045 records the implication to their $\mathrm{GRH}(N)$. The verified Riemann hypothesis also gives the published at-most-four-primes consequence (Note 0046), not the two-prime conclusion. An unrefereed external preprint claims that the stronger spectral hypothesis $R$ fails asymptotically (Note 0047; not independently verified); the weaker Li–Liu hypothesis $S$ remains unresolved and is the one needed for their Goldbach theorem.

Notes 0036–0041 analyze a stronger full-operator-norm route. Notes 0042–0043 isolate the Goldbach-vector target and show that its exact support removes all difference lines and higher sum lines. Note 0044 rules out a generic rank/Hilbert–Schmidt shortcut to directional non-concentration. Notes 0048–0051 isolate the dyadic second moment: Note 0049 independently derives both deterministic counterterm coefficients; Note 0050 proves an exact recurrence and an $O_c((\log N)^{-2})$ low-conductor tail under GRH; Note 0051 checks the geometric averaging algebra conditional on the ratios recipe.

Note 0052 gives an exact primitive-character orthogonality kernel modulo $2^j$: short polynomials diagonalize below $2^{j-2}$, while extending support past that threshold exposes an explicit Goldbach sum line $n+m=2^{j-1}$. Note 0053 proves that this weighted line is only $O(1)$ on dyadic targets by a short-interval Selberg sieve, so it cannot supply the missing $L^2$ term. Note 0054 identifies the missing coefficient with the saturated high-mode tail of an exact Haar-unitary trace model; this is a structural analogy only, not a result about Dirichlet characters.

Note 0055 audits the exceptional-set exponent. Li–Liu's minor-arc fourth-moment bound is of size $X^{5/2}$ up to logarithmic factors and, by Parseval, yields an exceptional-set bound of size $X^{1/2}$ up to logarithmic factors. Improving the exponent $1/2$ through this same transfer requires a power saving in the fourth moment; forcing zero exceptions by this direct Parseval route would require a fourth moment of size $o(X^2)$. Our dyadic scalar-moment work has not established either gain. The primitive-family second-moment estimate and the full pointwise Goldbach-directional spectral bound both remain open. Verified certificates are evidence for their stated finite inequalities only, not for the conjecture itself.


## STOP PRESS — New partial theorem discovered 30 November 2026

**Discovery date: 30 November 2026.** Research Note 0072 establishes the following unconditional sublinear estimate for the low-prime-pair part of the reciprocal Type-II off-diagonal. This is a new partial theorem in the binary Goldbach approach; it is **not** a proof of the full Goldbach conjecture.

For every fixed $\eta>0$, set

$$
X_n=\frac{n^{2/3}}{(\log n)^{1+\eta}},
\qquad
B_1=\lfloor n^{1/4}\rfloor,
\qquad
B_2=\lfloor n^{1/3}\rfloor.
$$

Define the restricted pair set

$$
(p,q)\in\mathcal D_n(X_n)
\iff
(p,q)\in\mathcal D_n,\qquad \sqrt n<p<q\le X_n.
$$

Then

$$
\boxed{
\sum_{(p,q)\in\mathcal D_n(X_n)}
(\log p)(\log q)\,O_{p,q}
=o(n).
}
$$

Throughout this range, the exact pairwise reduction is

$$
F_{p,q}=0,\qquad O_{p,q}=-D_{p,q}
\quad\bigl((p,q)\in\mathcal D_n(X_n)\bigr).
$$

The diagonal estimate in the first range is

$$
|D_{p,q}|\ll \frac{n^{5/12}(\log n)^2}{q}
\qquad
(\sqrt n<q\le\sqrt n\log n).
$$

In the second range it is

$$
|D_{p,q}|\ll n^{-1/3}(\log n)^2
\qquad
(\sqrt n\log n\le q\le X_n).
$$

The support of the complementary reciprocal term is confined to

$$
F_{p,q}\ne0
\quad\Longrightarrow\quad
\frac{n}{2B_2}<q<\frac{n}{B_1+1}.
$$

**Remaining gap:** the range $q>X_n$ is not controlled by this theorem; the full estimate $V_n^{\mathrm{off}}=o(n)$ remains unproved.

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
- [0021 — Interval-safe common-measure relaxation (PDF)](docs/0021-interval-safe-common-measure-relaxation.pdf) — gives the exact common-order finite-prefix and uniform-tail reduction from classwise $R/T$ caps and unrestricted aggregate budgets, without assuming a global bound on the total number of zeros.
- [0022 — Zhao positional R/T cap inputs (PDF)](docs/0022-zhao-positional-r-and-t-cap-inputs.pdf) — separates Zhao’s fixed-class and unrestricted zero-density inequalities, derives the positional count-to-Abel caps, and records the exact weighted-kernel tail bound.
- [0023 — Countable aligned cap-mass lemma (PDF)](docs/0023-countable-aligned-cap-mass-lemma.pdf) — proves the common-order weak-submajorization bound and reduces the uniform tail to an exact greedy fill.
- [0024 — Zhao zero-location case tree (PDF)](docs/0024-zhao-zero-location-case-tree.pdf) — records the source's first-zero count cutoffs and justifies taking the first four ordered character classes as the exceptional prefix.
- [0025 — Shifted high-suffix T budget (PDF)](docs/0025-high-suffix-shifted-T-budget.pdf) — applies Zhao’s unrestricted weighted-density estimate to classes 5 and later using their imported first-zero lower bound $0.857$; in the branch $\lambda_{1,1}\geq0.702$ it certifies a $T$-only square contribution below $0.620$, but does not close the full $R+T$ packet-energy inequality.
- [0026 — High-suffix pair energy (PDF)](docs/0026-high-suffix-pair-energy.pdf) — combines an unrestricted aggregate $R$-budget, a four-zero fixed-class detector split giving the uniform cap $R_\nu\leq0.203883$, shifted $T$ caps and the countable aligned-cap lemma to bound classes 5 and later by $0.881664$; no interval-specific class alignment is assumed, and the first four classes remain open.
- [0027 — Rankwise zero-count and cap alignment (PDF)](docs/0027-rankwise-zero-count-and-cap-alignment.pdf) — formalizes how unrestricted zero-count bounds can generate valid rankwise class caps and records why first-zero interval rows cannot simply be treated as successive class positions.
- [0028 — Middle-case prefix caps (PDF)](docs/0028-middle-case-prefix-caps.pdf) — $N_*=3,4$; $R/T$ caps at $1.44$ and $1.466$; $\sum R+\sum T>1$; unresolved: position-preserving subfamily optimization.
- [0029 — Pointwise minor-arc and active rankwise frontier (PDF)](docs/0029-pointwise-minor-arc-and-active-rankwise-frontier.pdf) — separates the pointwise Fourier-coefficient target from exceptional-set bounds and records the active first-zero branch replay, its closed/open allocation counts, and remaining gaps.
- [0030 — Joint packet-energy closure in the active Goldbach branch (PDF)](docs/0030-active-branch-joint-packet-closure.pdf) — uses Zhao's logarithmic zero cutoff to strengthen the second low-zero position and closes all feasible allocations in the $[0.40,0.60]$ first-zero branch.
- [0031 — Pointwise target and spectral-operator route (PDF)](docs/0031-pointwise-target-and-spectral-operator-route.pdf) — contrasts the individual minor-arc coefficient target with Li–Liu's conditional operator-norm route.
- [0032 — Exact norm form of spectral hypothesis S (PDF)](docs/0032-exact-norm-form-of-spectral-hypothesis-S.pdf) — derives that the existence of an admissible $S$-width is equivalent to $\|T_N\|/\mathfrak S(N)\to0$ for all sufficiently large even moduli; identifies the actual unresolved analytic estimate.
- [0033 — Basis-invariant directional spectral bound (PDF)](docs/0033-basis-invariant-directional-spectral-bound.pdf) — proves a basis-invariant Cauchy–Schwarz bound using nonzero eigenspace masses, gives an explicit eventual prime-power margin, and reduces the remaining directional route to a uniform spectral non-concentration estimate.
- [0034 — Fejér time-correlation criterion (PDF)](docs/0034-fejer-time-correlation-criterion.pdf) — proves that the largest nonzero spectral block is bounded by a Fejér average of the Goldbach vector's unitary time-correlation; isolates a uniform long-window correlation estimate as a sufficient new input.
- [0035 — Fejér energy and effective spectral dimension (PDF)](docs/0035-fejer-squared-correlation-and-effective-dimension.pdf) — proves a finite-window Fejér inequality for the largest nonzero spectral block mass. The sufficient hypothesis is that, uniformly for all sufficiently large even $N$, the integral of the squared time-correlation satisfies $\int_{-L_N}^{L_N}|\Phi_N(t)|^2\,dt\le C_\varepsilon$, where $L_N=(\log N)^{8+2\varepsilon}$ and $C_\varepsilon$ is independent of $N$. This would imply $\rho_N^{\mathrm{block}}\ll_\varepsilon(\log N)^{-4-\varepsilon}$ and, by Note 0033, the pointwise Goldbach conclusion. **This uniform integral bound is an unproved hypothesis; Note 0035 does not establish it.**
- [0036 — Type-II intermediate window and cumulative kernel (PDF)](docs/0036-type-ii-intermediate-window-and-cumulative-kernel.pdf) — records Meng's unrefereed reduction of Hypothesis $S$ to signed prime-pair cancellation on $bN^2<XY<N^{6\log\log N}$; summarizes the outer truncation and the scope of the global absolute-value warnings.
- [0037 — Weighted Sobolev form of the Type-II discrepancy (PDF)](docs/0037-weighted-sobolev-form-of-type-ii-discrepancy.pdf) — rewrites the arithmetic and continuous kernels as an exact quadratic-form discrepancy on a weighted Sobolev space; gives the tail transform and neighboring-cutoff coupling constraints.
- [0038 — Integer-knot compression of the Goldbach discrepancy operator (PDF)](docs/0038-integer-knot-compression-of-goldbach-discrepancy.pdf) — proves the arithmetic operator is supported on the weighted integer-cell subspace, bounds the continuous model's bubble and mixed blocks by explicit logarithmic savings, and reduces the leading norm to a discrete cumulative prime-power matrix; that matrix estimate remains open.
- [0039 — Discrete tail-Sobolev form of the Goldbach matrix (PDF)](docs/0039-discrete-tail-sobolev-form-of-goldbach-matrix.pdf) — takes mixed finite differences of the cell-averaged continuous model and writes the remaining matrix exactly as a signed local prime-power defect tested against discrete Sobolev tails; the uniform bilinear estimate remains open.
- [0040 — Resonant-band support of the local Goldbach defect (PDF)](docs/0040-resonant-band-support-of-local-goldbach-defect.pdf) — uses the distributional mixed derivative of the continuous model to prove that the local defect is supported only within one lattice step of the sum/difference congruence bands (with a separately bounded-width boundary row).
- [0041 — The three-point stencil of the local Goldbach model (PDF)](docs/0041-three-point-stencil-of-local-goldbach-model.pdf) — derives the universal unit-tent correlations $1/6$, $2/3$, $1/6$ for neighboring resonant diagonals, giving a local asymptotic formula for the arithmetic-minus-continuous defect; the prime-pair bilinear estimate remains open.
- [0042 — Why the full spectral norm is stronger than the Goldbach target (PDF)](docs/0042-full-norm-versus-goldbach-directional-target.pdf) — distinguishes the shifted-prime-pair strength of the full operator-norm route from the one-vector Goldbach discrepancy, and restores the directional non-concentration route as the primary target.
- [0043 — Compact support of the Goldbach Riesz vector in cumulative coordinates (PDF)](docs/0043-compact-support-of-goldbach-riesz-vector.pdf) — derives the Riesz vector's exact support in $[N/3,2N/3]$, evaluates its tail transform, and proves that its scalar quadratic form sees only the Goldbach sum line $n+m=N$, with the continuous model contributing exactly $c_\phi\mathfrak S(N)$.
- [0044 — Why spectral dimension and Hilbert–Schmidt control do not force directional spread (PDF)](docs/0044-spectral-dimension-does-not-force-directional-spread.pdf) — constructs simple-spectrum, full-rank finite-dimensional operators with fixed Hilbert–Schmidt norm and vanishing operator norm relative to rank, while the chosen vector remains entirely in one eigenspace; this rules out a generic rank/HS shortcut to the Fejér criteria.
- [0045 — Discharging the Dirichlet-GRH premise in the Li–Liu route (PDF)](docs/0045-discharging-dirichlet-grh-premise.pdf) — verifies that the formally checked GRH theorem for every Dirichlet $L$-function implies Li–Liu’s GRH(N) for every even $N$, leaving the additional spectral and Goldbach-specific estimates unresolved.
- [0046 — A four-prime consequence of the verified Riemann hypothesis (PDF)](docs/0046-four-prime-consequence-of-verified-rh.pdf) — combines the published $10^{14}$ finite binary Goldbach verification with Kaniecki’s RH criterion to deduce that every even positive integer is a sum of at most four primes; explicitly does not claim binary Goldbach.
- [0047 — An external Maier-matrix claim against the stronger spectral hypothesis R (PDF)](docs/0047-maier-matrix-claim-against-spectral-R.pdf) — records Yilin Liu’s unrefereed claim that $R$ fails on many moduli in every large dyadic interval under the now-discharged GRH premise; explicitly flags the proof as unaudited and distinguishes $R$ from the still-open $S$.
- [0048 — A dyadic logarithmic-derivative moment forced by spectral hypothesis S (PDF)](docs/0048-dyadic-second-moment-for-spectral-S.pdf) — records an exact primitive-conductor decomposition and the two-term $L'/L$ second-moment asymptotic that $S$ necessarily implies along powers of two; ratios-predicted and numerically reported, but not independently verified.
- [0049 — Independent expansion of the dyadic diagonal counterterms (PDF)](docs/0049-independent-dyadic-diagonal-counterterms.pdf) — derives the $L^2$ and $L$ coefficients of $D_{2^k}(2c/L)+K_{2^k}(c/L,c/L)$ with an $O_c(1)$ remainder, using Euler products, zeta Laurent expansions, and the gamma-factor derivative; it does not assume the ratios recipe.
- [0050 — Negligibility of the low-conductor tail in the dyadic moment (PDF)](docs/0050-dyadic-moment-low-conductor-tail.pdf) — uses verified Dirichlet GRH and the standard zero-counting formula to bound each primitive logarithmic derivative by $O_c((\log N)^2)$, using an exact one-step conductor recurrence to reduce the moment to the top $O(\log\log N)$ dyadic conductors with an $O_c((\log N)^{-2})$ tail.
- [0051 — Exact averaging of the dyadic primitive-conductor ratios terms (PDF)](docs/0051-exact-dyadic-conductor-ratios-average.pdf) — proves the finite geometric averaging identity and shows how the local $2-2^w$ factor and the mean conductor drop recover the global $\log(2\pi)-\psi_0(3/4)$ coefficient in the ratios prediction; explicitly conditional on that prediction.
- [0052 — Primitive dyadic orthogonality and short prime-polynomial diagonalization (PDF)](docs/0052-primitive-dyadic-orthogonality.pdf) — derives the exact four-residue orthogonality kernel for primitive odd characters modulo $2^j$, diagonalizes short polynomials below $2^{j-2}$, then shows that the only off-diagonal class below half-modulus is $n+m=2^{j-1}$, an explicit Goldbach line.
- [0053 — The dyadic Goldbach line in primitive orthogonality is only of order one (PDF)](docs/0053-dyadic-goldbach-line-upper-bound.pdf) — uses a short-interval Selberg sieve to prove the weighted off-diagonal line is $O(1)$ for dyadic targets, so it cannot furnish the missing $L^2$ term in the required primitive $L'/L$ moment.
- [0054 — The missing dyadic moment coefficient as a unitary saturation tail (PDF)](docs/0054-unitary-saturation-tail-for-dyadic-moment.pdf) — gives an exact Haar-unitary trace calculation whose saturated high-mode tail is $e^{-2c}/(2c)$, exactly the coefficient missing between the short prime-polynomial diagonal and the required primitive $L'/L$ moment; explicitly a model analogy, not a Dirichlet theorem.
- [0055 — The square-root exceptional-set exponent and its moment threshold (PDF)](docs/0055-the-square-root-exceptional-set-moment-threshold.pdf) — derives the Parseval inequality linking the exceptional-set count to the minor-arc fourth moment. A power saving over $X^{5/2}$ is needed to beat the $X^{1/2}$ exponent; a fourth-moment bound of $o(X^2)$ would force zero exceptions by this direct route. This is separate from the still-open pointwise Goldbach-directional spectral route.
- [0056 — The Li–Liu square-root exceptional-set bound after Dirichlet GRH verification (PDF)](docs/0056-li-liu-square-root-bound-from-verified-dirichlet-grh.pdf) — instantiates Li–Liu's conditional theorem at the formally verified Dirichlet-GRH endpoint; the resulting square-root exceptional-set bound does not eliminate all exceptions.
- [0057 — Structural audit of the local additive-energy proposition (PDF)](docs/0057-audit-of-local-additive-energy-proposition.pdf) — audits the local reductions in Proposition 3 and checks the quantitative compatibility of the global progression-extraction/Freiman-lift chain; the cited GRH and additive-combinatorial theorems remain external inputs, and the resulting exceptional-set bound still permits isolated exceptions.
- [0058 — The singleton obstruction for additive-energy exceptional-set bounds (PDF)](docs/0058-singleton-obstruction-for-additive-energy-methods.pdf) — proves that the local energy inequality is automatically compatible with sufficiently small exceptional sets, including a singleton, and explains why a global bound that still diverges cannot establish zero exceptions.
- [0059 — Digit-set extremizers and the quantitative ceiling of progression energy (PDF)](docs/0059-digit-set-obstruction-for-progression-energy.pdf) — verifies a base-prime digit construction whose every arithmetic-progression intersection satisfies the same logarithmic-power-12 or logarithmic-power-5 energy inequality, showing that the inequality alone cannot yield savings stronger than the log X divided by log log X scale.
- [0060 — The primitive Dirichlet Ratios hypothesis as a pointwise Goldbach bridge (PDF)](docs/0060-primitive-dirichlet-ratios-pointwise-goldbach.pdf) — shows that the primitive 2/2 Ratios Conjecture would imply the pointwise Goldbach asymptotic; the Dirichlet-GRH premise is already formally verified, so the Ratios input is the only additional hypothesis.
- [0061 — A diagonal aggregate parity-ratios criterion for the Goldbach Riesz vector (PDF)](docs/0061-aggregate-goldbach-ratios-error.pdf) — reduces the missing input to the parity-filtered mixed-derivative error tested against a countable diagonal family of rational Mellin weights and summed over primitive conductors dividing each even N; GRH is discharged by Note 0045.
- [0062 — The GRH baseline and the missing cancellation in the aggregate Goldbach error (PDF)](docs/0062-grh-baseline-for-aggregate-ratios-error.pdf) — $\mathfrak E_N(f)\ll N^{1+2\eta+o(1)}$; target: $\mathfrak E_N(f)=o(N)$.
- [0063 — A single aggregate error for the exact Goldbach sum detector (PDF)](docs/0063-exact-sum-detector-aggregate-goldbach.pdf) — uses the fixed nonseparable sum detector (W(u,v)=w(u+v)) to isolate (m+n=N) exactly and reduces the pointwise Goldbach asymptotic to one truncated, parity-filtered, divisor-aggregated error (o(N)); the remaining cancellation estimate is unproved.
- [0064 — The finite character projection and why the long tail carries Goldbach (PDF)](docs/0064-finite-character-projection-and-the-long-tail.pdf) — proves the exact finite orthogonality identity: primitive-conductor aggregation reconstructs the additive congruence, and Dirichlet polynomials shorter than (N/2) cannot even see the Goldbach line. The missing term must come from the long prime/zero remainder, not free averaging over conductors.
- [0065 — A one-sided aggregate bound sufficient for binary Goldbach (PDF)](docs/0065-one-sided-aggregate-bound-for-goldbach.pdf) — gives a fixed-margin one-sided criterion above (-2 C₂ N) sufficient for eventual Goldbach; it is weaker than the full Hardy–Littlewood asymptotic but still yields ≫ N/(log N)² prime-pair representations, much stronger than mere existence.
- [0066 — Type-II reciprocal projection and the remaining fixed-target discrepancy (PDF)](docs/0066-type-ii-reciprocal-projection-and-the-remaining-discrepancy.pdf) — proves both directions of the short-cofactor modular-inverse identity, pins the external Lean reduction to its source commit, and rewrites the residual as a signed average of two-prime linear-form correlations; the required (o(n)) cancellation remains open.
- [0067 — Reciprocal Fourier diagonalization of the fixed-target Type-II sum (PDF)](docs/0067-reciprocal-fourier-diagonal-and-off-diagonal.pdf) — uses exact finite Fourier inversion and modular-inverse reciprocity to split the residual into equal-frequency diagonal and reciprocal-phase off-diagonal pieces, with per-modulus Parseval bounds and an explicit Möbius/geometric-sum formula; the cross-prime dispersion estimate and diagonal major-arc matching remain open.
- [0068 — Low induced-modulus resonances in the Type-II square (PDF)](docs/0068-low-induced-modulus-resonances-in-the-type-ii-square.pdf) — $\displaystyle\sum_{L<u,v\le B}c_U(u)c_U(v)\int_{\mathcal R_{u,v}(n)}P_u(\alpha)P_v(\alpha)e(-n\alpha)\,d\alpha=o(n)$ for $q\le n^{1/20}$; unresolved: $\max(r_u(q),r_v(q))>n^{1/40}$.

- [0069 — Reciprocity transfer and prime-modulus dispersion (PDF)](docs/0069-reciprocity-transfer-prime-modulus-dispersion.pdf) —

  𝓔_q(B; A) = Σ_{a ∈ (ℤ/qℤ)×} E(q, a; A) · e(Ba⁻¹/q), where a·a⁻¹ ≡ 1 (mod q).

  Σ_{B mod q} |𝓔_q(B; A)|² = q Σ_{a ∈ (ℤ/qℤ)×} |E(q, a; A)|².

  Target: Σ_{q ≍ Q} 𝓥(q; A) = o(𝓝(Q)).
- [0070 — Prime-residue variance from exact collision counting (PDF)](docs/0070-prime-residue-variance-collision-bound.pdf) —

  𝓥(q; A) = Σ_{p₁ ≡ p₂ (mod q)} w_{p₁} overline(w_{p₂)} − |M|²/(q−1) = Σ_p |w_p|² − |M|²/(q−1),  (p < q).

  Σ_{B mod q} |𝓔_q(B; A)|² = q 𝓥(q; A).

  ℛ_centered ≪_ε B₂^(1+2ε) n^(3/2) (log n)^(O(1)) = n^(11/6+2ε) (log n)^(O(1)) ≠ o(n).

  ℛ_mean + ℛ_{q ∣ n} ≪_ε B₂^(1+2ε) (log n)^(O(1)) = o(n).
- [0071 — Kloosterman-fraction structure in the reciprocal Type-II sum (PDF)](docs/0071-kloosterman-fraction-interface.pdf) —

  e(−n(k−h)p̄_q/q),  p̄_q ≡ p⁻¹ (mod q).

  ϑ = n(k−h).

  |ϑ| ≤ R^(4/3) ⇒ R^(−1/12+o(1)).

  e(nk/(pq)) ≠ α(p)β(q).

  f̂_{n,p}(h+a) ≠ β_p(h)ν_a.
- [0072 — A low-prime-pair bound for the reciprocal Type-II off-diagonal (PDF)](docs/0072-low-prime-pair-offdiagonal-bound.pdf) —

  Xₙ = n^(2/3) (log n)^(−1−η);

  Y = √n log n;

  F(p,q) = 0  (p < q ≤ Xₙ);

  |D(p,q)| ≪ B₂² (log n)² / (B₁ q)  (q ≤ Y);

  |D(p,q)| ≪ B₂² (log n)² / n  (q ≥ Y);

  F(p,q) ≠ 0  ⇒  n/(2B₂) < q < n/(B₁+1);

  Σ_{p<q≤Xₙ} (log p)(log q) O(p,q) = o(n).