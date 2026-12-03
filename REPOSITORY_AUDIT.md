# Repository-wide mathematical claim audit

**Audit date:** 3 December 2026  
**Repository:** `ifaac/Solving-The-Goldbach-Conjecture`  
**Scope:** all 82 numbered TeX/PDF notes, the root README and its unnumbered claims, all rational verifier scripts, both JSON certificates, the Lean sources, and the CI workflows.

This is an evidence inventory and first-pass source audit. It is not a claim that every analytic inequality in 82 notes has already been independently rederived. Each item below states what kind of evidence exists and what that evidence does *not* establish. The remaining line-by-line mathematical proof audit is still required wherever the entry says the TeX derivation is unchecked.

## Status vocabulary

- **LEAN-PROVED** — the exact declaration and complete proof are in this repository's `./lean/` project and passed `lake build`.
- **FINITE-REPLAY** — a finite computation or rational certificate was replayed exactly. This validates only the listed finite arithmetic, not an infinite theorem or an analytic input.
- **EXTERNAL** — a result is attributed to a specific external paper or formally checked development. It is not a proof carried by this repository unless imported and verified here.
- **CONDITIONAL** — the conclusion follows only under named assumptions. The assumptions remain assumptions unless separately established.
- **INFORMAL-UNCHECKED** — a derivation is present in TeX/PDF, but its complete mathematical proof has not been independently checked or formalized in Lean.
- **OPEN** — the estimate or implication needed for the next stage is not proved in the repository.
- **CORRECTION-REQUIRED** — a concrete inconsistency or error has been identified and must be fixed before the affected signed argument can be used.

A note can carry several labels. For example, an exact finite identity inside a conditional research note can be **FINITE-REPLAY** while the analytic conclusion remains **CONDITIONAL + OPEN**. None of those labels is interchangeable with **LEAN-PROVED**.

## Executive findings

1. The repository has **82 numbered TeX sources and 82 matching PDFs**. All pairs exist in the Git tree.
2. **Note 0001 (Fourth-order smoothing kernel) is now fully formalized in this repository's Lean project and is the first complete note marked LEAN-PROVED.**
3. The in-repository Lean project now includes the complete Note 0001 development, alongside the arithmetic/algebra foundations and partial note modules. The imported note modules are `Note0001`, `Note0066`–`Note0070`, and `Note0072`–`Note0082`, plus `Goldbach/UpperTail/Arithmetic.lean` and `Goldbach/UpperTail/KernelAlgebra.lean`.
4. The full [Lean CI run 47162213160](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/actions/runs/47162213160) passed on PR-validation commit [`d9f6871`](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/commit/d9f68712c1c26315f29295559e9930871c06af9f): both the forbidden-placeholder/user-axiom scan and the complete `lake build` succeeded. The same Note 0001 Lean source is present on `main` in merge commit [`77b105f`](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/commit/77b105f88a50f9f978500c7bc4b7bc0c4f2d3ece). The push-triggered post-merge run [47162539378](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/actions/runs/47162539378) also passed the full placeholder scan and `lake build` on the merge commit.
5. The Note 0072 Lean file contains one supporting arithmetic lemma, `no_short_cofactor_representation`. It does not formalize the Fourier decomposition, geometric magnitude bounds, Chebyshev prime sums, or the final low-prime-pair ($`o(n)`$) estimate.
6. The root README's claim that the external Dirichlet-GRH theorem is formally verified is supportable as an **external** fact, but the external proof is not imported into this repository's Lean project. The external readable GRH Lean development is based on `lsernau/grh-lean` commit `72fead102f663d5c7a407964a13dc0cf9d977207`, and the repository's stated Lean/Mathlib versions differ from this project's pinned Lean 4.36.0 / Mathlib 4.36.0. See the [external theorem inventory](#external-results-and-bibliography).
7. The PDF workflow checks TeX compilation only. Markdown validation checks markup only. Neither verifies mathematics.
8. The rational-certificate replay workflow has now been enabled to trigger on certificate changes as well as script changes. Its first run is [46563837126](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/actions/runs/46563837126); its result must be recorded separately when the run finishes.
9. A sign error has been identified in the signed upper-tail pole chain in Notes 0075–0080. See [specific mathematical defect](#specific-mathematical-defect-found).

## Exact in-repository Lean declarations

The successful full Lean build compiles the declarations imported by `Goldbach.lean`, including:

- `Notes/Note0001.lean` (**complete note; LEAN-PROVED**): the explicit normalized smooth bump and fourth-order kernel; support, plateau, mass and moment identities; the `L¹` and all-orders derivative bounds; scaled-moment change of variables; Schwartz Fourier decay and Taylor estimates; shifted Poisson summation and its uniform central-frequency error; the finite Ramanujan-weighted coefficient and its reduced-residue/Farey–Poisson expansion; noncentral major/minor-arc decay; and the final major-arc and minor-arc Fourier bounds.
- `Arithmetic.lean`: `not_dvd_of_pos_lt`,
  `product_collision_forces_left_divides_right`,
  `product_collision_forces_right_divides_left`,
  `product_collision_is_diagonal`,
  and `upper_tail_denominator_positive`.
- `KernelAlgebra.lean`: `e_add`,
  `reciprocal_phase_factorization`,
  `laplace_exponent_separation`,
  `denominator_substitution`,
  `reciprocal_substitution_iff`,
  `real_part_real_over_imaginary`,
  `e_im`,
  `real_part_phase_term`,
  `e_nat_mul`,
  `geometric_sum_mul_one_sub`,
  `upper_tail_geometric_sum`,
  and `upper_tail_pole_sign_conversion`. It also defines the additive character `e`.
- `Notes/Note0066.lean`–`Notes/Note0070.lean` and `Notes/Note0072.lean`–`Notes/Note0082.lean`: partial supporting declarations catalogued in `lean/FORMALIZATION_STATUS.md`. These do not make those notes complete.

The Note 0001 module passed the repository's forbidden-placeholder/user-axiom scan and full `lake build` in [run 47162213160](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/actions/runs/47162213160); the post-merge main-branch verification also passed in [run 47162539378](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/actions/runs/47162539378). The other notes remain at the statuses shown in the ledger.

The latest successful PDF typesetting workflow is
[run 46555206021](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/actions/runs/46555206021).
Its “Compile every mathematical note” step succeeded; this verifies that the TeX files compile, and nothing about their mathematical validity.

## Numbered note inventory

The status below is at the **complete-note level**. A note may contain valid exact identities or plausible calculations; that does not make its whole result proved.

| Note | Main claim / mathematical content | Evidence classification and remaining obligation |
|---:|---|---|
| 0001 | Fourth-order smoothing kernel; explicit smooth bump, moment cancellation, Fourier decay, and Poisson/major-arc localization. | **LEAN-PROVED.** The complete bump/kernel construction, support and moment identities, derivative bounds, Fourier decay/Taylor estimates, shifted Poisson summation, Ramanujan/Farey–Poisson expansion, and final major/minor-arc bounds are formalized in `lean/Goldbach/Notes/Note0001.lean`. The module passed the forbidden-placeholder/user-axiom scan and full `lake build` in [run 47162213160](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/actions/runs/47162213160). |
| 0002 | Higher-order signed kernels built by Lagrange interpolation to cancel moments. | **INFORMAL-UNCHECKED.** The interpolation construction is explicit; positivity, support, moment identities, and all Fourier estimates have not been formalized in Lean or independently checked in full. |
| 0003 | Higher-order archimedean moment expansion for the smoothed zero-pair contribution. | **INFORMAL-UNCHECKED.** The stated moment cancellation and expansion depend on analytic uniformity and remainder estimates not checked in Lean. |
| 0004 | Sign-split zero-pair decomposition. | **INFORMAL-UNCHECKED.** The decomposition is presented in TeX; the full zero-family estimates and uniform error terms are not Lean-checked. |
| 0005 | Signed-kernel major-arc localization lemma. | **INFORMAL-UNCHECKED.** The Fourier/Poisson localization is written out but has no in-repository formal proof; all parameter and tail estimates need independent checking. |
| 0006 | Fixed-scale second-moment / minor-arc fourth-moment estimate. | **CONDITIONAL + OPEN.** The note develops a scale-dependent bound, but the resulting exponent does not close the target in the stated range. No complete Lean theorem. |
| 0007 | Singular-series truncation for primitive-character pairs. | **INFORMAL-UNCHECKED.** Gauss-sum, induced-character, and conductor-tail manipulations are presented in TeX; no complete Lean derivation or independent source-by-source audit. |
| 0008 | Truncated singular series and exceptional zero pairs. | **CONDITIONAL + INFORMAL-UNCHECKED.** The exceptional-pair reduction imports zero-density/zero-location information; the full conditional chain has not been formalized here. |
| 0009 | Higher-order archimedean factor and oscillatory integral estimates. | **INFORMAL-UNCHECKED.** Repeated integration by parts and uniform derivative/remainder estimates are stated, but not Lean-checked. |
| 0010 | Fourier-to-explicit-formula bridge. | **INFORMAL-UNCHECKED.** The finite Fourier and zero-sum bridge is written in TeX; the analytic explicit-formula and error controls are not formalized. |
| 0011 | Minor-arc fourth-moment target. | **OPEN.** This is a target/obstruction note; it explains why the available moment bounds do not supply the desired exponent. No theorem closing the target. |
| 0012 | Conditional exceptional-set benchmark under a uniform zero-free region. | **CONDITIONAL + EXTERNAL.** The claimed exceptional-set exponent depends on the named zero-free hypothesis and cited literature. The hypothesis is not proved by this note; no Lean proof here. |
| 0013 | Minor-arc bottleneck lemma. | **CONDITIONAL + OPEN.** The transfer from a suitable minor-arc estimate to an exceptional-set bound is a reduction; the needed pointwise/uniform input remains open. |
| 0014 | Fourth-moment square-root transfer. | **CONDITIONAL + EXTERNAL.** It instantiates Li–Liu's exceptional-set theorem under their uniform zero-location hypothesis. It does not eliminate all exceptions or prove binary Goldbach. |
| 0015 | Zhao–Li–Liu transfer obstruction. | **INFORMAL-UNCHECKED + OPEN.** The note identifies a mismatch between the available zero-family input and the needed uniform minor-arc estimate. The missing transfer is not proved. |
| 0016 | Zhao uniform-modulus aggregation. | **OPEN.** The note shows why separate per-modulus deficits do not automatically aggregate to the required global saving. |
| 0017 | Zhao–Li–Liu zero-family mismatch. | **OPEN.** The required conductor/height/real-part family control is not supplied by the imported estimate. |
| 0018 | Zhao packet-to-density test. | **OPEN.** Fixed-height packet control does not by itself yield the full conductor-height-real-part density needed downstream. |
| 0019 | Packet-aligned majorization and the 23/33 exceptional-set route. | **CONDITIONAL + FINITE-REPLAY + EXTERNAL.** The mathematical implication is conditional on the abstract packet property and imported zero-density estimates. The finite rational certificate is a separate finite check; it does not prove the analytic input. The cited 23/33 manuscript is unrefereed and explicitly says its analytic interface needs independent review. |
| 0020 | Position-preserving zero-packet model and the 183/263 route. | **CONDITIONAL + INFORMAL-UNCHECKED.** The conclusion is conditional on the abstract packet hypothesis and imported Zhao estimates. It is not a proof of that hypothesis or of Goldbach. |
| 0021 | Interval-safe common-measure relaxation. | **INFORMAL-UNCHECKED + OPEN.** The abstract majorization calculation is explicit, but the resulting cap-plus-budget bound is greater than 1 (the note computes about 1.8041 for its T-only relaxation), so this relaxation does not close the required packet energy. |
| 0022 | Zhao positional $`R/T`$ cap inputs. | **CONDITIONAL + FINITE-REPLAY.** It translates imported Zhao fixed-class and unrestricted inequalities into rational cap tables. The analytic validity and uniformity of those source inequalities remain external; the rational arithmetic is not their proof. |
| 0023 | Countable aligned cap-mass lemma. | **INFORMAL-UNCHECKED.** This is an abstract weak-submajorization/greedy-fill argument with a monotone-convergence step. It has not been formalized in Lean. |
| 0024 | Zhao zero-location case tree. | **EXTERNAL + INFORMAL-UNCHECKED.** The zero-location cutoffs are expressly imported from Zhao's Lemma 2.4. The note derives a case tree and four-class prefix, but does not establish the imported estimates or the later packet energy. |
| 0025 | Shifted high-suffix T budget. | **CONDITIONAL + FINITE-REPLAY.** Under the imported fifth-class first-zero cutoff and Zhao weighted-density lemma, a T-only square contribution below 0.620 is computed. This is not the full $`R+T`$ energy inequality. |
| 0026 | High-suffix pair energy. | **CONDITIONAL + FINITE-REPLAY.** The note claims a high-class suffix $`R+T`$ energy bound below 0.881664 using Zhao inputs and exact rational replay. The first four classes and other first-zero branches remain open; no Goldbach conclusion. |
| 0027 | Rankwise zero-count and cap alignment. | **INFORMAL-UNCHECKED.** This is a logical correction/reduction note: interval-specific bounds cannot be treated as successive rank caps. It explicitly withdraws an earlier 0.852848 normalization claim. The replacement rankwise interface and compatible low-zero allocations remain to be established. |
| 0028 | Middle-case prefix caps. | **CONDITIONAL + FINITE-REPLAY + OPEN.** It treats two low-zero allocations and computes $`R/T`$ caps, but the independent-cap energy remains above 1; position-preserving subfamily coupling is still missing. |
| 0029 | Pointwise minor-arc target and active rankwise frontier. | **FINITE-REPLAY + OPEN.** The active allocation/box bookkeeping is checked by rational scripts, but 20 allocation/box rows are reported open and the pointwise Fourier coefficient estimate is still the decisive open problem. |
| 0030 | Joint packet-energy closure in the active first-zero branch. | **CONDITIONAL + FINITE-REPLAY + OPEN.** The note claims closure of all feasible allocations in the [0.40, 0.60] branch, conditional on Zhao's zero-location, detector, and weighted-density lemmas. The pointwise minor-arc estimate and other branches remain open. |
| 0031 | Pointwise Goldbach target and spectral-operator alternative. | **CONDITIONAL + OPEN.** The note separates the pointwise minor-arc route from Li–Liu's additional spectral hypotheses. Neither spectral hypothesis is proved here. |
| 0032 | Norm formulation of Li–Liu spectral hypothesis S. | **EXTERNAL + INFORMAL-UNCHECKED + OPEN.** The norm/zero-free reformulation uses Li–Liu's operator theorem. The actual uniform norm decay required by S remains open and is not proved by the equivalence. |
| 0033 | Basis-invariant directional spectral bound. | **CONDITIONAL + INFORMAL-UNCHECKED.** The one-vector Cauchy–Schwarz criterion is a sufficient reduction. Its required directional non-concentration estimate is not established. |
| 0034 | Fejér time-correlation criterion. | **CONDITIONAL + INFORMAL-UNCHECKED + OPEN.** The finite spectral Fejér inequality is stated as a proved reduction, but its uniform long-window correlation hypothesis is open. |
| 0035 | Fejér energy and effective spectral dimension. | **CONDITIONAL + INFORMAL-UNCHECKED + OPEN.** A finite-window inequality is used to reduce the directional estimate to a uniform squared time-correlation integral. That integral estimate is explicitly unproved. |
| 0036 | Type-II intermediate window and cumulative kernel. | **EXTERNAL + OPEN.** The main operator reduction is imported from Wentao Meng's unrefereed, self-described primarily AI-generated manuscript. This repository does not independently rebuild its Lean archive or audit all analytic steps. The signed intermediate-window cancellation remains open. |
| 0037 | Weighted Sobolev form of Type-II discrepancy. | **INFORMAL-UNCHECKED + OPEN.** The changes of variables and Fubini identities are presented on a compactly supported form core. Extension and the uniform signed quadratic-form estimate depend on unproved bounds/imported operator control. |
| 0038 | Integer-knot compression of the discrepancy operator. | **FINITE-REPLAY + INFORMAL-UNCHECKED + OPEN.** A Python verifier checks finite rational toy identities. The infinite-dimensional cell estimates and the remaining discrete arithmetic matrix norm are not Lean-proved. |
| 0039 | Discrete tail-Sobolev form of the Goldbach matrix. | **FINITE-REPLAY + INFORMAL-UNCHECKED + OPEN.** The verifier uses rational toy coefficients and a model matrix. The uniform discrete tail-Sobolev bilinear estimate remains open. |
| 0040 | Resonant-band support of the local defect. | **INFORMAL-UNCHECKED + EXTERNAL + OPEN.** The distributional support calculation is an exact stated reduction, but the signed bilinear estimate is open and the link to the Li–Liu operator is conditional on Meng's unrefereed reduction. |
| 0041 | Three-point stencil of the local Goldbach model. | **FINITE-REPLAY + INFORMAL-UNCHECKED + OPEN.** The unit-tent correlations are replayed as exact rational integrals. The uniform asymptotic cell-profile and prime-pair bilinear estimates remain open. |
| 0042 | Full spectral norm versus Goldbach-directional target. | **INFORMAL-UNCHECKED + EXTERNAL.** This is a logical comparison of two sufficient routes; the moving-shift consequence is imported from Meng's unrefereed manuscript. No new Goldbach error estimate is proved. |
| 0043 | Compact support of the Goldbach Riesz vector. | **INFORMAL-UNCHECKED + EXTERNAL + OPEN.** The support and sum-line reduction are explicit; the final weighted prime-pair scalar estimate remains open. Parts of the operator framework are imported from Li–Liu and Meng. |
| 0044 | Spectral dimension does not force directional spread. | **FINITE-REPLAY.** This is a finite-dimensional countermodel, not a result about the actual Goldbach operator. Its verifier checks the model's integer inequalities; it proves no Goldbach estimate. |
| 0045 | Discharging the Dirichlet-GRH premise. | **EXTERNAL.** The cited Lean community development states and kernel-checks RH and the relevant Dirichlet L-function zero theorem. The present repository does not import it, pin its compatible dependency, or reproduce its proof in `./lean/`. The implication to Li–Liu's GRH(N) is a source-level transfer, not an in-repo Lean theorem. |
| 0046 | Four-prime consequence of verified RH. | **EXTERNAL + FINITE-REPLAY.** The finite binary verification to $`10^{14}`$ is from Deshouillers–te Riele–Saouter (CWI, 1998); Kaniecki's published RH criterion supplies the at-most-four-primes consequence. This is not an in-repo Lean proof and does not prove binary Goldbach. |
| 0047 | External Maier-matrix claim against the stronger spectral hypothesis R. | **EXTERNAL-UNVERIFIED + CONDITIONAL.** It reports Yilin Liu's [21 November 2026 preprint](https://hexagonmath.org/2611.00788v1), hosted as primarily AI-generated, claiming failure of R under GRH. The repository itself says it has not independently verified the claim. It does not establish failure of the weaker S hypothesis. |
| 0048 | Dyadic logarithmic-derivative moment forced by S. | **CONDITIONAL + EXTERNAL + FINITE-REPLAY.** The exact character-conductor decomposition is finite algebra; the required moment asymptotic is imported from Meng's Proposition 1.3 / a ratios prediction. The finite character-weight script does not prove the true $`\frac{L'}{L}`$ moment or S. |
| 0049 | Independent expansion of dyadic diagonal counterterms. | **INFORMAL-UNCHECKED.** The note derives the L-squared and L coefficients by Euler products, zeta Laurent expansions, and gamma-factor terms, independent of the ratios recipe. It has no Lean proof and needs a full analytic remainder audit. |
| 0050 | Low-conductor tail in the dyadic moment. | **CONDITIONAL + EXTERNAL + INFORMAL-UNCHECKED.** The recurrence and finite conductor weights are exact algebra; the uniform logarithmic-derivative majorant uses Dirichlet GRH and external zero-counting estimates. The full analytic uniformity is not Lean-checked. |
| 0051 | Exact dyadic primitive-conductor ratios average. | **FINITE-REPLAY + CONDITIONAL.** The finite geometric averaging and rational tail identities are replayed by a script for bounded ranges. The conclusion about the true character moment is explicitly conditional on the ratios prediction; the script does not validate that prediction. |
| 0052 | Primitive dyadic orthogonality and short-polynomial diagonalization. | **FINITE-REPLAY + INFORMAL-UNCHECKED.** The exact residue-class kernel is checked by enumeration for moduli 8 through 1024. The general theorem and the implication for the analytic $`\frac{L'}{L}`$ moment are not Lean-proved. |
| 0053 | Dyadic Goldbach line is $`O(1)`$. | **INFORMAL-UNCHECKED + EXTERNAL.** The note claims an unconditional short-interval Selberg-sieve upper bound. The sieve input is cited from the literature, but the complete argument is not formalized here or independently rederived in Lean. |
| 0054 | Unitary saturation tail for the dyadic moment. | **EXTERNAL + FINITE-REPLAY.** The Haar-unitary trace covariance is a theorem from random-matrix literature; the finite rational damped-sum identity is replayed. This is explicitly a model analogy, not a Dirichlet-character or Goldbach theorem. |
| 0055 | Square-root exceptional-set exponent and required moment threshold. | **INFORMAL-UNCHECKED + CONDITIONAL + EXTERNAL.** The Parseval transfer is a deterministic reduction using Li–Liu's conditional fourth-moment bound. The note correctly observes that a bound at $`o(X^2)`$ would be required to force an empty exceptional set by that same route. |
| 0056 | Li–Liu square-root exceptional-set bound after Dirichlet GRH. | **EXTERNAL + CONDITIONAL.** It combines Li–Liu's $`Q_\Theta`$ theorem with the externally verified Dirichlet-GRH statement at Theta = 1/2. It proves an exceptional-set bound, not that every sufficiently large even integer is Goldbach. |
| 0057 | Structural audit of the local additive-energy proposition. | **INFORMAL-UNCHECKED + EXTERNAL.** The note itself identifies a printed divisor-tail error: a factor m is missing and must be restored. It also replaces an overly optimistic prime-model error with a larger triangle-inequality error that still suffices for the sign step. The cited GRH progression estimate, Goldston–Yıldırım/Prachar mean-square input, BSG, Ruzsa modelling, Konyagin–Sanders, and Chang results are not independently proved here. |
| 0058 | Singleton obstruction for additive-energy bounds. | **INFORMAL-UNCHECKED.** The elementary energy count shows a singleton is compatible with the local inequality; a divergent exceptional-set bound cannot force zero exceptions. The complete proof is in TeX only. |
| 0059 | Digit-set obstruction for progression energy. | **INFORMAL-UNCHECKED.** The explicit digit construction is a set-theoretic obstruction, not a set of actual Goldbach exceptions. The conclusion that the local inequality alone cannot force a stronger saving needs no claim about Goldbach, but the derivation is not Lean-checked. |
| 0060 | Primitive Dirichlet Ratios hypothesis as a pointwise Goldbach bridge. | **CONDITIONAL + EXTERNAL.** The pointwise Goldbach asymptotic is imported from Gou–Wang–Xu under GRH and a separate primitive Dirichlet Ratios hypothesis. GRH is externally verified; the Ratios hypothesis is not proved. |
| 0061 | Aggregate parity-ratios error for the Goldbach Riesz vector. | **CONDITIONAL + OPEN.** Under the stated aggregate hypothesis the desired weighted estimate follows; the aggregate hypothesis itself is a target and is not proved. |
| 0062 | GRH baseline for the aggregate ratios error. | **EXTERNAL + OPEN.** Individual GRH estimates yield a superlinear baseline of order N^(1+2 eta+$`o(1)`$); the required signed $`o(N)`$ cancellation is explicitly missing. |
| 0063 | Exact sum-detector aggregate Goldbach. | **CONDITIONAL + OPEN.** The sum detector and Mellin reductions are exact as stated; the sum-detector aggregate error hypothesis is unproved. |
| 0064 | Finite character projection and the long tail. | **INFORMAL-UNCHECKED + OPEN.** The finite character orthogonality identity is exact; the truncation analysis shows a short Dirichlet polynomial cannot see the Goldbach line. The long-tail estimate needed for $`o(N)`$ is still missing. |
| 0065 | One-sided aggregate bound sufficient for Goldbach. | **CONDITIONAL + OPEN.** The one-sided inequality is a sufficient criterion; no estimate establishing it is provided. It is not a Goldbach proof. |
| 0066 | Type-II reciprocal projection and remaining fixed-target discrepancy. | **INFORMAL-UNCHECKED + EXTERNAL + OPEN.** The short-cofactor modular-inverse identities are elementary and reproduced in TeX. The $`O(n^{125/128})`$ fixed-target reduction is imported from another GitHub Lean project and explicitly not independently rebuilt/audited here. The signed discrepancy $`V_n-W_n=o(n)`$ remains open. |
| 0067 | Reciprocal Fourier diagonal/off-diagonal decomposition. | **INFORMAL-UNCHECKED + OPEN.** The finite Fourier inversion and reciprocity identities are written explicitly; the cross-prime dispersion estimate and diagonal/major-arc matching remain open. |
| 0068 | Low induced-modulus resonances in the Type-II square. | **CONDITIONAL + INFORMAL-UNCHECKED + OPEN.** The claimed low-induced-modulus $`o(n)`$ estimate uses the externally verified Dirichlet-GRH input and a prime-number theorem in progressions; the complementary high-induced-modulus bilinear estimate is open. No Lean proof here. |
| 0069 | Reciprocity transfer and prime-modulus dispersion. | **INFORMAL-UNCHECKED + OPEN.** Reciprocity and Fourier error transforms are exact algebraic identities; the averaged residue-class variance saving needed after all variables are summed is not proved. |
| 0070 | Prime-residue variance from exact collision counting. | **INFORMAL-UNCHECKED + OPEN.** The collision/Parseval identities and class-average estimates are stated; the centered variance remainder is only $`O_\varepsilon(n^{11/6+2\varepsilon}(\log n)^{O(1)})`$, which is not $`o(n)`$. The main cancellation is still open. |
| 0071 | Kloosterman-fraction structure in the reciprocal Type-II sum. | **EXTERNAL + OPEN.** Pascadi's [25 November 2026 preprint](https://arxiv.org/abs/2611.34917) gives bilinear/trilinear Kloosterman-fraction estimates, but the actual Type-II amplitude and the two coupled reciprocal phases do not directly meet the quoted fixed-numerator setup. The required dyadic Type-II estimate remains open. |
| 0072 | Low-prime-pair reciprocal Type-II off-diagonal bound. | **INFORMAL-UNCHECKED + PARTIAL-LEAN.** The TeX argument has a plausible chain: support forces $`F_{p,q}=0`$; the exact pair identity gives $`O_{p,q}=-D_{p,q}`$; a geometric-progression bound in two $`q`$-ranges plus Chebyshev prime sums gives the claimed sublinear low-pair contribution. Only the elementary bounded-cofactor contradiction has been added to Lean. The modular-residue converse, Fourier identity, geometric magnitude estimates, divisor sum, prime-pair summation and final $`o(n)`$ limit are not yet formalized or independently completely checked. |
| 0073 | RH cofactor-moment extension. | **CONDITIONAL + INFORMAL-UNCHECKED + OPEN.** The partial-sum bound uses the RH consequence for the Möbius function; it extends the low range only to a relative threshold. The next interval, representation-bearing band, and full off-diagonal remain open. |
| 0074 | Full diagonal-only range to reciprocal threshold. | **CONDITIONAL + INFORMAL-UNCHECKED + OPEN.** It uses the RH cofactor moments from Note 0073 and a pair-dependent denominator to extend the diagonal-only range to $`\frac{n}{2B_2}`$. The upper tail and representation-bearing interval remain open. |
| 0075 | Upper-tail resolvent: RH bound and remaining twist. | **CONDITIONAL + CORRECTION-REQUIRED + OPEN.** The untwisted one-variable resolvent bound uses RH. The pole sign is inconsistent with Note 0073's exact geometric-kernel expansion (see below); the additive twist/prime-pair saving remains open. |
| 0076 | Small-divisor reduction of the upper-tail pole. | **CONDITIONAL + CORRECTION-REQUIRED + OPEN.** The complementary-divisor identity and residue average are exact in the stated setup, and the zero-frequency component is bounded under RH. The inherited pole numerator sign must be reversed; the weighted prime-pair estimate remains open. |
| 0077 | Laplace–Dirichlet factorization of the upper-tail pole. | **CONDITIONAL + CORRECTION-REQUIRED + OPEN.** The Laplace identity is exact for positive denominators; the displayed inherited pole sign is reversed relative to Note 0073. The oscillatory absolute bound is still superlinear for the full contribution, and the zero-frequency aggregate remains uncontrolled. |
| 0078 | Second-moment dispersion and rigid diagonal. | **CONDITIONAL + INFORMAL-UNCHECKED + OPEN.** The Laplace second-moment expansion and diagonal identification are algebraic; RH bounds are used for prime sampling. The pointwise RH remainder accumulates to $`O_\varepsilon(n^{7/2+\varepsilon})`$); the needed averaged off-diagonal is open. |
| 0079 | Reciprocal-prime kernel after continuous averaging. | **CONDITIONAL + CORRECTION-REQUIRED + OPEN.** The continuous prime main term is reported as $`O_\varepsilon(n^{61/48+\varepsilon})`$, not $`o(n)`$; prime-sampling errors remain. Its pole numerator has the same sign reversal from Note 0073. |
| 0080 | Real projection of the upper-tail pole. | **CONDITIONAL + CORRECTION-REQUIRED + OPEN.** The real-part identity for (e(x)-1)/(2 pi i) is algebraically correct, but the note applies it to the wrong signed pole. The sine projection must acquire a minus sign. Its oscillatory aggregate and prime-sampling errors remain open. |
| 0081 | Integer-shift cancellation in the first continuous region. | **CONDITIONAL + INFORMAL-UNCHECKED + OPEN.** The note claims an RH/Abel $`o(n)`$ estimate for the first continuous region only. The other two regions and the discrete prime-sampling error remain open; the signed pole convention must be corrected consistently. |
| 0082 | Full continuous real pole by two-variable dispersion. | **CONDITIONAL + INFORMAL-UNCHECKED + OPEN.** The note claims an RH-based $`o(n)`$ bound for the full continuous main term. It explicitly leaves discrete prime-sampling errors unproved, so it does not close the original discrete upper-tail contribution or Goldbach. The global sign of the real-pole term must be corrected, though a global sign flip alone does not affect an absolute-value estimate. |

## Specific mathematical defect found

Notes 0073–0080 contain a signed pole inconsistency.

Note 0073 defines
$`L_{a,b}=n-aq-bp=A_b-aq`$, where $`A_b=n-bp`$, and gives the exact finite kernel numerator
`1 - e(L_{a,b}/q) = 1 - e(A_b/q)`.
Its pole term is displayed as
`(e(A_b/q)-1)/(2 pi i L_{a,b})`.
In the upper-tail range, $`L_{a,b}=-(aq-n+bp)`$. Rewriting with the positive denominator therefore gives
$`\frac{1-e((n-bp)/q)}{2\pi i(aq-n+bp)}`$.

But Notes 0075, 0076 and 0077 use
$`\frac{e((n-bp)/q)-1}{2\pi i(aq-n+bp)}`$,
and Notes 0079–0080 carry the same sign into the continuous kernel and sine projection. The numerator must be reversed. Consequently the real sine expression in Note 0080 has the opposite sign.

This is a global sign change of the pole expression: absolute-value bounds that use only its modulus are unaffected, but signed equalities, real projections and downstream formulas must be corrected and regenerated. This finding is based on comparing the displayed exact identities in the cited TeX sources; the correction should itself be formalized in Lean before the affected chain is treated as verified.

## Unnumbered README claims and external results

### Claims with external evidence

- **Dirichlet GRH / RH:** the Lean community's 20 November 2026 joint statement certifies the RH proof and states that the Dirichlet L-function zero theorems are in the external Lean project. The external repository lists five theorem statements, including `LFunction_eq_zero_re` and its primitive-character specialization. This is an **EXTERNAL** formal result, not imported into this repo's Lean project. The external readable development is based on `lsernau/grh-lean` commit `72fead102f663d5c7a407964a13dc0cf9d977207`; its Lean/Mathlib configuration must be pinned and compatibility resolved before any local theorem may rely on it.
- **Finite binary Goldbach verification through $`10^{14}`$:** Deshouillers, te Riele and Saouter's 1998 CWI report states that the finite verification was extended to $`10^{14}`$. Their paper also gives the RH consequence that every even positive integer is a sum of at most four primes. Both are **EXTERNAL** inputs; the finite computation is not part of this repository's Lean build.
- **Li–Liu conditional Goldbach theorem:** the official Shandong University page states that their result requires Dirichlet GRH together with either spectral hypothesis S or the stronger R. It is **CONDITIONAL**, not an unconditional proof. Our notes correctly identify $`S\text{ and }R`$ as additional assumptions, but do not prove S.
- **Zhao exceptional-set bound:** Zhao's [arXiv paper](https://arxiv.org/abs/2511.05631) states an exceptional-set exponent 0.709 (commonly recorded as 7/10). This is an **EXTERNAL** exceptional-set theorem, not a pointwise Goldbach proof.
- **Schiavone 23/33 paper:** [Its own page](https://lorenzoschiavone.com/writing/goldbach-exceptional-set-bound/) says it is unrefereed and that the analytic interface between Zhao's inequalities and the finite certificate needs independent review. The certificate is finite exact arithmetic; the theorem remains an **EXTERNAL** claim whose analytic proof requires audit.
- **Zhou 183/263 preprint:** the README cites an unrefereed version and a rational replay archive. The paper's mathematical interface and its certificate must be audited separately; no in-repository Lean proof is supplied.
- **Meng Li–Liu spectral preprint:** [The host record](https://hexagonmath.org/2611.00966v1) labels it “primarily AI-generated”, and its provenance statement says the human contributor understood some, but not all, of the arguments. The repository uses parts of its reduction, but has not independently rebuilt its Lean archive or verified every analytic step. Treat it as **EXTERNAL-UNVERIFIED**, not an established theorem in this repo.
- **Aquila additive-energy preprint:** [The host record](https://hexagonmath.org/2611.01316v1) also labels it primarily AI-generated. Note 0057 identifies a concrete missing factor in one displayed divisor-tail estimate and corrects it, while retaining unverified external GRH progression and mean-square inputs. Treat the global result as **EXTERNAL-UNVERIFIED / CONDITIONAL**, not as established by this repo.
- **Gou–Wang–Xu Ratios route:** the cited pointwise Goldbach theorem is conditional on a primitive Dirichlet Ratios hypothesis in addition to GRH. The Ratios hypothesis remains open; this repository proves neither it nor the theorem's analytic inputs.
- **Pascadi Kloosterman-fraction estimates:** the cited preprint supplies external bilinear/trilinear estimates. Note 0071 itself explains why its coupled Type-II sum does not immediately fit those hypotheses; no Goldbach saving follows from merely citing that result.

### Other bibliography entries

Bhowmik–Grimmelt, Pintz, Pintz–Althöfer, Greaves, Iwaniec–Kowalski, Diaconis–Evans, Kaniecki, Goldston–Yıldırım/Prachar, Ruzsa, Konyagin–Sanders, Chang, and the cited zero-density sources should each be mapped to the exact theorem, version, assumptions, and use in the note that invokes them. Inclusion in a bibliography is not proof that the invoked theorem has the stated uniformity or applies in the note's range. The full dependency-by-dependency external-source audit remains outstanding.

## Unnumbered scripts and certificates

The repository contains 22 mathematical `verify_*.py` scripts, plus the Markdown syntax checker. The following descriptions state their finite scope; none proves a general asymptotic theorem.

| Script | What its code is intended to replay | Boundary / what it does not prove |
|---|---|---|
| `verify_count_envelope_abel.py` | Exact-rational finite cumulative-count Abel envelope identity and a counterexample to an invalid intervalwise shortcut. | Finite combinatorial identity only; not the analytic zero-count estimates that motivate the caps. |
| `verify_goldbach_discrete_tail_bilinear.py` | Finite local-defect telescoping, tail-transform quadratic-form identity, and discrete energy identity with rational toy coefficients/model matrix. | Toy matrix, not the actual infinite arithmetic operator. |
| `verify_goldbach_dyadic_character_weights.py` | Exact primitive odd-character counts and rational conductor weights for bounded dyadic moduli. | Does not establish any analytic $`\frac{L'}{L}`$ moment. |
| `verify_goldbach_dyadic_ratios_average.py` | Finite geometric identity, normalized weights, weighted drop, and endpoint tail for bounded m. | Does not verify the Ratios Conjecture or true character-moment asymptotics. |
| `verify_goldbach_dyadic_recurrence.py` | Primitive/inherited odd-character counts and exact finite conductor recurrence. | Does not prove the uniform analytic tail estimate. |
| `verify_goldbach_integer_knot_compression.py` | Finite rational truncations of cumulative matrix and unit-cell spline identities. | Rational test weights; does not prove the infinite-dimensional operator estimate. |
| `verify_goldbach_primitive_dyadic_orthogonality.py` | Exact four-residue kernel and short-support diagonalization for moduli 8 through 1024. | Finite moduli only; no uniform theorem for all dyadic moduli or $`\frac{L'}{L}`$ moments. |
| `verify_goldbach_riesz_support.py` | Exact tail-transform identity for a rational toy polynomial and finite congruence eliminations. | Toy function and finite sample; not the actual uniform prime-pair estimate. |
| `verify_goldbach_spectral_nonconcentration_obstruction.py` | Integer-arithmetic finite-dimensional countermodel with simple spectrum and a concentrated vector. | Refutes a generic operator shortcut only; says nothing about the actual Goldbach operator. |
| `verify_goldbach_tent_stencil.py` | Exact rational tent correlations for the three-point stencil. | Does not verify the asymptotic cell-profile error or arithmetic correlation. |
| `verify_goldbach_unitary_saturation.py` | Finite damped Haar-unitary trace identities with rational arithmetic. | Random-matrix model only; not a theorem about Dirichlet L-functions. |
| `verify_zhao_active_count_mesh.py` | Finite rational enclosure mesh for 21 active first-zero boxes and selected detector scales. | Floating point selects candidate scales; rational replay checks those candidates. It does not prove Zhao's analytic input bounds. |
| `verify_zhao_active_joint_packet.py` | Rationalized dual witnesses for finite joint-packet LP constraints; exact dual feasibility/objective checks. | SciPy helps discover candidate multipliers; exact replay checks the finite witness, not the underlying zero-density inequalities. |
| `verify_zhao_active_rank_caps.py` | Finite $`R/T`$ cap arrays, allocations and aligned energy calculation. | Depends on imported Zhao estimates and other finite caps. |
| `verify_zhao_global_T_budget.py` | Rational upper bound for the unrestricted aggregate T budget. | Replays the numerical inequality conditional on the analytic formula supplied to it. |
| `verify_zhao_high_class_caps.py` | High-class suffix interval caps and rational $`R/T`$ bounds. | Its JSON states that the first-four prefix classes and final packet-energy inequality are excluded. |
| `verify_zhao_high_suffix_T_budget.py` | Rational shifted high-suffix T budget and greedy fill. | T-only contribution; not the complete $`R+T`$ energy. |
| `verify_zhao_high_suffix_pair_energy.py` | Rational high-suffix $`R+T`$ energy and uniform cap calculation. | Depends on imported zero-location/detector statements; first four classes and other branches remain. |
| `verify_zhao_middle_case_lambda_1466_exploratory.py` | Exploratory rational cap calculation for the active middle branch. | Does not on its own establish all allocations or the final global packet estimate. |
| `verify_zhao_middle_case_prefix_caps.py` | Rational low/medium prefix class caps for selected first-zero allocations. | Does not independently prove source inequalities or close all branches. |
| `verify_zhao_prefix_class_caps.py` | Rational low/medium first-zero class-cap rows. | The JSON says first-four R bounds still use the unrestricted aggregate budget; not a full packet closure. |
| `verify_zhao_weighted_cap.py` | Exact-rational fixed-class weighted tail cap. | Verifies the finite numerical enclosure, not the source analytic weighted-density lemma. |

The two JSON files are **published certificate/metadata artifacts**, not proofs by themselves. In the verifier sources inspected for this audit, the corresponding expected rows and caps are embedded as Python constants; the scripts do not load these JSON files. Therefore the replay workflow does not automatically prove that the JSON bytes exactly match the recomputed output. Add a machine comparison or generate the JSON from the verifier before claiming the JSON files themselves were replayed.

- `zhao_high_class_caps.json`: its declared scope is classes with first-zero defect at least 0.857; it excludes the first four prefix classes and the final packet-energy inequality.
- `zhao_prefix_class_caps.json`: its declared scope is low/medium T caps; the first-four R bound is supplied by the unrestricted R budget.

The repository's rational replay workflow was updated so changes to `certificates/**` also trigger it. The first full run is pending at the time of this audit: [run 46563837126](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/actions/runs/46563837126). Until its complete job log reports success, do not label all 22 scripts as CI-replayed. Even a successful run will certify finite scripts only.

## Workflow evidence boundaries

| Workflow | What success proves | What success does not prove |
|---|---|---|
| `lean-ci.yml` | The Lean modules imported by `Goldbach.lean` compile under the pinned toolchain; the explicit scan rejects `sorry`, `admit`, and user axioms in project sources. | It does not inspect or prove TeX notes that are not translated into Lean declarations. |
| `build-mathematical-notes.yml` | Every `docs/*.tex` source compiles to a PDF. | Typesetting only; no mathematical validity check. |
| `check-markdown-math.yml` | Markdown math syntax follows the repository's protected notation rule. | No mathematical reasoning or theorem verification. |
| `verify-rational-certificates.yml` | When its replay run succeeds, each included Python verifier finishes successfully in that exact commit/environment. | Does not validate the analytic inputs, turn finite checks into asymptotic results, or prove Goldbach. |

## Required audit work still outstanding

1. Re-derive every claimed estimate in each TeX note and check all quantifiers, endpoints, hypotheses, error terms, and transitions between equations.
2. Correct the signed upper-tail pole in Notes 0075–0080 and regenerate dependent PDFs only after the corrected TeX has been checked.
3. Audit each imported external theorem at the exact cited version and verify that the note's parameter ranges, uniformity and hypotheses match the source theorem.
4. Formalize each result classified as established in Lean, including all auxiliary estimates needed for that result. Keep unproved assumptions explicit in conditional theorems.
5. Formalize or explicitly retain as open the missing analytic estimates. Do not replace an open hypothesis with an axiom or a theorem-shaped assumption in the project library.
6. Keep the root README and this audit synchronized with actual CI evidence. A successful build changes a status only for declarations actually built.

**Bottom line:** the repository now contains one complete Lean-formalized research note (Note 0001), alongside useful mathematical structures, exact finite calculations, and several conditional reductions. It still does not contain a Lean-verified proof of the full Type-II discrepancy estimate, the full upper-tail estimate, or the strong Goldbach conjecture.
