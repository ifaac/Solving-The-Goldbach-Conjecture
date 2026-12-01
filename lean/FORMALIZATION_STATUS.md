# Research-note Lean formalization ledger

**Scope:** all 82 research notes currently published under `docs/` (PDF and matching TeX source).

The [repository-wide mathematical claim audit](../REPOSITORY_AUDIT.md) covers the numbered
notes, unnumbered README claims, external dependencies, scripts, certificates, and
workflows. This ledger tracks only complete-note Lean formalization status.

This ledger is deliberately stricter than a build-status badge. A successful `lake build`
certifies only Lean declarations actually compiled by that build. It does not certify a
PDF merely because some related algebraic lemmas exist in Lean.

## Acceptance standard

A note can be marked **FORMALIZED** only when:

1. every theorem, lemma, exact identity, inequality, asymptotic estimate, and finite
   certificate that the note presents as established has a corresponding Lean statement;
2. the complete derivation is checked by Lean, including all auxiliary estimates and
   limit/asymptotic steps needed for the stated conclusion;
3. all hypotheses (including RH, GRH, ratios, uniformity, support, and range restrictions)
   are explicit in the theorem statement or discharged by a compatible, pinned,
   formally verified dependency;
4. the module contains no `sorry`, `admit`, or user-defined axioms; and
5. the full project build succeeds with `lake build` run from `./lean/`.

A result conditional on an open hypothesis may be marked **CONDITIONAL** only when the
whole implication is proved in Lean and the hypothesis is an explicit theorem argument.
That does not prove the hypothesis. An open conjecture or missing estimate must be
represented as an explicitly labelled target, not as a theorem. An imported external
result must identify its exact source, version/commit, compatibility, and trust boundary;
it is not to be described as independently proved in this repository.

## Status vocabulary

- **NOT FORMALIZED** — no complete Lean derivation of the note's claimed results.
- **PARTIAL** — some supporting declarations compile, but at least one claimed result or
  required dependency from the note remains outside Lean.
- **CONDITIONAL** — the full stated implication is Lean-checked under explicit assumptions.
- **OPEN** — the note records a target, obstruction, conjecture, or estimate not proved.
- **FORMALIZED** — every established result in the note meets the acceptance standard above.

A note may contain both proved identities and an open target. Its overall status must
remain **PARTIAL** or **OPEN** until every claim is accurately classified. A TeX/PDF
compilation, Python verifier, numerical experiment, or successful build of unrelated
Lean lemmas is not a substitute for a Lean proof.

## Current repository-wide status

- 82 PDF notes have matching TeX sources.
- The Lean project currently has nineteen note/support proof modules:
  `Goldbach/UpperTail/Arithmetic.lean`,
  `Goldbach/UpperTail/KernelAlgebra.lean`,
  and `Goldbach/Notes/Note0066.lean`, `Note0072.lean`, `Note0073.lean`,
  `Note0074.lean`, `Note0075.lean`,
  `Note0076.lean`, `Note0077.lean`, `Note0078.lean`, `Note0079.lean`,
  `Note0080.lean`, `Note0081.lean`, and `Note0082.lean`, imported by
  `Goldbach.lean`.
- The latest completed Lean CI record is
  [run 46564240194](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/actions/runs/46564240194),
  commit [`311ccfe`](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/commit/311ccfe1a8bd4a2d73669b5d78e529c8a2bc138f).
  Its forbidden-placeholder/user-axiom scan and **Build every formal proof** step succeeded;
  `lake build` completed all 18,258 Lake jobs.
- The latest completed Lean CI for the previous batch is
  [run 46569746444](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/actions/runs/46569746444),
  which passed the placeholder/axiom scan and `lake build` for the Note 0074/0082 batch.
  The current Note 0079/0080 batch is being checked separately. **No complete PDF note is
  currently certified as fully formalized.** The current modules verify selected arithmetic,
  exact substitutions and projections, a support cutoff, and a finite Abel identity; none
  establishes a complete research-note conclusion.

## Note-by-note inventory

The table records the current note-level status, not merely whether some related Lean code
exists. Notes marked **PARTIAL** have at least one directly relevant supporting declaration
in the current successful build, but their complete stated results are not formalized.
All other notes remain **NOT FORMALIZED** pending a claim-by-claim audit.

| Note | Research note | Overall Lean status |
|---:|---|---|
| 0001 | Fourth-order smoothing kernel | NOT FORMALIZED |
| 0002 | Higher-order moment-cancelling kernels | NOT FORMALIZED |
| 0003 | Higher-order archimedean moment expansion | NOT FORMALIZED |
| 0004 | Sign-split zero-pair decomposition | NOT FORMALIZED |
| 0005 | Signed-kernel major-arc lemma | NOT FORMALIZED |
| 0006 | Fixed-scale second-moment estimate | NOT FORMALIZED |
| 0007 | Singular-series truncation | NOT FORMALIZED |
| 0008 | Truncated singular series and exceptional pairs | NOT FORMALIZED |
| 0009 | Higher-order archimedean factor | NOT FORMALIZED |
| 0010 | Fourier-to-explicit-formula bridge | NOT FORMALIZED |
| 0011 | Minor-arc fourth-moment target | NOT FORMALIZED |
| 0012 | Conditional minor-arc benchmark | NOT FORMALIZED |
| 0013 | Minor-arc bottleneck lemma | NOT FORMALIZED |
| 0014 | Fourth-moment square-root transfer | NOT FORMALIZED |
| 0015 | Zhao–Li–Liu transfer obstruction | NOT FORMALIZED |
| 0016 | Zhao uniform-modulus aggregation | NOT FORMALIZED |
| 0017 | Zhao–Li–Liu zero-family mismatch | NOT FORMALIZED |
| 0018 | Zhao packet-to-density test | NOT FORMALIZED |
| 0019 | Zhao packet and aligned-majorization improvement | NOT FORMALIZED |
| 0020 | Position-preserving zero-measure packet model | NOT FORMALIZED |
| 0021 | Interval-safe common-measure relaxation | NOT FORMALIZED |
| 0022 | Zhao positional $`R/T`$ cap inputs | NOT FORMALIZED |
| 0023 | Countable aligned cap-mass lemma | NOT FORMALIZED |
| 0024 | Zhao zero-location case tree | NOT FORMALIZED |
| 0025 | Shifted high-suffix T budget | NOT FORMALIZED |
| 0026 | High-suffix pair energy | NOT FORMALIZED |
| 0027 | Rankwise zero-count and cap alignment | NOT FORMALIZED |
| 0028 | Middle-case prefix caps | NOT FORMALIZED |
| 0029 | Pointwise minor-arc and active rankwise frontier | NOT FORMALIZED |
| 0030 | Active-branch joint-packet closure | NOT FORMALIZED |
| 0031 | Pointwise target and spectral-operator route | NOT FORMALIZED |
| 0032 | Exact norm form of spectral hypothesis S | NOT FORMALIZED |
| 0033 | Basis-invariant directional spectral bound | NOT FORMALIZED |
| 0034 | Fejér time-correlation criterion | NOT FORMALIZED |
| 0035 | Fejér-squared correlation and effective dimension | NOT FORMALIZED |
| 0036 | Type-II intermediate window and cumulative kernel | NOT FORMALIZED |
| 0037 | Weighted Sobolev form of Type-II discrepancy | NOT FORMALIZED |
| 0038 | Integer-knot compression of Goldbach discrepancy | NOT FORMALIZED |
| 0039 | Discrete tail-Sobolev form of Goldbach matrix | NOT FORMALIZED |
| 0040 | Resonant-band support of local Goldbach defect | NOT FORMALIZED |
| 0041 | Three-point stencil of local Goldbach model | NOT FORMALIZED |
| 0042 | Full norm versus Goldbach-directional target | NOT FORMALIZED |
| 0043 | Compact support of Goldbach Riesz vector | NOT FORMALIZED |
| 0044 | Spectral dimension does not force directional spread | NOT FORMALIZED |
| 0045 | Discharging the Dirichlet-GRH premise | NOT FORMALIZED |
| 0046 | Four-prime consequence of verified RH | NOT FORMALIZED |
| 0047 | Maier-matrix claim against spectral R | NOT FORMALIZED |
| 0048 | Dyadic second moment for spectral S | NOT FORMALIZED |
| 0049 | Independent dyadic diagonal counterterms | NOT FORMALIZED |
| 0050 | Dyadic moment low-conductor tail | NOT FORMALIZED |
| 0051 | Exact dyadic conductor-ratios average | NOT FORMALIZED |
| 0052 | Primitive dyadic orthogonality | NOT FORMALIZED |
| 0053 | Dyadic Goldbach-line upper bound | NOT FORMALIZED |
| 0054 | Unitary saturation tail for dyadic moment | NOT FORMALIZED |
| 0055 | Square-root exceptional-set moment threshold | NOT FORMALIZED |
| 0056 | Li–Liu square-root bound from verified Dirichlet GRH | NOT FORMALIZED |
| 0057 | Audit of local additive-energy proposition | NOT FORMALIZED |
| 0058 | Singleton obstruction for additive-energy methods | NOT FORMALIZED |
| 0059 | Digit-set obstruction for progression energy | NOT FORMALIZED |
| 0060 | Primitive Dirichlet Ratios pointwise Goldbach bridge | NOT FORMALIZED |
| 0061 | Aggregate Goldbach ratios error | NOT FORMALIZED |
| 0062 | GRH baseline for aggregate ratios error | NOT FORMALIZED |
| 0063 | Exact sum-detector aggregate Goldbach | NOT FORMALIZED |
| 0064 | Finite character projection and the long tail | NOT FORMALIZED |
| 0065 | One-sided aggregate bound sufficient for Goldbach | NOT FORMALIZED |
| 0066 | Type-II reciprocal projection and remaining discrepancy | PARTIAL |
| 0067 | Reciprocal Fourier diagonal/off-diagonal decomposition | PARTIAL |
| 0068 | Low induced-modulus resonances in the Type-II square | PARTIAL |
| 0069 | Reciprocity transfer and prime-modulus dispersion | PARTIAL |
| 0070 | Prime-residue variance from exact collision counting | PARTIAL |
| 0071 | Kloosterman-fraction structure in reciprocal Type-II sum | PARTIAL |
| 0072 | Low-prime-pair bound for reciprocal Type-II off-diagonal | PARTIAL |
| 0073 | RH cofactor-moment extension | PARTIAL |
| 0074 | Full diagonal-only range to reciprocal threshold | PARTIAL |
| 0075 | Upper-tail resolvent: RH bound and remaining twist | PARTIAL |
| 0076 | Small-divisor reduction of upper-tail pole | PARTIAL |
| 0077 | Laplace–Dirichlet factorization of upper-tail pole | PARTIAL |
| 0078 | Second-moment dispersion and rigid diagonal | PARTIAL |
| 0079 | Reciprocal-prime kernel after continuous averaging | PARTIAL |
| 0080 | Real projection of the upper-tail pole | PARTIAL |
| 0081 | Integer-shift cancellation in first continuous region | PARTIAL |
| 0082 | Full continuous real pole by two-variable dispersion | PARTIAL |



## Additional exact Lean declarations

The following new modules provide supporting results only; their notes remain
**PARTIAL**, not **FORMALIZED**:


- `Goldbach/Notes/Note0066.lean`:
  `positive_multiple_below_twice` isolates the interval argument for a positive
  multiple below twice its modulus; `reciprocal_modulus_identity` proves the
  exact reciprocal-modulus sum identity from explicit least-positive inverse
  congruences; and `farey_neighbour_determinant` derives the determinant-one
  Farey relation.
  The existence and normalization of the inverse representatives, the Type-II
  Fourier-row integral, and the imported analytic reduction remain outside Lean.

- `Goldbach/Notes/Note0072.lean` now additionally proves
  `low_range_geometric_numerator_bounds`,
  `low_range_complementary_gap`, and `separated_product_gap`, alongside
  `exact_diagonal_geometric_kernel` and
  `off_diagonal_is_negative_diagonal`. These are exact support, finite-kernel,
  and decomposition identities. The geometric-progression magnitude estimate,
  divisor-sum estimate, Chebyshev prime sums, and final sublinear aggregation
  are not formalized.


- `Goldbach/Notes/Note0067.lean`:
  `reciprocal_phase_transfer` and `two_inverse_phase_transfer` formalize
  the exact movement of reciprocal phases under the determinant-one
  modular-inverse identity. They cover arbitrary signed frequency differences
  and remove the resulting integer-frequency factor using the additive
  character's integer periodicity. Finite Fourier inversion, Parseval, the
  full diagonal/off-diagonal decomposition, and the averaged cancellation
  estimate remain unformalized.


- `Goldbach/Notes/Note0070.lean`:
  `centered_real_variance_identity` proves the exact centered variance
  formula for real class sums; `prime_resonance_divisibility_split` gives
  the prime divisibility alternatives for a resonant product; 
  `no_nonzero_small_resonance` excludes nonzero frequency differences
  smaller than the prime modulus when the modulus does not divide n; and
  `congruent_below_modulus_unique` proves uniqueness of residue
  representatives in an interval shorter than the modulus. The full
  complex-weight collision identity, Fourier Parseval transfer, and
  the final prime-pair variance aggregation remain unformalized.


- `Goldbach/Notes/Note0068.lean`:
  `inducedModulus`, `gcd_product_divides_modulus`, and
  `induced_moduli_product_ge` formalize the arithmetic induced-modulus
  parametrization and the key product lower bound from Section 3. The
  classification of all rational centres, the uniform GRH additive-twist
  estimate, and the aggregate low-induced-modulus sublinear contribution
  remain unformalized.

- `Goldbach/Notes/Note0069.lean`:
  `inverse_phase_modulus_switch` reuses the exact phase transfer from
  Note 0067; `prime_resonance_divisibility_split` isolates the two prime
  divisibility cases; `resonant_additive_character_is_one` proves the
  resonant phase is exactly one; and `resonant_complete_residue_sum` proves
  the complete additive character sum in that resonant case. The nonresonant
  reduced-residue main-term cancellation and the averaged progression-error
  estimate remain unformalized.


- `Goldbach/Notes/Note0071.lean`:
  `farey_neighbour_determinant` derives the determinant-one relation for the
  two reduced inverse fractions; `farey_neighbour_fraction_gap` proves their
  exact reciprocal separation; and `farey_neighbour_phase_identity` proves
  the two-sided phase identity in Section 1.1 from the modular-inverse
  reciprocity theorem. Pascadi's bilinear/trilinear estimates are external
  inputs, not imported Lean theorems here. The frequency-coupled amplitude,
  its reciprocal phase, and the final dyadic aggregate estimate remain
  unformalized.

- `Goldbach/Notes/Note0074.lean`:
  `no_representation_below_reciprocal_threshold` proves that
  the cofactor equation has no solution below the reciprocal-support threshold
  when both cofactors are at most B and p is smaller than q.
  The RH moment estimate, pair-dependent pole bound, and weighted prime-pair
  summation in Note 0074 remain unformalized.

- `Goldbach/Notes/Note0081.lean`:
  `sine_integer_shift`, `first_region_denominator_shift`,
  `first_region_cofactor_shift`, `first_region_integrand_shift`, and
  `first_region_weighted_integrand_shift` formalize the exact integer-shift
  identities in the first-region change of variables. The RH cofactor partial
  sums, smooth-kernel derivative bounds, and two discrete summations by parts
  remain unformalized.

- `Goldbach/Notes/Note0082.lean`:
  `prefixSum` and `finite_abel_summation` formalize the exact one-dimensional
  finite Abel identity used in the two-variable argument. The RH partial-sum
  bound, the two-variable kernel application, all three region-specific
  derivative estimates, and the discrete prime-sampling errors remain
  unformalized.



- `Goldbach/Notes/Note0079.lean`:
  `denominator_substitution`, `jacobian_over_denominator`,
  `phase_after_substitution`, `phase_difference_at_resonance`, and
  `reciprocal_kernel_jacobian` formalize the pointwise algebra behind the
  substitution # Research-note Lean formalization ledger

**Scope:** all 82 research notes currently published under `docs/` (PDF and matching TeX source).

The [repository-wide mathematical claim audit](../REPOSITORY_AUDIT.md) covers the numbered
notes, unnumbered README claims, external dependencies, scripts, certificates, and
workflows. This ledger tracks only complete-note Lean formalization status.

This ledger is deliberately stricter than a build-status badge. A successful `lake build`
certifies only Lean declarations actually compiled by that build. It does not certify a
PDF merely because some related algebraic lemmas exist in Lean.

## Acceptance standard

A note can be marked **FORMALIZED** only when:

1. every theorem, lemma, exact identity, inequality, asymptotic estimate, and finite
   certificate that the note presents as established has a corresponding Lean statement;
2. the complete derivation is checked by Lean, including all auxiliary estimates and
   limit/asymptotic steps needed for the stated conclusion;
3. all hypotheses (including RH, GRH, ratios, uniformity, support, and range restrictions)
   are explicit in the theorem statement or discharged by a compatible, pinned,
   formally verified dependency;
4. the module contains no `sorry`, `admit`, or user-defined axioms; and
5. the full project build succeeds with `lake build` run from `./lean/`.

A result conditional on an open hypothesis may be marked **CONDITIONAL** only when the
whole implication is proved in Lean and the hypothesis is an explicit theorem argument.
That does not prove the hypothesis. An open conjecture or missing estimate must be
represented as an explicitly labelled target, not as a theorem. An imported external
result must identify its exact source, version/commit, compatibility, and trust boundary;
it is not to be described as independently proved in this repository.

## Status vocabulary

- **NOT FORMALIZED** — no complete Lean derivation of the note's claimed results.
- **PARTIAL** — some supporting declarations compile, but at least one claimed result or
  required dependency from the note remains outside Lean.
- **CONDITIONAL** — the full stated implication is Lean-checked under explicit assumptions.
- **OPEN** — the note records a target, obstruction, conjecture, or estimate not proved.
- **FORMALIZED** — every established result in the note meets the acceptance standard above.

A note may contain both proved identities and an open target. Its overall status must
remain **PARTIAL** or **OPEN** until every claim is accurately classified. A TeX/PDF
compilation, Python verifier, numerical experiment, or successful build of unrelated
Lean lemmas is not a substitute for a Lean proof.

## Current repository-wide status

- 82 PDF notes have matching TeX sources.
- The Lean project currently has eight note/support proof modules:
  `Goldbach/UpperTail/Arithmetic.lean`,
  `Goldbach/UpperTail/KernelAlgebra.lean`,
  and `Goldbach/Notes/Note0072.lean`, `Note0074.lean`, `Note0079.lean`,
  `Note0080.lean`, `Note0081.lean`, and `Note0082.lean`, imported by
  `Goldbach.lean`.
- The latest completed Lean CI record is
  [run 46564240194](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/actions/runs/46564240194),
  commit [`311ccfe`](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/commit/311ccfe1a8bd4a2d73669b5d78e529c8a2bc138f).
  Its forbidden-placeholder/user-axiom scan and **Build every formal proof** step succeeded;
  `lake build` completed all 18,258 Lake jobs.
- The latest completed Lean CI for the previous batch is
  [run 46569746444](https://github.com/ifaac/Solving-The-Goldbach-Conjecture/actions/runs/46569746444),
  which passed the placeholder/axiom scan and `lake build` for the Note 0074/0082 batch.
  The current Note 0079/0080 batch is being checked separately. **No complete PDF note is
  currently certified as fully formalized.** The current modules verify selected arithmetic,
  exact substitutions and projections, a support cutoff, and a finite Abel identity; none
  establishes a complete research-note conclusion.

## Note-by-note inventory

The table records the current note-level status, not merely whether some related Lean code
exists. Notes marked **PARTIAL** have at least one directly relevant supporting declaration
in the current successful build, but their complete stated results are not formalized.
All other notes remain **NOT FORMALIZED** pending a claim-by-claim audit.

| Note | Research note | Overall Lean status |
|---:|---|---|
| 0001 | Fourth-order smoothing kernel | NOT FORMALIZED |
| 0002 | Higher-order moment-cancelling kernels | NOT FORMALIZED |
| 0003 | Higher-order archimedean moment expansion | NOT FORMALIZED |
| 0004 | Sign-split zero-pair decomposition | NOT FORMALIZED |
| 0005 | Signed-kernel major-arc lemma | NOT FORMALIZED |
| 0006 | Fixed-scale second-moment estimate | NOT FORMALIZED |
| 0007 | Singular-series truncation | NOT FORMALIZED |
| 0008 | Truncated singular series and exceptional pairs | NOT FORMALIZED |
| 0009 | Higher-order archimedean factor | NOT FORMALIZED |
| 0010 | Fourier-to-explicit-formula bridge | NOT FORMALIZED |
| 0011 | Minor-arc fourth-moment target | NOT FORMALIZED |
| 0012 | Conditional minor-arc benchmark | NOT FORMALIZED |
| 0013 | Minor-arc bottleneck lemma | NOT FORMALIZED |
| 0014 | Fourth-moment square-root transfer | NOT FORMALIZED |
| 0015 | Zhao–Li–Liu transfer obstruction | NOT FORMALIZED |
| 0016 | Zhao uniform-modulus aggregation | NOT FORMALIZED |
| 0017 | Zhao–Li–Liu zero-family mismatch | NOT FORMALIZED |
| 0018 | Zhao packet-to-density test | NOT FORMALIZED |
| 0019 | Zhao packet and aligned-majorization improvement | NOT FORMALIZED |
| 0020 | Position-preserving zero-measure packet model | NOT FORMALIZED |
| 0021 | Interval-safe common-measure relaxation | NOT FORMALIZED |
| 0022 | Zhao positional $`R/T`$ cap inputs | NOT FORMALIZED |
| 0023 | Countable aligned cap-mass lemma | NOT FORMALIZED |
| 0024 | Zhao zero-location case tree | NOT FORMALIZED |
| 0025 | Shifted high-suffix T budget | NOT FORMALIZED |
| 0026 | High-suffix pair energy | NOT FORMALIZED |
| 0027 | Rankwise zero-count and cap alignment | NOT FORMALIZED |
| 0028 | Middle-case prefix caps | NOT FORMALIZED |
| 0029 | Pointwise minor-arc and active rankwise frontier | NOT FORMALIZED |
| 0030 | Active-branch joint-packet closure | NOT FORMALIZED |
| 0031 | Pointwise target and spectral-operator route | NOT FORMALIZED |
| 0032 | Exact norm form of spectral hypothesis S | NOT FORMALIZED |
| 0033 | Basis-invariant directional spectral bound | NOT FORMALIZED |
| 0034 | Fejér time-correlation criterion | NOT FORMALIZED |
| 0035 | Fejér-squared correlation and effective dimension | NOT FORMALIZED |
| 0036 | Type-II intermediate window and cumulative kernel | NOT FORMALIZED |
| 0037 | Weighted Sobolev form of Type-II discrepancy | NOT FORMALIZED |
| 0038 | Integer-knot compression of Goldbach discrepancy | NOT FORMALIZED |
| 0039 | Discrete tail-Sobolev form of Goldbach matrix | NOT FORMALIZED |
| 0040 | Resonant-band support of local Goldbach defect | NOT FORMALIZED |
| 0041 | Three-point stencil of local Goldbach model | NOT FORMALIZED |
| 0042 | Full norm versus Goldbach-directional target | NOT FORMALIZED |
| 0043 | Compact support of Goldbach Riesz vector | NOT FORMALIZED |
| 0044 | Spectral dimension does not force directional spread | NOT FORMALIZED |
| 0045 | Discharging the Dirichlet-GRH premise | NOT FORMALIZED |
| 0046 | Four-prime consequence of verified RH | NOT FORMALIZED |
| 0047 | Maier-matrix claim against spectral R | NOT FORMALIZED |
| 0048 | Dyadic second moment for spectral S | NOT FORMALIZED |
| 0049 | Independent dyadic diagonal counterterms | NOT FORMALIZED |
| 0050 | Dyadic moment low-conductor tail | NOT FORMALIZED |
| 0051 | Exact dyadic conductor-ratios average | NOT FORMALIZED |
| 0052 | Primitive dyadic orthogonality | NOT FORMALIZED |
| 0053 | Dyadic Goldbach-line upper bound | NOT FORMALIZED |
| 0054 | Unitary saturation tail for dyadic moment | NOT FORMALIZED |
| 0055 | Square-root exceptional-set moment threshold | NOT FORMALIZED |
| 0056 | Li–Liu square-root bound from verified Dirichlet GRH | NOT FORMALIZED |
| 0057 | Audit of local additive-energy proposition | NOT FORMALIZED |
| 0058 | Singleton obstruction for additive-energy methods | NOT FORMALIZED |
| 0059 | Digit-set obstruction for progression energy | NOT FORMALIZED |
| 0060 | Primitive Dirichlet Ratios pointwise Goldbach bridge | NOT FORMALIZED |
| 0061 | Aggregate Goldbach ratios error | NOT FORMALIZED |
| 0062 | GRH baseline for aggregate ratios error | NOT FORMALIZED |
| 0063 | Exact sum-detector aggregate Goldbach | NOT FORMALIZED |
| 0064 | Finite character projection and the long tail | NOT FORMALIZED |
| 0065 | One-sided aggregate bound sufficient for Goldbach | NOT FORMALIZED |
| 0066 | Type-II reciprocal projection and remaining discrepancy | NOT FORMALIZED |
| 0067 | Reciprocal Fourier diagonal/off-diagonal decomposition | NOT FORMALIZED |
| 0068 | Low induced-modulus resonances in the Type-II square | NOT FORMALIZED |
| 0069 | Reciprocity transfer and prime-modulus dispersion | NOT FORMALIZED |
| 0070 | Prime-residue variance from exact collision counting | NOT FORMALIZED |
| 0071 | Kloosterman-fraction structure in reciprocal Type-II sum | NOT FORMALIZED |
| 0072 | Low-prime-pair bound for reciprocal Type-II off-diagonal | PARTIAL |
| 0073 | RH cofactor-moment extension | NOT FORMALIZED |
| 0074 | Full diagonal-only range to reciprocal threshold | PARTIAL |
| 0075 | Upper-tail resolvent: RH bound and remaining twist | NOT FORMALIZED |
| 0076 | Small-divisor reduction of upper-tail pole | NOT FORMALIZED |
| 0077 | Laplace–Dirichlet factorization of upper-tail pole | PARTIAL |
| 0078 | Second-moment dispersion and rigid diagonal | PARTIAL |
| 0079 | Reciprocal-prime kernel after continuous averaging | PARTIAL |
| 0080 | Real projection of the upper-tail pole | PARTIAL |
| 0081 | Integer-shift cancellation in first continuous region | PARTIAL |
| 0082 | Full continuous real pole by two-variable dispersion | PARTIAL |



## Additional exact Lean declarations

The following new modules provide supporting results only; their notes remain
**PARTIAL**, not **FORMALIZED**:

- `Goldbach/Notes/Note0074.lean`:
  `no_representation_below_reciprocal_threshold` proves that
  (ap+bq\ne n) when (a,b\le B), (p<q), and (2Bq\le n).
  The RH moment estimate, pair-dependent pole bound, and weighted prime-pair
  summation in Note 0074 remain unformalized.

- `Goldbach/Notes/Note0081.lean`:
  `sine_integer_shift`, `first_region_denominator_shift`,
  `first_region_cofactor_shift`, `first_region_integrand_shift`, and
  `first_region_weighted_integrand_shift` formalize the exact integer-shift
  identities in the first-region change of variables. The RH cofactor partial
  sums, smooth-kernel derivative bounds, and two discrete summations by parts
  remain unformalized.

- `Goldbach/Notes/Note0082.lean`:
  `prefixSum` and `finite_abel_summation` formalize the exact one-dimensional
  finite Abel identity used in the two-variable argument. The RH partial-sum
  bound, the two-variable kernel application, all three region-specific
  derivative estimates, and the discrete prime-sampling errors remain
  unformalized.



- `Goldbach/Notes/Note0079.lean`:
  `denominator_substitution`, `jacobian_over_denominator`,
  `phase_after_substitution`, `phase_difference_at_resonance`, and
  `reciprocal_kernel_jacobian` formalize the pointwise algebra behind the
  reciprocal-kernel substitution. The definite-integral change of variables, the
  uniform continuous-kernel bound, and the RH prime-sum replacement estimate
  remain unformalized.

- `Goldbach/Notes/Note0080.lean`:
  `oscillatory_factor_real_part`,
  `scaled_oscillatory_factor_real_part`,
  `zero_frequency_term_real_part`, and
  `real_part_finset_sum` formalize the exact real projection and the
  disappearance of the purely imaginary zero-frequency term. The major-arc
  symmetry integral, oscillatory-kernel bound, and aggregate prime-sampling
  errors remain unformalized.



- `Goldbach/Notes/Note0077.lean`:
  `laplace_exponential_factorization`,
  `reciprocal_phase_factorization`, `pole_bracket_split`, and
  `finite_double_sum_factorization` formalize the exact exponent separation,
  phase combination, bracket identity, and finite cofactor-sum factorization
  in Notes 0077. The improper Laplace integral representation and the RH
  cofactor bounds remain unformalized.

- `Goldbach/Notes/Note0078.lean`:
  `rigid_product_diagonal` formalizes the uniqueness of the zero-frequency
  product collision when the cofactor variables are smaller than the prime
  variables. The second-moment kernel estimates, RH reciprocal-prime estimate,
  and averaged off-diagonal bound remain unformalized.



- `Goldbach/Notes/Note0075.lean`:
  `upper_tail_outer_denominator_nonnegative`,
  `supported_cofactor_distance`, and
  `upper_tail_full_denominator_positive` formalize the denominator geometry
  and nonresonance separation used in the upper tail. The RH Mertens input,
  the one-variable resolvent estimate, and the remaining additive-twist
  average are not formalized.

- `Goldbach/Notes/Note0076.lean`:
  `finite_complementary_divisor_split` and
  `complementary_mobius_divisor_split` formalize the finite partition
  underlying the complementary-divisor identity, with the full Möbius
  divisor-sum identity stated as an explicit premise. That Möbius input,
  the RH zero-frequency estimate, and the modular-resonance estimates
  remain unformalized.



- `Goldbach/Notes/Note0073.lean`:
  `e_one`, `e_nat`, `e_neg_nat`, and `e_sub_nat` formalize integer
  periodicity of the additive character; `low_range_geometric_numerator_positive`
  proves positivity of the finite geometric numerator below the support cutoff;
  `geometric_numerator_phase_independent_of_a` records the exact cofactor-independent
  phase; and `pole_denominator_is_negative_geometric_numerator` fixes the signed
  denominator conversion. The RH Mertens estimate, uniform signed moments, Taylor
  remainder bounds, and weighted prime-pair summation in Note 0073 remain
  unformalized.

These declarations are intended to be compiled with the whole project; they do
not replace the missing analytic estimates.

## Execution order

Formalization is dependency-driven, not merely a sequence of copying equations from PDFs.

1. **Audit the dependency spine for Notes 0066–0072.** Verify every imported definition,
   normalization, reciprocal-residue identity, Fourier convention, support implication,
   and asymptotic bound. Formalize the exact finite identities first, then the geometric
   kernel estimates, divisor-sum estimates, prime-pair summations, and finally the full
   Note 0072 ($`o(n)`$) statement.
2. **Formalize the upstream analytic foundations.** Build reusable modules for finite
   Fourier analysis, additive characters, divisor/Möbius sums, prime-counting upper bounds,
   weighted sums, and asymptotic notation. Reuse these only after their hypotheses and
   normalizations match each note.
3. **Formalize the spectral/exceptional-set chain (Notes 0001–0065).** Distinguish exact
   identities, finite rational certificates, imported literature theorems, conditional
   implications, obstructions, and open conjectures.
4. **Formalize the upper-tail chain (Notes 0073–0082).** Keep RH inputs explicit or import
   compatible verified theorems, prove all cofactor and finite-difference estimates, and
   keep discrete prime-sampling errors separate from continuous main terms.
5. For every note, record the exact Lean module and theorem names, assumptions, CI run,
   and any remaining open obligations. Update the PDF/README status only after verification.

## Build rule

All formal Lean sources and proofs belong under `./lean/`. Run every Lake command from
that directory, especially:

```sh
cd lean
lake update
lake exe cache get
lake build
```

Never say a note passes Lean unless the corresponding successful build includes its complete
proof modules. Do not equate PDF compilation with proof verification.
