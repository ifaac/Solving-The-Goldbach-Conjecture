# Solving the Goldbach Conjecture

A collaborative research notebook investigating the **strong (binary) Goldbach conjecture**:

> Every even integer greater than 2 is the sum of two primes.

This repository records definitions, source-based reading notes, derivations, computational experiments, and open proof obligations. It is a research workspace, **not a claim that the conjecture has been solved**.

## Research standards

Every substantial entry must distinguish among:

- **Established theorem:** a result proved in a cited mathematical source.
- **Verified derivation:** a calculation whose assumptions and steps are written out here.
- **Conjectural idea:** a proposed route that still needs proof.
- **Computational evidence:** finite calculations, never a substitute for a proof over all even integers.

A promising estimate is not promoted to a theorem until its hypotheses, uniformity, constants, and downstream uses have been checked.

## Current research thread

The first note studies a **signed smoothing kernel with a vanishing second moment**. It may sharpen the major-arc approximation in Section 7 of Bhowmik and Grimmelt (2026), replacing a quadratic Fourier error by a fourth-order one.

- [Research note 0001: Fourth-order moment cancellation](docs/0001-fourth-order-smoothing-kernel.md)

The note is deliberately limited in scope. Even if the smoothing refinement is valid, it does **not** prove Goldbach and does not by itself improve the known exceptional-set exponent.

## Primary references

1. G. Bhowmik and L. Grimmelt, [*The exceptional set of the Goldbach problem*](https://doi.org/10.1007/s10476-026-00191-z), *Analysis Mathematica* 52 (2026), 767–808. Open-access version: [Springer article](https://link.springer.com/article/10.1007/s10476-026-00191-z).
2. J. Pintz, [*A new explicit formula in the additive theory of primes with applications. II. The exceptional set in Goldbach's problem*](https://arxiv.org/abs/1804.09084) (2018).

## Project rule

We will be ambitious about the conjecture and conservative about claims. Failed approaches, corrections, and unresolved proof obligations belong in the repository too.
