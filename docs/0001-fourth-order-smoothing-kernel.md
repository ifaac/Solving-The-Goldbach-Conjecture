# Research note 0001 — A signed fourth-order smoothing kernel

**Date:** 2026-11-29  
**Status:** Exploratory derivation; not a new Goldbach theorem.  
**Scope:** The smoothing/second-moment argument in Section 7 of Bhowmik–Grimmelt (2026).

## 1. Why this is worth checking

Bhowmik and Grimmelt define a smooth major-arc kernel \(G\in C_c^\infty(\mathbb R)\) that is real, non-negative, supported in \([-2,2]\), constant and positive on \([-1,1]\), and normalized by
\[
\int_{\mathbb R}G(t)\,dt=1.
\]
They then use evenness and normalization to obtain, near the origin, a quadratic Fourier approximation
\[
\widehat G_T(\beta)=1+O((T\|\beta\|)^2)+O_A(T^{-A}).
\]
This produces an \(O(\eta^4)\) term in their second-moment approximation (Lemma 7.3), because the Fourier error is squared.

A signed kernel can have total mass \(1\) and vanishing second moment. If the rest of the argument only needs smoothness, support, evenness, and normalization, the quadratic Fourier error can be replaced by a fourth-order one. The point of this note is to make that substitution explicit and identify exactly what still needs auditing.

Primary source: G. Bhowmik and L. Grimmelt, [*The exceptional set of the Goldbach problem*](https://doi.org/10.1007/s10476-026-00191-z), *Analysis Mathematica* 52 (2026), 767–808. The relevant material is Section 7, especially Definition 7.1, Lemmas 7.2–7.4 and 7.6, and Proposition 7.5 (printed pp. 798–803).

## 2. A kernel that preserves the support and flat core

Choose an even, non-negative function
\[
\psi\in C_c^\infty((-1,1))
\]
such that
\[
\int_{\mathbb R}\psi(t)\,dt=1,
\qquad
\psi(t)=c>0\quad (|t|\leq 3/4).
\]
For \(a>0\), put
\[
\psi_a(t)=a^{-1}\psi(t/a).
\]
Define
\[
\boxed{G_4(t)=\frac{16}{7}\psi_{3/2}(t)-\frac{9}{7}\psi_2(t).}
\]

This kernel has the following properties.

### Support, smoothness, parity, and mass

It is real-valued, even, and in \(C_c^\infty(\mathbb R)\). Its support is contained in \([-2,2]\). Since every dilation preserves total mass,
\[
\int G_4(t)\,dt=\frac{16}{7}-\frac{9}{7}=1.
\]

### Positive flat core

For \(|t|\leq1\), both \(|t|/(3/2)\leq2/3<3/4\) and \(|t|/2\leq1/2<3/4\). Hence
\[
\psi_{3/2}(t)=\frac{2c}{3},
\qquad
\psi_2(t)=\frac c2,
\]
and therefore
\[
G_4(t)=\frac{16}{7}\frac{2c}{3}-\frac{9}{7}\frac c2
=\frac{37c}{42}>0
\quad (|t|\leq1).
\]

Thus the proposed kernel retains the paper's support and positive flat-core conditions. It violates exactly one part of Definition 7.1: **global non-negativity**. Indeed, if \(\psi>0\) on \((-1,1)\), then \(G_4(t)<0\) for \(3/2<|t|<2\), where the first dilate has vanished and the second has not.

### Vanishing second moment

Let
\[
m_2=\int_{\mathbb R}t^2\psi(t)\,dt.
\]
Scaling gives \(\int t^2\psi_a(t)\,dt=a^2m_2\). Consequently,
\[
\begin{aligned}
\int t^2G_4(t)\,dt
&=\frac{16}{7}\left(\frac32\right)^2m_2
 -\frac97(2)^2m_2\\
&=\frac{36}{7}m_2-\frac{36}{7}m_2=0.
\end{aligned}
\]

This is the central algebraic feature.

## 3. Fourth-order Fourier expansion

Use the Fourier-transform convention
\[
\widehat G_4(\xi)=\int_{\mathbb R}G_4(t)e^{-2\pi i\xi t}\,dt.
\]
Because \(G_4\) is even, its odd moments vanish. Taylor expansion at \(\xi=0\), together with its mass \(1\) and zero second moment, gives
\[
\widehat G_4(\xi)=1+O_{G_4}(|\xi|^4).
\]
More formally, expand the exponential through degree three; the linear and cubic terms integrate to zero by evenness, the quadratic term vanishes by the moment identity, and compact support bounds the fourth-order remainder. Thus
\[
\boxed{\widehat G_4(\xi)=1+O_{G_4}(|\xi|^4).}
\]

For \(G_{4,T}(x)=T^{-1}G_4(x/T)\), Poisson summation gives the same discrete-Fourier representation used in Bhowmik–Grimmelt. When \(T\|\beta\|\leq1\), the nearest Poisson term is
\[
1+O_{G_4}((T\|\beta\|)^4),
\]
and the remaining terms contribute \(O_{A,G_4}(T^{-A})\). Repeated integration by parts gives the same rapid decay away from the nearest rational point as in their Lemma 7.2.

## 4. Consequence for the major-arc approximation

Keep the notation and geometry of Bhowmik–Grimmelt Section 7. Let
\[
T_q=\frac{\eta Nq}{R},
\qquad 0<\eta\leq1,
\]
and assume the same Farey-separation condition \(10R^2\leq\eta N\). Define \(b_R\) and its discrete Fourier transform exactly as in their equations (7.3)–(7.4), but with \(G_4\) in place of their non-negative \(G\).

On a major arc centered at a reduced fraction \(a_0/q_0\), write \(\alpha=a_0/q_0+\beta\), with \(|\beta|\leq R/(q_0N)\). Then
\[
T_{q_0}|\beta|\leq\eta.
\]
The contribution from this nearest fraction is therefore \(1+O_{G_4}(\eta^4)+O_A(T_{q_0}^{-A})\). For every other reduced fraction \(a/q\), the same Farey-separation estimate as in the paper gives
\[
T_q\|\alpha-a/q\|\gg\frac{\eta N}{R^2}.
\]
There are \(O(R^2)\) such fractions. The original decay argument is unchanged, so the analogue of Lemma 7.2 is
\[
\widehat b_R(\alpha)=
\begin{cases}
1+O_{G_4}(\eta^4)
 +O_{A,G_4}\!\left(R^2(\eta N/R^2)^{-A}\right),
 &\alpha\in\mathfrak M(R),\\[2mm]
O_{G_4}(1)
 +O_{A,G_4}\!\left(R^2(\eta N/R^2)^{-A}\right),
 &\alpha\in\mathfrak m(R).
\end{cases}
\]
The major-arc error is fourth order rather than second order.

## 5. Consequence for the second-moment estimate

Let \(S_\phi(\alpha)\) and \(r_\phi(N)\) be as in Bhowmik–Grimmelt Section 7. The Parseval step in the proof of their Lemma 7.3 is
\[
\sum_{N\leq X}
\left|
r_\phi(N)-\int_0^1S_\phi(\alpha)^2\widehat b_R(\alpha)e(-N\alpha)\,d\alpha
\right|^2
\leq
\int_0^1|S_\phi(\alpha)|^4|1-\widehat b_R(\alpha)|^2\,d\alpha.
\]

On the major arcs, the new bound \(|1-\widehat b_R(\alpha)|\ll\eta^4\) gives a contribution
\[
\ll_{G_4}\eta^8X^3\log X,
\]
using the same bounds \(|S_\phi(\alpha)|\leq X\) and \(\int_0^1|S_\phi(\alpha)|^2d\alpha\ll X\log X\).

On the minor arcs, the proof is unchanged: \(|1-\widehat b_R(\alpha)|=O_{G_4}(1)\), and the same Vinogradov–Vaughan estimate gives
\[
\int_{\mathfrak m(R)}|S_\phi(\alpha)|^4d\alpha
\ll
\left(\frac{X^3}{R}+X^{13/5}\right)(\log X)^5.
\]

After choosing \(A\) large enough to absorb the Farey-separation tails (under the same polynomial scale-separation hypotheses), this yields the **candidate fourth-order analogue** of the paper's (7.8):
\[
\boxed{
\sum_{N\leq X}
\left|
r_\phi(N)-\int_0^1S_\phi(\alpha)^2\widehat b_R(\alpha)e(-N\alpha)\,d\alpha
\right|^2
\ll_{G_4}
\left(R^{-1}+X^{-2/5}+\eta^8\right)X^3(\log X)^5.
}
\]
The statement is to be read with the same range restrictions on \(N,R,\eta\) as the source lemma; in particular, the separation condition must hold throughout the range being summed. This range bookkeeping should be made fully explicit before this is presented as a stand-alone theorem.

## 6. Parameter balance

Balancing the two adjustable terms \(R^{-1}\) and \(\eta^8\) suggests
\[
\eta=R^{-1/8}.
\]
The Farey-separation condition \(10R^2\leq\eta N\), for \(N\asymp X\), then becomes
\[
10R^{17/8}\leq X.
\]
Thus one may take
\[
R=X^\vartheta,
\qquad \vartheta<\frac{8}{17}=0.470588\ldots
\]
with a fixed strict margin in the exponent. The published choice \(\eta=R^{-1/4}\) gives the familiar restriction \(\vartheta<4/9\). The signed-kernel calculation therefore enlarges the admissible denominator range in this smoothing/second-moment step.

**Important limitation:** the minor-arc term \(X^{13/5}\) remains. For \(\vartheta>2/5\), it dominates \(X^{3-\vartheta}\). Therefore the larger admissible \(R\)-range does not, by itself, improve the final mean-square exponent, the exceptional-set exponent, or prove that any particular even integer has a representation.

## 7. What has and has not been established

### Established in this note

- The explicit kernel \(G_4\) is smooth, even, supported in \([-2,2]\), has mass \(1\), is positive and constant on \([-1,1]\), and has zero second moment.
- Its continuous Fourier transform satisfies \(\widehat G_4(\xi)=1+O_{G_4}(|\xi|^4)\).
- The local Poisson/Taylor step underlying Lemma 7.2 therefore has fourth-order rather than second-order error.
- The Parseval calculation in Lemma 7.3 then gives the displayed candidate \(\eta^8\) contribution, with the same minor-arc term and the same range qualifications.

### Still requiring a complete audit

1. Re-run every estimate in Lemmas 7.2 and 7.3 with explicit constants depending on the signed kernel; verify the Farey-separation tail uniformly over the full \(N\)-range.
2. Check the downstream use of \(G\) in the fully explicit formula (Section 7.4), especially the error constants in the smoothed explicit formula.
3. Re-check Lemma 7.6. Its displayed proof appears to use smoothness, support, the normalization \(\int G=1\), and absolute-value bounds (with constants depending on \(\|G\|_1\) and derivatives), rather than pointwise non-negativity. This needs to be written out carefully for \(G_4\).
4. Re-check the argument in Section 8 before claiming that any later proposition or theorem transfers to the signed kernel.
5. Determine whether the wider \(R\)-range helps the zero-pair contribution \(\mathcal Z(N;R)\) at all. No such gain has been demonstrated here.

The original Definition 7.1 explicitly requires non-negativity. Our \(G_4\) is outside that definition, so any transferred result must be stated and proved under a revised kernel hypothesis. Do not cite the published paper as having proved this signed-kernel variant.

## 8. Correction to an earlier discussion

In the published paper, **Lemma 7.6 is the archimedean-factor estimate**, not a lemma about cancellation of phases between zero pairs. The zero–zero contribution is assembled in the explicit formula, notably equation (7.16). Future notes should use the paper's actual numbering.

## 9. Immediate next steps

1. Write out a standalone signed-kernel version of Lemma 7.2, including the Poisson tail.
2. Write out a standalone signed-kernel version of Lemma 7.3, clarifying the \(N\)-range and absorbing all tails.
3. Verify the signed-kernel version of Lemma 7.6 and the error terms in Proposition 7.5.
4. Only after these steps, ask whether the new parameter range changes the exceptional-zero analysis.

## References

- Bhowmik–Grimmelt (2026), [journal article and open-access PDF](https://doi.org/10.1007/s10476-026-00191-z), Section 7 (printed pp. 798–803), especially equations (7.3)–(7.21).
- Pintz (2018), [*A new explicit formula in the additive theory of primes with applications. II. The exceptional set in Goldbach's problem*](https://arxiv.org/abs/1804.09084).
