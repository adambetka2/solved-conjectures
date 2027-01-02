# Positive Wilson star elimination

**Analytical partial result, not Lean-verified.** This is a finite Euclidean Wilson plaquette star calculation for arbitrary $SU(N)$ and positive anisotropic weights. One-link integration is classical; no novelty claim. It is not a replacement for the inherited compact history or the continuous-time heat-kernel slab.

Let $q(U)=N-\operatorname{Re}\operatorname{tr}U=\|I-U\|_F^2/2$. For actual oriented staples $S_i\in SU(N)$ and positive weights $a_i$ with sum one, set
$$
 M=\sum a_iS_i,\quad E(U)=\sum a_iq(US_i^*),\quad R=\min_{U\in SU(N)}E(U),\quad
 V=\sum_{i<j}a_i a_j q(S_iS_j^*).
$$
The weighted Hilbert variance identity gives exactly
$$
 E(U)=V+\tfrac12\|U-M\|_F^2,\qquad
 R=V+\tfrac12\operatorname{dist}(M,SU(N))^2.
$$
Choosing a staple $S_j$ with $\|S_j-M\|^2\le2V$ gives $V\le R\le2V$. In fact $R-V\le C_N V^2$. To prove it set $B=S_j^*M$. The Hermitian deficit $I-\operatorname{Re}B$ is positive with trace $\sum_i a_i q(S_j^*S_i)\le2V$. The anti-Hermitian part has norm $O(\sqrt V)$ and trace $O(V)$: on $SU(N)$, $|\operatorname{Im}\operatorname{tr}T|\le C_N q(T)$. For the latter, use principal eigenangles; if all are at most $\pi/N$ in modulus their sum is zero, so $\sum\sin\theta_l=\sum(\sin\theta_l-\theta_l)$ is bounded by $C\sum\theta_l^2$. Otherwise $q(T)\ge1-\cos(\pi/N)$. Remove the trace from the anti-Hermitian part of $B$ to get $X\in\mathfrak{su}(N)$ with $\|X\|\le C\sqrt V$, $\|B-(I+X)\|\le CV$. Since $\|\exp X-I-X\|\le C V$, $S_j\exp X$ proves the distance estimate. Thus $V$ is a positive actual pairwise closed-loop action and the extra compact projection term is nonnegative and quartic on small fields.

## Exact centered reference

Let $Q$ be a minimizer, $W=UQ^*$ and $B'=\sum_i a_i QS_i^*=H+iK$. Stationarity at $W=I$ for traceless anti-Hermitian tangents gives $K=kI$. Put $D=I-H\ge0$ so $\operatorname{tr}D=R$; the trace inequality above gives $|k|\le C_N R/N$. Exactly
$$
 E(WQ)-R=q(W)+\Delta(W),\qquad
 \Delta(W)=-\operatorname{tr}[(I-\operatorname{Re}W)D]+k\operatorname{Im}\operatorname{tr}W .
$$
Thus $|\Delta(W)|\le C_N R q(W)$ for all $W$. At $R$ sufficiently small the minimizer is unique and the centered action is at least $q(W)/2$. At rough $R$ one need not select a smooth minimizer.

## Positive normalized effective action

Let $t>0$ denote the total incident coupling,
$$
 J(t)=\int e^{-tq(W)}\,dW,\qquad Z(t,S)=\int e^{-tE(U)}\,dU,\qquad
 \Phi_t=-\log[Z(t,S)/J(t)].
$$
Generalized Hölder gives $Z\le J(t)$ exactly. Thus $\Phi_t\ge0$. With $d=N^2-1$, normalized Haar and local Gaussian coordinates give $c(1+t)^{-d/2}\le J(t)\le C(1+t)^{-d/2}$ and $\langle q^k\rangle_{\mu_t}\le C_k(1+t)^{-k}$ for $\mu_t=J(t)^{-1}e^{-tq}dW$: compare to the Gaussian on a fixed neighborhood of the identity, and use the positive minimum of $q$ on its compact complement. In particular $|\partial_t\log J|\le C/(1+t)$.

The centered estimate gives $Z\ge e^{-tR}J(t(1+C R))$, and when $R$ is small enough $Z\le e^{-tR}J(t(1-C R))$. Consequently $|\Phi_t-tR|\le C_N R$ on the small-$R$ branch. On its complement $Z\le e^{-tR}$ gives the uniform bound
$$
 (t-C_N\log(2+t))R\le\Phi_t\le (t+C_N)R .
$$
The logarithmic entropy loss on rough stars is localized on actual positive frustration.

On the good branch write $\Phi_t=tR-\log\langle e^{-t\Delta}\rangle_{\mu_t}$. Conjugation invariance gives $\langle I-\operatorname{Re}W\rangle=(\langle q\rangle/N)I$ and inversion symmetry gives zero mean for the imaginary trace. For $G(s)=\log\langle e^{-s t\Delta}\rangle$, $G'(0)=t\langle q\rangle R/N$ exactly. The second derivative is $t^2\operatorname{Var}_{\mu_{t,s}}(\Delta)$; small $R$ permits comparison of its positive weight with $e^{-tq/2}$ and $J(3t/2)$, proving $G''=O_N(R^2)$ uniformly for $t\ge1$. Hence
$$
 \Phi_t=(t-c_N(t))R+O_N(R^2),\qquad c_N(t)=t\langle q\rangle_{\mu_t}/N .
$$
This is the exact finite-$t$ affine coefficient of this single-star normalization, not the running Yang--Mills beta function of a blocking shell. Keeping $c_N(t)$ as its integral definition needs no asymptotic expansion.

For simultaneous active links with no plaquette containing two selected links, condition on remaining actual links. Each original incident plaquette belongs to one star, so integration gives the product of $J(t_e)e^{-\Phi_{t_e}}$, leaving untouched plaquettes once. A signed joint source is carried through the product of their actual positive normalized conditional kernels, with variation bounded by its original absolute envelope. There is no separate signed denominator. The positive residuals may not be substituted as equalities for their lower bounds in the next shell. Inherited interactions are not in general independent Wilson stars, and repeated rough logarithmic losses are not a summable running coefficient. No continuum or all-scale result follows.

For background on one-link integration and Wilson staples see [finite group integral methods](https://open.uct.ac.za/server/api/core/bitstreams/de9ce291-e0f1-4345-885b-f245a129b231/content) and [lattice topological-charge comparisons](https://doi.org/10.1007/s10052-020-7984-9).

Adam Betka directed the research. OpenAI ChatGPT (Grace; exact model identifier unavailable) developed the analytical arguments.
