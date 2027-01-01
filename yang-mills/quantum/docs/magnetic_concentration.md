# Magnetic concentration in compact SU(N) Hamiltonians

**Paper-level result.** This note concerns the original compact Wilson Hamiltonian, not an effective Gaussian approximation. It supplements the [electric concentration and freezing estimates](weak_coupling_digitization.md). It is not a Lean theorem.

## Model and conclusion

Let the spatial lattice be a periodic cubic grid in dimension $d\ge2$ with periods divisible by eight, $N\ge2$, and $0<g\le1$. Use product probability Haar measure on $SU(N)^{\mathcal E}$. Let $K_e$ be the nonnegative bi-invariant link Laplacian in a fixed Frobenius normalization, $V_p=1-\operatorname{Re}\operatorname{tr}(U_p)/N=\|U_p-I\|_F^2/(2N)$, $B_p=g^{-2}V_p$, and
$$H=g^2\sum_e K_e+\sum_p B_p,\qquad A=H-E_0,\qquad \Pi_E=\mathbf1_{[0,E]}(A).$$
Here $E_0=\inf\sigma(H)$ on the unrestricted product Hilbert space, and the closed form is the ordinary Haar Sobolev form. Compact ellipticity and bounded potential at every fixed lattice and $g$ give compact resolvent and a unique positive normalized ground state $\Omega$ (positivity improving). Gauge invariance follows from uniqueness. Thus the unrestricted bottom agrees with the physical bottom. This also follows from the separately [formalized periodic vacuum](../../proofs/physical-vacuum/PROOF.md) when its conventions match.

**Theorem 1.** There are $\eta,C,J>0$, depending only on $N,d$, such that for every finite set of distinct plaquettes $S$,
$$B_S=\sum_{p\in S} B_p\le J A+C|S|I$$
as closed forms, and for all $E\ge0$,
$$\|e^{\eta B_S}\Pi_E\|\le\sqrt2\,e^{C(E+|S|+1)}.$$
In particular
$$\|\mathbf1_{\{B_p\ge u_p,\ p\in S\}}\Pi_E\|^2
\le 2\exp(2C(E+|S|+1)-2\eta\sum_{p\in S}u_p).$$
The constants do not depend on the volume, the rank of the window, or $g$. Restriction to gauge singlets is allowed. The same estimate applies at every individual real time, since $\Pi_E$ commutes with $H$.

**Theorem 2.** On the stationary positive-ground-state Euclidean path law, for any imaginary-time interval of length one in lattice units,
$$\mathbb P_\Omega\left(\sup_{0\le t\le1}\|U_p(t)-I\|_F/g\ge R_p,\ p\in S\right)
\le e^{C|S|-c\sum_{p\in S}R_p^2}.$$
This is a vacuum Euclidean path statement, not an all-state probability for a real-time path.

## Proof of the form bound

A product of smooth normalized packets supported in exponential-coordinate balls of radius proportional to $g$ has single-link kinetic energy bounded by a constant: $g^2\|\nabla f_g\|^2=O(1)$. Unitarity gives $\|\prod_{i=1}^4 u_i^{\pm1}-I\|_F\le\sum_i\|u_i-I\|_F$, so its plaquette energy is also bounded. Consequently $0\le E_0\le C M$, where $M$ is the number of sites.

The unrestricted trace $\operatorname{Tr}e^{-TH}$ has the Feynman–Kac representation on independent link Brownian loops of length $T$, with the magnetic weight $\exp(-\int_0^T\sum_pB_p\,dt)$. The loop measures include their free heat-trace normalizations, which cancel in partition ratios. Reflections through paired planes of sites leave the link paths along the planes fixed and exchange the other links, reversing orientations as necessary. No elementary plaquette lies in both open half-spaces. Conditional on the fixed-plane paths, the free loop law factors and the potential splits into the two reflected parts and a common boundary part. For every bounded function $F$ of one closed half the reflected expectation is an integral of absolute squares. This proves spatial reflection positivity, including for functions of the full time circle.

Tile the torus into width-four cubes. In a seed choose a strictly interior plaquette. Reflections disseminate it into one strictly interior plaquette per cube, hence these plaquettes are distinct and link-disjoint. There are $m=M/4^d$ cubes and an even number of cubes per axis. The mixed chessboard inequality applied to the positive bounded cell functions $\exp(\int_0^T B_p\,dt)$ (at fixed $g,T$) gives, for any selected subset $D$ of the disseminated plaquettes,
$$\frac{\operatorname{Tr} e^{-T(H-B_D)}}{\operatorname{Tr}e^{-TH}}
\le\left(\frac{\operatorname{Tr} e^{-T(H-B_{\rm all})}}{\operatorname{Tr}e^{-TH}}\right)^{|D|/m}.$$
Here $B_{\rm all}$ removes exactly the one plaquette in each tile. Since $H-B_{\rm all}\ge0$, logarithms divided by $T$ followed by $T\to\infty$ give $E_0-E_0(H-B_D)\le C|D|$. Equivalently $B_D\le A+C|D|$ as forms.

Partition arbitrary plaquettes by direction pair and starting-vertex residue modulo eight. For each of the finitely many classes one can translate the tiling so that every plaquette in the class is an interior copy of the same seed in cells of the same reflection parity. The estimate just proved applies to the selected cells, with constants unchanged. Summing over the classes gives the stated $J A+C|S|$. There is no assumption of translation invariance of the state.

## Weighted spectral-window proof

Differentiating $V_p$ from its squared deficit expression and using the bounded incidence degree gives
$$g^2\sum_e|\nabla_e B_S|^2\le C B_S.$$
At fixed lattice, set $W=e^{\eta B_S}$. This is a smooth bounded multiplier. Choose a unit $\psi\in\operatorname{ran}\Pi_E$ maximizing $m=\|W\Pi_E\|$, possible by compact resolvent. The product rule for the closed Schrödinger form (or integration by parts on smooth eigenvectors) gives
$$\langle W\psi,A W\psi\rangle
=\operatorname{Re}\langle W\psi,W A\psi\rangle+
g^2\sum_e\int|\nabla_e W|^2|\psi|^2
\le E m^2+C\eta^2\langle W\psi,B_S W\psi\rangle.$$
In the first term $A\psi$ is in the same window and has norm at most $E$. Combining with the form bound and choosing $JC\eta^2\le1/2$ gives $\langle W\psi,B_S W\psi\rangle\le C'(E+|S|)m^2$. At least half the squared norm of $W\psi$ lies where $B_S\le2C'(E+|S|+1)$, by Markov's inequality. On that set $W$ is bounded by the exponential of this threshold times $\eta$. This proves Theorem 1, including its operator norm on the entire window. The tail follows by multiplying by the simultaneous event projection. No sum over eigenstates is needed.

## Euclidean path estimate

For one link, the matrix entries of its Brownian motion have martingale quadratic variations bounded by $C_Ng^2$ on the unit interval and drift bounded by $C_Ng^2$. Exponential martingale inequalities, followed by a finite union over real and imaginary entries, bound the probability of displacement greater than $gR/16$ by $Ce^{-cR^2}$ uniformly in the initial point. Enlarge $C$ for small $R$.

If a plaquette reaches deficit $gR$ during the interval, either one of its four links underwent such a displacement, or its deficit is at least $gR/2$ for the whole interval (compare to the hitting time by the unitary product inequality). In the latter case its integrated magnetic weight is at most $e^{-cR^2}$. The one-plaquette restricted Feynman–Kac row sum is therefore at most $Ce^{-cR^2}$. For a link-disjoint set $D$, drop the other nonnegative potentials and multiply the row bounds using independence. Time reversal gives the same column bound; the Schur test bounds the restricted kernel operator norm by $e^{C|D|-c\sum R_p^2}$. The stationary vacuum law is obtained by the positive ground transform; its probability of the event is $e^{E_0}\langle\Omega,K_{\rm event}\Omega\rangle$. Thus it is bounded by $e^{CM+C|D|-c\sum R_p^2}$.

The finite-time-circle measures converge on fixed path segments to this stationary law by the simple ground state and compact resolvent. Reflection positivity passes to the limit. Disseminate a single interior bad-plaquette event over the width-four tiling and use the preceding disjoint bound; taking the $m$-th root absorbs the volume term into a constant. Mixed chessboard then handles heterogeneous thresholds in selected tiles. As in the form proof partition into residue and orientation classes; apply the estimate to a class carrying at least $1/J$ of the total squared threshold. This proves Theorem 2.

## Consequences and limits

Fix a connected set of $k\ge1$ distinct plaquettes in a bounded physical region. For a normalized state in $\mathrm{ran}\,\Pi_E$, the probability that $\|U_p-I\|_F\ge\delta$ at every selected plaquette at a given time is at most
$$
2\exp\!\left(2C(E+k+1)-\frac{\eta k\delta^2}{Ng^2}\right).
$$
Indeed, take $u_p=\delta^2/(2Ng^2)$ in Theorem 1. The energy cost is necessary for a bound uniform in $E$. At fixed $g$, normalized spectral truncations of a vector supported on a positive-measure bad event converge to that vector as $E\to\infty$. For the unit vacuum Euclidean interval Theorem 2 gives $e^{Ck-ck\delta^2/g^2}$ with $R_p=\delta/g$. In the following spatial window estimates assume $E$ remains uniformly bounded as the grid is refined. The number of rooted connected sets of size $k$ is at most $C a^{-d}D^k$ for a fixed incidence degree $D$. If $g(a)^2\le C_0/\log(1/a)$, choosing $k>(d+\epsilon)C_0/(c\delta^2)$ rules out larger spatial clusters with probability tending to one. Covering a fixed Euclidean physical time interval incurs one further factor $a^{-1}$; this counts spatial clusters in each time slab, not spacetime connectivity. At $g(a)^2=O(a)$, the same union bound gives simultaneous deficits $O(\sqrt{a\log(1/a)})$ in a fixed bounded spacetime region.

The estimate controls magnetic fields and energy-window readouts, independently of the companion electric estimates. It is not a joint classical law for noncommuting electric and magnetic measurements, a continuum construction, or a mass-gap estimate.

## Prior work and verification

The use of reflection positivity, chessboard inequalities and Agmon identities is classical. The paper-level step here is to apply chessboard to a removed magnetic coupling, then to use the resulting relative form in the operator-norm weighted-window argument. Rivero's global magnetic-tail estimates explicitly retain a volume-dependent baseline; they do not supply this local, whole-window form estimate. This comparison does not establish priority. No new Lean target or kernel replay is claimed.

Adam Betka directed the research. OpenAI ChatGPT (Grace; exact model identifier not available in this interface) developed the analytical arguments and exposition.

### References

- S. Friedli and Y. Velenik, [Statistical Mechanics of Lattice Systems, Reflection Positivity, Theorem 10.11](https://www.unige.ch/~velenik/smbook/Reflection_Positivity.pdf).
- A. Rivero, [Gauge vacuum estimates: global tails and conditional slice transfer](https://arivero.github.io/navstokgap/notes/ground-state-measure-transfer.html).
- [Weak-coupling digitization, merged Lean baseline](https://github.com/adambetka2/solved-conjectures/tree/0873c97424258fa05330eb6932fe6d0922d33eec/yang-mills/quantum).
