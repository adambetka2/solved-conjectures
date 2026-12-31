# Energy-constrained locality

**Analytical result independently reviewed on paper; not Lean-verified.** Extend [Coupling-scaled propagation](propagation.md) for the actual untruncated Wilson Hamiltonian, pure or with bounded local even Wilson matter. Let lattice volume be $V$, local even bounded readout $B$ have support $S$, and $H_R$ retain all electric terms and only interactions supported inside the radius-$R$ neighborhood of $S$. Let the initial physical trace state $\rho$ have $\operatorname{Tr}\rho(H-E_0)\le E$ in lattice units. No mass gap is assumed.

Uniformly in coupling and volume, $-CV\le E_0\le CV$: for the pure upper take local link packets at width $g$ in the unrestricted space, with energy $O(V)$, and use positivity-improving compact heat flow to see that the normalized pure ground is gauge invariant. Tensor with an on-site matter singlet for the coupled upper. Since magnetic terms are positive and matter bounded by $CV$, the full and truncated evolved states both satisfy
$$
g^2\operatorname{Tr}\rho_t\sum_e C_e,\quad
g^2\operatorname{Tr}\rho_t^R\sum_e C_e\le C(V+E).
$$
For the truncated state use $H_R\le H+CV$ initially and energy conservation. This works for any finite mean-energy trace state by form approximation.

Let $P={\bf1}_{[0,\Lambda]}(g^2\sum_{e\in S}C_e)$ and $B_\Lambda=PBP$. The local cutoff is gauge invariant, commutes all relevant axes, and has finite spatial rank. The gentle projection bound (purify the state and apply Cauchy–Schwarz) yields measurement difference at most $2\|B\|\sqrt{C(V+E)/\Lambda}$ for both states. The bounded finite-rank local smooth kernel $B_\Lambda$ preserves full Hamiltonian domain: it maps local variables into finite Casimir modes and commutes the exterior electric operator; the remaining finite-volume potential is bounded. Its axis commutator is at most $2\|B\|\sqrt{\Lambda}/g$. The color residual identity in [Coupling-scaled propagation](propagation.md) applies on full domain to such an operator by strong product differentiation and density, not only to multiplication observables. For Wilson matter add the local CAR residuals from that argument, whose source and force coefficients are bounded as before.

The initial scaled graph cost is thus at most $C\|B\|(1+g^{-1}+\sqrt\Lambda)$, with support $S$. Sum omitted interaction commutators (including interactions crossing the boundary of the retained region) using the exponential graph estimate. Taking the supremum of the readout expectation difference gives
$$
\sup_{\|B\|\le1}\left|\operatorname{Tr}\rho(\tau_t(B)-\tau_t^R(B))\right|
\le C\sqrt{\frac{V+E}{\Lambda}}
+C_\mu |S|(1+g^{-1})(1+g^{-1}+\sqrt\Lambda)e^{v_\mu |t|-\mu R/2}.
$$
The supremum is over bounded even local readouts in the stated algebra, including gauge-invariant physical observations. This is a dual-norm statement on that algebra, not a physical Hilbert-space tensor factor. For $D_R=\mu R/2-v_\mu|t|>0$ choose $\Lambda=(1+V+E)e^{D_R}$. The error is then bounded by a polynomial in $V+E,|S|,1/g$ times $e^{-D_R/2}$. At fixed physical volume and bounded physical energy, $E=aE_{\rm phys}$ and $t=t_{\rm phys}/a$; choose $R=\lceil r/a\rceil$ with $r>2v_\mu|t_{\rm phys}|/\mu$. Along $\log(1/g)=o(1/a)$, the error is exponentially small under refinement. This does not claim an arbitrary-readout fixed-lattice radius independent of coupling or continuum construction.

## Obstruction for norm-only bounds

Even the actual pure Wilson model contradicts an exponential locality bound with prefactor depending only on support sizes and $\|A\|\|B\|$, and constants independent of both coupling and volume, on all bounded physical readouts. Set $\hbar=g^2$, so $H_g=\hbar^{-1}(-c_e\hbar^2\Delta+c_m W)$. Use periodic spatial lengths $L_x>4R+8$, other lengths fixed, and the classical fundamental SU(N) stripe of commuting links $U_{x,2}=\exp(T\theta_{x_1})$, $T=\operatorname{diag}(i,-i,0,\ldots,0)$, other links identity. With momenta along $T$ in direction 2 the stripe is invariant: Wilson forces in direction 1 cancel by transverse translation and the remaining plaquette gradient lies in $T$. Linearization at identity is the nearest-neighbor rotor wave equation.

Choose initial $\theta_0=\delta$, all others zero, zero momenta. A gauge-invariant phase kick $\exp(i f/\hbar)$, with $f$ the sum of fundamental plaquette class functions on the fixed transverse plane between sites 0 and 1, shifts momenta there by opposite values proportional to $\sin\delta$. In the linearization at $\delta=0$, a target plaquette at $R$ has initial-displacement response proportional to $t^{2R}$ and kick response proportional to $t^{2R-1}$, since these are the shortest paths of powers of the discrete Laplacian. Choose fixed sufficiently small positive $t\le1$ and then small nonzero $\delta$; the exact nonlinear plaquette traces differ. Choose a smooth target function in $[0,1]$ separating these two values.

Take a normalized invariant tube packet of width $\sqrt\hbar$ around the compact gauge orbit of the initial configuration. It is physical, its scaled kinetic expectation is $O(\hbar)$, and its semiclassical measure is the invariant orbit measure with zero momentum. The gauge-invariant phase kick shifts momentum by $df$, horizontal to gauge orbits. Ordinary finite-time semiclassical propagation on the compact link manifold gives the two limiting target observations, 0 and 1; conservation of bounded scaled energy allows compact momentum cutoffs. The physical commutator norm therefore has liminf at least 1 for arbitrary separation $R$ as $g\to0$, contradicting a norm-only bound with uniform exponential lightcone. The readout resolves arbitrarily fine classical tails and the kick costs microscopic energy of order $g^{-2}$; this does not contradict the energy-constrained refinement estimate.

Adam Betka directed the research. OpenAI ChatGPT (Grace; exact model identifier unavailable) developed the analytical arguments.
