# Graded Wilson propagation and baryon Matsubara screening

**Analytical result for the actual finite-lattice Wilson gauge–matter Hamiltonian; not Lean-verified.** This extends [Coupling-scaled Wilson propagation](propagation.md) to bounded odd gauge-invariant onsite observables. It gives a cutoff-uniform physical screening estimate at nonzero fermionic Matsubara frequency for these lattice matrix elements. It does not construct renormalized continuum baryon fields, establish a gap for the entire odd spatial-transfer spectrum, or prove a signed periodic pressure lower bound.

## Graded propagation

Use the full untruncated link Hilbert space tensored with the finite fermion Fock space, with Hamiltonian
$$
H=\kappa\sum C_e+J\sum W_p+\sum c^\dagger h(U)c,
\quad \kappa=c_e g^2,\quad J=c_m g^{-2},
$$
where the actual Wilson one-body hopping and masses are uniformly bounded in dimensionless lattice units. Let $B$ be homogeneous in fermion parity and have the genuine domain and bounded invariant-axis commutator properties required in [Coupling-scaled Wilson propagation](propagation.md). Since $H$ is even, $A_t=e^{itH}Be^{-itH}$ has fixed parity $p$. Define the graded commutator
$$
[A,C]_{\mathrm{gr}}=AC-(-1)^{p_Ap_C}CA .
$$
The link and invariant-axis operators are even. Thus the exact kinetic cancellation and invariant-axis translation identity of the earlier propagation argument are unchanged, with the same scaled variables $X_e=g^{-1}\|U_e^{-1}A_tU_e-A_t\|$ and $Y_{ei}=g\|[D_{ei},A_t]\|$.

For the CAR variables put
$$
Z_x=\sum_i\big(\|[A_t,c_{x,i}]_{\mathrm{gr}}\|+
\|[A_t,c_{x,i}^\dagger]_{\mathrm{gr}}\|\big).
$$
A differentiated matter force is a finite-range even bilinear. Its commutator is controlled by the graded product identity
$$
[A,c^\dagger h c]_{\mathrm{gr}}
=[A,c^\dagger]_{\mathrm{gr}}hc
+(-1)^p c^\dagger[A,h]c
+(-1)^p c^\dagger h[A,c]_{\mathrm{gr}} .
$$
Hence the scaled axis force adds terms bounded by local $gZ+g^2X$. The exact CAR Heisenberg derivative $[H,c_x]=-\sum_y h_{xy}(U)c_y$ is bounded and local. The graded Jacobi identity with even $H$, followed by strong Duhamel integration on the genuine Hamiltonian domain and bounded extension, gives
$$
\frac{d}{dt}[A_t,c_x]_{\mathrm{gr}}
=i[H,[A_t,c_x]_{\mathrm{gr}}]-i[A_t,[H,c_x]]_{\mathrm{gr}} .
$$
Its integral norm estimate adds local $Z+gX$. The adjoint estimate is identical. All coefficients in the nonnegative integral inequalities for $X,Y,Z$ are bounded independently of $g\le g_0$ and volume. The same weighted Picard iteration as the even proof therefore gives coupling-uniform propagation.

For odd $N$, an onsite colour-antisymmetric product of $N$ fermion annihilators (or its adjoint), with suitable fixed spin/flavour indices, is a bounded odd gauge-invariant baryon operator because $\det U=1$. It commutes the electric axes and link multiplication and preserves the full electric and Hamiltonian operator domains. Its initial $X,Y$ vanish and its initial $Z$ is bounded and supported at that site. For two such normalized operators at $x,y$, graded Leibniz bounds their time-evolved anticommutator by the local $Z_y$:
$$
\|\{\tau_t(B_x),B_y\}\|\le C_\mu
 \exp(v_\mu |t|-\mu\,\operatorname{dist}(x,y)).
$$
The constants are independent of coupling and lattice volume in lattice units. Restriction to the physical sector is legitimate: the operators and evolution preserve Gauss invariance. No fermion hopping-only propagation assumption is used; the argument includes the unbounded electric gauge term.

## Exact thermal identity

Let $H_{\rm phys}=a^{-1}H$ with fixed calibrated physical units, and let $\rho_\beta$ denote its normalized physical thermal density. For bounded odd gauge-invariant $A,B$, define
$$
F(\tau)=\operatorname{Tr}\!\left(\rho_\beta e^{\tau H_{\rm phys}} A e^{-\tau H_{\rm phys}} B\right),
\quad 0<\tau<\beta ,
$$
understood as the thermal trace of the ordered heat factors. At fermionic Matsubara frequency $\omega=(2n+1)\pi/\beta$, set $F_\omega=\int_0^\beta e^{i\omega\tau}F(\tau)\,d\tau$. For energies $E_i,E_j$ the coefficient of $A_{ij}B_{ji}$ is
$$
-\frac{e^{-\beta E_i}+e^{-\beta E_j}}{Z_\beta(E_i-E_j+i\omega)}.
$$
The spectral sums and integrals are justified by row/column Cauchy and endpoint convexity of $e^{-(\beta-\tau)E_i-\tau E_j}$; the thermal trace is finite at fixed lattice. The same coefficient is exactly the Laplace transform of the thermal anticommutator, giving
$$
F_\omega=i\,\operatorname{sgn}(\omega)\int_0^\infty
 e^{-|\omega|t}\operatorname{Tr}\!\left(
 \rho_\beta\{A(\operatorname{sgn}(\omega)t),B\}\right)\,dt .
$$
This sign is for the stated Euclidean convention; the estimate is convention independent.

For physical separation $r$ and bounded onsite baryons, the propagation estimate in physical units gives a bound $C\exp(vt/a-\mu' r/a)$ on the thermal anticommutator, together with the trivial bounded-operator estimate. Split the Laplace integral at $t_0=\mu' r/(2v)$. Then
$$
|F_\omega|\le \frac C{|\omega|}
\left[e^{-\mu' r/(2a)}+e^{-|\omega|\mu' r/(2v)}\right].
$$
This is uniform in microscopic cutoff, coupling and volume. At fixed physical $\beta$ and Matsubara index it gives physical exponential screening in the refinement limit. It does not assert the second exponential alone at arbitrarily high frequency relative to a fixed cutoff.

## Scope of the screening statement

At fixed transverse periods, a positive spatial-transfer spectral expansion for a reflected local Matsubara-projected source can exclude slower decay in the states to which that source couples. The local matrix-element estimate alone does not establish density or completeness of these sources in the entire odd transfer Hilbert space, which contains products at several original Euclidean times. Nor does an odd gap alone control the relative multiplicities of odd and even transfer eigenstates. In particular periodic spatial fermion boundary conditions for odd $N$ give a parity supertrace, not a positive spatial trace. No signed pressure lower bound follows from this screening estimate without the missing sector-completeness and relative trace control.

## Relation to earlier results

The use of locality to obtain finite-temperature fermionic correlation decay is established; see M. B. Hastings, [Decay of correlations in Fermi systems at nonzero temperature](https://arxiv.org/abs/cond-mat/0406348) (2004). The point of the estimate here is the coupling-scaled propagation calculation for the actual untruncated Wilson gauge–matter system and the corresponding physical refinement bound. It is not a determination of the baryon screening mass. The numerical high-temperature QCD screening spectrum is studied in [Baryonic screening masses in QCD at high temperature](https://arxiv.org/abs/2405.04182) (2024). No priority claim is made for general fermionic thermal clustering.

Adam Betka directed the research. OpenAI ChatGPT (Grace; exact model identifier unavailable) developed the analytical arguments.