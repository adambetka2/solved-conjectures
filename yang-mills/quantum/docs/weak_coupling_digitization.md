# Weak-coupling digitization of compact gauge fields

The [Lean library](../lean/Digitization.lean) gives estimates for finite products of $SU(N)$, for finite-degree matrix-polynomial Galerkin realizations of the shell hypotheses, and for abstract bounded operators and time-dependent Dyson propagators. Passing from the degree-$B$ polynomial Galerkin spaces to the unbounded compact-group Hilbert space remains open in this development.

## Energy on a set of links

Fix $N\ge2$ and $M$ links with product probability Haar measure. Each plaquette uses four distinct links with specified signs. Assume that at most $k$ plaquettes meet each link. Write $K_S(f)$ for the sum of squared axis derivatives on $S$, $`m(f)=\|f\|_2^2`$, and $q$ for the form with electric coefficient $\kappa>0$ and Wilson coefficient $J\ge0$. Let $E_0$ be the infimum of $q/m$ over positive-mass states in the corresponding real or complex class.

[`simultaneous_freezing_uniform` and `complex_simultaneous_freezing_uniform`](../lean/Digitization/MultiLinkForm.lean) give, for every $S$ and every state,
```math
\kappa K_S(f)\le q(f)-E_0m(f)+
 C_N |S|\sqrt{\kappa(\kappa+Jk)}\,m(f).
```
The states have continuous waves and continuous derivatives along the Lie basis. Complex states are pairs of real ones. Freezing all of $S$ at once charges the excess energy only once. The proof replaces the selected variables by packets and controls each affected word by its incidences. With $\kappa=g^2$, $J=g^{-2}$ and $0< g\le1$, [`weak_coupling_simultaneous_freezing`](../lean/Digitization/MultiLinkForm.lean) gives the complex bound with $\sqrt{1+k}$ in place of the square root. The same file gives `ground_energy_linear_volume` for the real bottom.

For oriented cycles and nonnegative coefficients, [`physBottom_eq_coreBottom`](../lean/Digitization/GaugeGround.lean) equates the variational infima with and without gauge invariance on the real `SmoothCoreState` class. [`CoreEquivalence`](../lean/Digitization/CoreEquivalence.lean) extends this by convolution against the product of normalized squared cap packets (`molKernel`, `molKernel_zero_outside`) (`mollifyWave_simultaneous_approx`, `mollifySmooth_linkKin_le`): `coreBottom_eq_multiBottom`, `physBottom_eq_multiBottom` and `physBottom_eq_complexMultiBottom` equate the smooth-core and gauge-invariant bottoms with `multiBottom` and `complexMultiBottom`. The same module gives `positivity_improving_ground_unique_invariant` for a continuous symmetric strictly positive kernel on a compact second-countable space with a full-support Borel probability measure, given a nonzero continuous eigenfunction attaining the supplied quadratic-form upper bound, together with the concrete staple Haar-averaging rank lower bounds `concrete_single_link_rank_lower_bound` and `concrete_energy_window_rank_lower_bound` feeding [`single_link_rank_lower_bound`](../lean/Digitization/HardWall.lean). The [periodic vacuum construction](../../proofs/physical-vacuum/PROOF.md) uses its own closed graph.

## Charged matter

[`ChargedMatter`](../lean/Digitization/ChargedMatter.lean) treats loop-free links with a fixed-length site variable in $SU(N)$. The kinetic coefficients are $\gamma/J$ at sites and $g^2$ at links. The two potential coefficients are $g^{-2}$ and $J$.

- `higgs_physCoreBottom_eq_coreBottom` equates the two real smooth-core infima for $g,\gamma,J>0$, and [`higgs_coreBottom_eq_bottom` and `higgs_physCoreBottom_eq_bottom`](../lean/Digitization/CoreEquivalence.lean) equate them with `HiggsLattice.bottom` on real `MultiLinkState`.
- `higgs_simultaneous_freezing_large_J` controls the weighted kinetic sum over any subset of sites and links when $0< g\le1$, $\gamma>0$ and $1\le J\le C_0g^{-2}$. The cost per selected variable depends on $N,\gamma,C_0$ and the two incidence bounds.
- `higgs_site_deletion_concrete` bounds $(\gamma/J) K_x$ by the excess form plus $`2J d\,m(f)`$ at every site for $g,\gamma,J>0$, with $d$ the upper bound on site degree. Both form estimates use `HiggsLattice.bottom` on real `MultiLinkState`.

## Electric concentration and propagation

[`ShellSystem`](../lean/Digitization/AgmonWeight.lean) assumes a finite orthogonal resolution of the identity, bounded operators, kinetic shell bounds, finite interaction bandwidth, bounded support and degree, and the subset freezing inequality. For $0< g\le1$, the self-adjoint kinetic terms commute with all shell projections. Each self-adjoint interaction has norm at most two and acts on at most four indices. The shifted operator is $A=\sum T_e+g^{-2}\sum V_p-E_0 I$, where $E_0$ is a supplied scalar. On a finite-dimensional invariant window where $`\|A\psi\|\le E\|\psi\|`$, $E\ge0$, `ShellSystem.agmon_uniform_bound` gives
```math
 \|W\psi\|\le \sqrt2\,e^{2\alpha(E+(C_0+1)|S|)}\|\psi\|,\qquad
 W_j=\exp\min\left(b,\alpha g^{-2}\sum_{e\in S}F(g^2j_e)\right),
 \quad F(q)=q\,\mathrm{arsinh}(q)-\sqrt{1+q^2}+1 .
```
Here $b$ is arbitrary and `agmonAlpha` fixes $\alpha>0$ from the bandwidth and degree. The weighted energy identity controls the double commutator. `joint_electric_tail` and `single_link_moment_and_excess_tail` give joint tail and one-link moment estimates. [`HiggsShellSystem.agmon_uniform_bound`](../lean/Digitization/ChargedMatter.lean) allows variable kinetic and interaction coefficients with $0< k_i\le k_{\max}$, $J_p\ge0$ and $J_pk_i\le C$ on each support. It uses a lower kinetic bound and its own choice of $\alpha$.

[`ConcreteShellSystem`](../lean/Digitization/ConcreteShellSystem.lean) constructs these shell systems on the finite-degree matrix-polynomial Galerkin spaces `MultiPolySpace N M B` for every degree cutoff $B$: `matrixPoly_dense_continuous` gives Stone–Weierstrass density in $C(SU(N)^M,\mathbb{C})$, `casimir_tensor_shift_bound` proves the concrete Lie-algebra Casimir tensor-product shift bound $`|\sqrt\mu-\sqrt\lambda|\le\sqrt{(N^2-1)/N}`$, `wordDeficit_op_band` verifies the multi-link interaction bandwidth bound on `MultiPolySpace N M B`, and `weylCasimir_fundamental` matches `HardWall.weylCasimir` at the fundamental weight with `fundamentalCasimir N`.

The witnesses of `plaquetteModel_shellSystem` and `higgsLattice_shellSystem` carry the identities in `PlaquetteGalerkin` and `HiggsGalerkin`. These identify the supports, shells, projections, kinetic operators, potentials and shifted Hamiltonians. In the Higgs case they also fix the kinetic and interaction coefficients and the degree, kinetic and coupling bounds used by the exponential rate.

For any invariant subspace on which the shifted Hamiltonian has norm at most $E$, `plaquetteModel_concrete_agmon_bound` gives the weighted estimate, the one-link kinetic moment and the excess-tail estimate for `plaquetteHamiltonian`. The corresponding `higgsLattice_concrete_agmon_bound` gives the weighted estimate for `higgsHamiltonian`.

[`higgs_kinetic_bounds`](../lean/Digitization/HiggsTail.lean) adds the following bounds for each site or link of a `HiggsGalerkin` witness. Write $a=$ `higgsRate sys`, $k=\gamma/J$ at a site and $k=g^2$ at a link. Put $r=\sqrt k$, let $T$ be that variable's kinetic operator and let $Q$ select whole shells with $r(j_e+1)>R$. For $R\ge0$ and every $\phi$ in the window,
```math
L=\sqrt2(2k+12/a+576k/a^2)e^{2a(E+C_0+1)}\|\phi\|,\qquad
\|T\phi\|\le L,\qquad
\|(T-R^2I)Q\phi\|\le L\exp\!\left[-\frac{a}{2k}F(r\max(R-r,0))\right].
```
The upper kinetic bound comes from the concrete Casimir eigenvalues. The abstract Higgs shell assumptions supply only a lower bound. Keeping $k$ in the prefactor allows $\gamma/J>1$.

[`hard_wall_form_error`](../lean/Digitization/HardWall.lean) bounds the error of a supplied shifted-form projection using a product taper. `hard_wall_duhamel_error` propagates a projection estimate given bounded generators, group and intertwining data. `peter_weyl_dim_bound` bounds a sum of squared Weyl dimensions and `weylCasimir_ge_half_sq` gives the quadratic lower bound $\lambda_1^2/2\le c(\lambda)$.

[`lieb_robinson_gronwall`](../lean/Digitization/LocalPrediction.lean) solves a graph integral inequality, and `weak_duhamel_local_comparison` compares full and restricted Heisenberg expectations under supplied commutator and localization estimates. [`OperatorLiebRobinson`](../lean/Digitization/OperatorLiebRobinson.lean) supplies the bounded-operator dynamics feeding these estimates: time-dependent Dyson propagators (`dysonProp_integral_eq`, `dysonProp_hasDerivAt`, `dysonProp_norm_apply`, `dysonProp_unique`, `dysonProp_comp`, `dysonProp_adjoint`, `dysonProp_const`, `dysonProp_interaction_eq`, `dysonProp_trunc_error`, `dysonProp_diff_duhamel`), operator-level finite-range Lieb–Robinson commutator and restriction bounds (`operator_lieb_robinson_local_term`, `operator_lieb_robinson_commutator`, `operator_lieb_robinson_restriction`), the overlap decomposition (`hhkl_overlap_decomposition_error`), coupling-independent interaction-picture restriction and end-to-end `ShellSystem` local prediction (`interaction_picture_restriction_bound`, `cappedKin_norm_le`, `end_to_end_local_prediction`), capped-kinetic Dyson buffer agreement (`dyson_bandwidth_buffer_agreement`), purification channel and projection bounds (`purification_channel_error`, `purification_projection_loss`), and segmented Dyson truncation (`low_wiebe_dyson_segment_error`). [`buffered_full_grid_taylor_agreement`](../lean/Digitization/BufferedEvolution.lean) takes a contraction between two spaces and derives evolution error at most $`4\cdot2^{-m}\|f\|`$ for $f\in\mathrm{Band}(b_0)$ under one-step band growth and intertwining below $b$, $b_0+m\le b$, $\|H_{\rm cap}\|,\|H_{\rm grid}\|\le\Lambda$ and $2e|t|\Lambda\le m$; `dyson_shell_support` controls products of banded insertions conjugated by shell-preserving exponentials.

`end_to_end_local_prediction` assumes pairwise commutation of the magnetic operators and the stated locality, moment and observable hypotheses. Its cap replaces a whole shell by $R^2 I$ whenever $g(j_e+1)>R$. The Galerkin construction alone does not supply the commutation hypothesis.

For example, consider two $SU(2)$ plaquettes sharing one link $x$ and otherwise disjoint, at degree $B=1$ per link. Write $y,z$ for the inverse products of the other triples so that the normalized traces in unit quaternion coordinates are $x\cdot y,x\cdot z$. Haar projection of $x_i x_j$ onto the constants and linear functions gives $\delta_{ij}/4$ by symmetry and parity. The commutator of the compressed deficits applied to $x_0$ is therefore $((x\cdot y)z_0-(x\cdot z)y_0)/4$, which equals $1/4$ at $x=y=\mathbf i$, $z=1$. This example is a direct calculation outside Lean.

## Local prediction with overlapping plaquettes

[`galerkin_locality`](../lean/Digitization/GalerkinLocality.lean) guarantees an assignment of each plaquette to a link in its support. A group contains that link and the supports of all plaquettes assigned to it. Two groups are adjacent when they share a link. If each link meets at most $k$ plaquettes, the degree, including the group itself, is at most $(1+4k)(1+k)$. Product Haar integration makes the compressed plaquette matrix the identity on the complementary tensor factors. Off this graph, a full group commutes with a capped group, and two capped groups commute. The same graph works at every cap.

[`noncommuting_local_prediction`](../lean/Digitization/TermPrediction.lean) uses these two commutation relations. Write $T_e$ for a kinetic term plus its assigned magnetic terms, $C_e$ for the group with the kinetic cap, and $B_n=\{e:d(e)\le n\}$. The comparison evolves the full sum of $T_e$ against the sum of $C_e$ on $B_{n+1}$, so it also drops magnetic terms assigned outside that ball. It applies for $t,R\ge0$, a unit vector in the invariant energy window and a self-adjoint observable of norm at most one. Both types of group must commute with the observable at positive distance, and $d(e)\le d(f)+1$ along each edge.

The error uses the kinetic excess on $B_{n+1}$ and a boundary term on $B_{n+2}\setminus B_{n+1}$. The propagation rate uses $J=R^2+2k/g^2$ and the graph degree. This leaves the coupling-independent estimate open for overlapping Galerkin plaquettes. The plaquette construction identifies `sys.g` and `sys.kMax` with $g$ and $k$. The chosen observable, distance labels and energy window still require their own checks.

## Matrix geometry

- [`almost_commuting_sun_approx`](../lean/Digitization/AlmostCommuting.lean) approximates $k$ special unitaries with pairwise Frobenius commutators at most $\delta\ge0$ by commuting special unitaries within $`(1+\pi/2)\,\mathrm{approxConst}(k,N)\sqrt\delta`$ for $N\ge1$. The constant depends on both parameters.
- [`GaugeCoordinates`](../lean/Digitization/GaugeCoordinates.lean) gives a measure-preserving chord transformation, a commutator bound given a word decomposition, an integration by parts identity for witnessed second derivatives, and simultaneous diagonalization of commuting special unitaries.
- [`boundary_ball_packing` and `sun_poly_restriction_dim_le`](../lean/Digitization/BoundaryPacking.lean) give a packing by products of open Frobenius balls of radius $0< g\le 1/8$ in $SU(N)^{b-1}$ for $N\ge2$ and a dimension bound for restrictions of complex entry polynomials of total degree at most $n$ for $N\ge1$. The latter uses the determinant relation. A packing alone gives no spectral rank bound.

## Verification and scope

Run `./scripts/verify.sh weak-coupling-digitization` from the repository root. The [statement checks](../lean/Digitization/StatementAudit.lean) include concrete instances and selected signatures. The [target registry](../../../scripts/targets.parquet) lists the exported roots.

The remaining steps include passing from the degree-$B$ polynomial Galerkin spaces to an unbounded self-adjoint Peter–Weyl realization on $L^2(SU(N)^M)$, constructing the strictly positive heat kernel on $SU(N)^M$ feeding `positivity_improving_ground_unique_invariant`, preparation and readout of encoded states, and a circuit with proved costs. No full simulation, staggered fermion implementation, continuum convergence or mass-gap conclusion follows here.

Adam Betka directed the research. OpenAI ChatGPT (Grace) developed the [original research notes](https://github.com/adambetka2/solved-conjectures/tree/422453508193e46c68b99c41d89ed0d7a661c36d/yang-mills/quantum/docs). Their additional simulation and compression proposals remain separate from these Lean statements.
