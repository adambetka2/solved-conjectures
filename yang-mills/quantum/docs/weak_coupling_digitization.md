# Weak-coupling digitization of compact gauge fields

The [Lean library](../lean/Digitization.lean) gives estimates for finite products of $SU(N)$ and for abstract operators with finitely many electric shells. The two settings have different hypotheses. Realizing the shell hypotheses on the full compact-group Hilbert space remains open in this development.

## Energy on a set of links

Fix $N\ge2$ and $M$ links with product probability Haar measure. Each plaquette uses four distinct links with specified signs. Assume that at most $k$ plaquettes meet each link. Write $K_S(f)$ for the sum of squared axis derivatives on $S$, $`m(f)=\|f\|_2^2`$, and $q$ for the form with electric coefficient $\kappa>0$ and Wilson coefficient $J\ge0$. Let $E_0$ be the infimum of $q/m$ over positive-mass states in the corresponding real or complex class.

[`simultaneous_freezing_uniform` and `complex_simultaneous_freezing_uniform`](../lean/Digitization/MultiLinkForm.lean) give, for every $S$ and every state,
```math
\kappa K_S(f)\le q(f)-E_0m(f)+
 C_N |S|\sqrt{\kappa(\kappa+Jk)}\,m(f).
```
The states have continuous waves and continuous derivatives along the Lie basis. Complex states are pairs of real ones. Freezing all of $S$ at once charges the excess energy only once. The proof replaces the selected variables by packets and controls each affected word by its incidences. With $\kappa=g^2$, $J=g^{-2}$ and $0< g\le1$, [`weak_coupling_simultaneous_freezing`](../lean/Digitization/MultiLinkForm.lean) gives the complex bound with $\sqrt{1+k}$ in place of the square root. The same file gives `ground_energy_linear_volume` for the real bottom.

For oriented cycles and nonnegative coefficients, [`physBottom_eq_coreBottom`](../lean/Digitization/GaugeGround.lean) equates the variational infima with and without gauge invariance on the real `SmoothCoreState` class. This class requires the directional derivative formula for every Lie algebra direction. Identifying its bottom with the larger witnessed class or the closed form requires a separate argument. The [periodic vacuum construction](../../proofs/physical-vacuum/PROOF.md) uses its own closed graph.

## Charged matter

[`ChargedMatter`](../lean/Digitization/ChargedMatter.lean) treats loop-free links with a fixed-length site variable in $SU(N)$. The kinetic coefficients are $\gamma/J$ at sites and $g^2$ at links. The two potential coefficients are $g^{-2}$ and $J$.

- `higgs_physCoreBottom_eq_coreBottom` equates the two real smooth-core infima for $g,\gamma,J>0$.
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

[`hard_wall_form_error`](../lean/Digitization/HardWall.lean) bounds the error of a supplied shifted-form projection using a product taper. `hard_wall_duhamel_error` propagates a projection estimate given bounded generators, group and intertwining data. `peter_weyl_dim_bound` bounds a sum of squared Weyl dimensions. `single_link_rank_lower_bound` requires a cap-retention inequality.

[`lieb_robinson_gronwall`](../lean/Digitization/LocalPrediction.lean) solves a graph integral inequality. `weak_duhamel_local_comparison` uses unit initial data and a contractive observable. It assumes the specified generator decomposition, interior error, boundary moment and localization estimates. For all real times the electric operators outside the larger region must commute with the evolved observable, and those in the boundary layer must commute with its local approximation. [`buffered_full_grid_taylor_agreement`](../lean/Digitization/BufferedEvolution.lean) takes a contraction between the two spaces and $f$ in the starting band. It derives agreement through order $m$ and an evolution error at most $`4\cdot2^{-m}\|f\|`$ from one-step band growth, intertwining, a band buffer of at least $m$ and $2e|t|\Lambda\le m$ with both generator norms bounded by $\Lambda$. `dyson_shell_support` controls products of banded insertions conjugated by shell-preserving exponentials.

## Matrix geometry

- [`almost_commuting_sun_approx`](../lean/Digitization/AlmostCommuting.lean) approximates $k$ special unitaries with pairwise Frobenius commutators at most $\delta\ge0$ by commuting special unitaries within $`(1+\pi/2)\,\mathrm{approxConst}(k,N)\sqrt\delta`$ for $N\ge1$. The constant depends on both parameters.
- [`GaugeCoordinates`](../lean/Digitization/GaugeCoordinates.lean) gives a measure-preserving chord transformation, a commutator bound given a word decomposition, an integration by parts identity for witnessed second derivatives, and simultaneous diagonalization of commuting special unitaries.
- [`boundary_ball_packing` and `sun_poly_restriction_dim_le`](../lean/Digitization/BoundaryPacking.lean) give a packing by products of open Frobenius balls of radius $0< g\le 1/8$ in $SU(N)^{b-1}$ for $N\ge2$ and a dimension bound for restrictions of complex entry polynomials of total degree at most $n$ for $N\ge1$. The latter uses the determinant relation. A packing alone gives no spectral rank bound.

## Verification and scope

Run `./scripts/verify.sh weak-coupling-digitization` from the repository root. The [statement checks](../lean/Digitization/StatementAudit.lean) include concrete instances and selected signatures. The [target registry](../../../scripts/targets.parquet) lists the exported roots.

The remaining steps include an unbounded Peter–Weyl realization, projector and localization estimates in that realization, preparation and readout of encoded states, and a circuit with proved costs. No full simulation, staggered fermion implementation, continuum convergence or mass-gap conclusion follows here.

Adam Betka directed the research. OpenAI ChatGPT (Grace) developed the [original research notes](https://github.com/adambetka2/solved-conjectures/tree/422453508193e46c68b99c41d89ed0d7a661c36d/yang-mills/quantum/docs). Their additional simulation and compression proposals remain separate from these Lean statements.
