# Gram traces and the Wilson gap

**The strict finite Gram test is equivalent to the original strict thermal test at each coupling and box size.** Increasing the degree can resolve truncation error. It cannot establish vacuum dominance if the Wilson test fails. The weak-coupling bound remains open.

The results below are in `YMMassGap.GramTrace`. They extend [PR 33](https://github.com/adambetka2/solved-conjectures/pull/33) at e21914e7. They use no Hamiltonian comparison and no simulation.

## The finite test

For a compact second-countable space with a probability measure and measurable opens, take a continuous nonnegative kernel $K$ and continuous real features $F_i$ indexed by a finite set. Put
$$
A(x,y)=\sum_i F_i(x)F_i(y),\qquad
B_{ij}=\int F_i(x)F_j(x)\,d\mu(x).
$$
Write $Z_K(j)$ for the integral of the product of $K$ around a periodic chain of length $j$. For any $q>0$ with $qK\le A\le K$ pointwise, [trace_bounds](../lean/MassGap/QuantumRigidity/GramTrace.lean) gives, for every integer $j>0$,
$$
q^j Z_K(j)\le M(j)=\operatorname{tr}(B^j)=Z_A(j)\le Z_K(j).
$$
The equality follows by integrating consecutive feature products. The inequalities follow by multiplying the pointwise bounds around the chain. Operator norm convergence on its own would give no such control of the sum over excited states.

For positive partition functions set
$$
D_s(Z)=2\log Z(s)-\log Z(2s),\qquad U_s=D_s(M)-2s\log q.
$$
Applying the estimates at both times gives
$$
D_s(Z_K)\le U_s\le D_s(Z_K)-4s\log q.
$$
For Wilson transfer the exact defect is minus the logarithm of the purity of the transfer power divided by its trace. This quantity depends on the combined spectral weight of all excitations. A single bound on the first excited eigenvalue would still leave their multiplicities to control.

## The explicit SU(2) cutoff

[WilsonTrace](../lean/MassGap/QuantumRigidity/WilsonTrace.lean) uses the [gauge-averaged Taylor vectors](../lean/MassGap/QuantumRigidity/WilsonLocalTaylor.lean) multiplied by square roots of their weights. On a spatial $a\times b\times c$ torus with positive side lengths take
$$
n=3abc,\qquad \rho_d=\frac{(2\beta)^{d+1}}{(d+1)!},\qquad q_d=(1-\rho_d)^n.
$$
For every $\beta\ge0$, integer $s>0$ and real $u$, `wilson_strict_iff` gives
$$
D_s(Z_K)<u
\quad\Longleftrightarrow\quad
\exists d,\quad \rho_d<1\quad\text{and}\quad U_{s,d}<u.
$$
The reverse direction follows from the lower estimate. For the forward direction $q_d\to1$ and the strict margin eventually absorbs the error. At equality the limiting value need not be attained at a finite degree.

For $d+1\ge4e\beta$, `wilson_precision` gives
$$
0\le U_{s,d}-D_s(Z_K)\le8sn\,2^{-(d+1)}.
$$
In particular on spatial side $4s$ the error is at most $1536s^4 2^{-(d+1)}$. This controls the degree. The raw feature index still has $(\sum_{k=0}^d5^k)^n$ elements and its Gram entries still involve spatial field integrals.

For $s\ge3$ on side $4s$, the non-strict test $\rho_d<1$, $U_{s,d}\le1/10$ supplies the input to [defect_and_pressure_of_4corner_tenth](../lean/MassGap/ScaleAnomaly/ContinuumLogTwo.lean#L627). The theorem `wilson_pressure` yields a defect at $64s$ of at most $1/1000$ and pressure at $192s$ of at most $1/2000$. By [wilson_transferGap_of_defect](../lean/MassGap/VolumeGap/TransferOperator.lean), `wilson_gap` gives the physical transfer gap for every spatial side $N\ge192s$ at this coupling and every time spacing $a_{\rm time}>0$, with
$$
m=\frac{\log(125/98)}{64s\,a_{\rm time}}.
$$

## Compact groups and physical time

[CompactTrace](../lean/MassGap/QuantumRigidity/CompactTrace.lean) treats every continuous symmetric strictly positive kernel on a compact Hausdorff space with measurable opens and a probability measure. The theorem `squared_approximation` constructs, for every $0<q<1$, finitely many points $u_i$ and nonnegative weights $w_i$ with
$$
qK^2(x,y)\le \sum_i w_i^2 K(x,u_i)K(y,u_i)\le K^2(x,y),
\qquad K^2(x,y)=\int K(x,z)K(z,y)\,d\mu(z).
$$
For $q<r<1$, continuity and compactness give a neighborhood of each sample where $rK(x,u_i)K(y,u_i)$ lies between $qK(x,z)K(y,z)$ and $K(x,z)K(y,z)$ simultaneously for all $x,y$. Use a finite subcover and a subordinate partition of unity. The squared weights are $r$ times the integrals of the partition functions. There is no quantitative sample-count claim.

For a second-countable compact Hausdorff group with an inversion-invariant Borel probability measure positive on nonempty open sets and a [torus action](../lean/MassGap/Torus/Grid.lean), `box_strict_iff` specializes the strict equivalence to the squared kernel. [Torus.table](../lean/MassGap/Torus/Box.lean#L88) doubles all lengths. Its side $4t$ and times $t,2t$ therefore refer to actual side $8t$ and times $2t,4t$. For $t\ge3$, a strict certificate below $1/10$ gives pressure at $192t$ of at most $1/2000$ by `box_pressure`.

[GramDecay](../lean/Wightman/GramDecay.lean) uses the pinned external Wilson construction interface. Its `Window C L` requires arbitrarily large period indices $p$ and, for each such $p$, arbitrarily fine mesh indices $N$ admitting
$$
11\le t,\qquad 192t\le L\,\mathrm{den}(C,N),\qquad U_t<1/10
$$
at $\beta=C.\mathrm{beta}(N,p)$. The integer $L>0$ is fixed. The witness $t$, features, dimension and precision may depend on $p,N$. The theorem `window_iff` replaces the finite test by the exact strict thermal inequality with precisely the same quantifiers.

Given both `run.Realizes B` and this window for the same family, `physical_decay` yields one increasing refinement with the Wightman axioms, an excluded spectral interval and physical decay at $\log(1900/96)/(2L)$. The theorem `all_groups` requires these inputs for every simple group. The [full repository target](../statement/clay-statement/ClayProblem.lean#L24959) additionally requires a matched construction.

## What remains open

[Shen, Zhu and Zhu](https://arxiv.org/abs/2204.12737) establish exponential decay in a strong-coupling range. [Mihajlovic](https://arxiv.org/pdf/2611.11534#page=8) distinguishes fixed discarded sectors from collective control. [Shabir, Gunara and Faizal](https://arxiv.org/abs/2612.30552) give conditional continuum criteria. These references supply context only.

The missing estimate is a bound on the total excited trace at bounded physical time along the running coupling. To see the scale of the problem, write $R_s=\sum_{j>0}(\lambda_j/\lambda_0)^s$ for the excited weight relative to the vacuum in a fixed box. For a nonnegative transfer spectrum,
$$
D_s=2\log(1+R_s)-\log(1+R_{2s}).
$$
Thus $R_s\le 1/20$ would suffice, since $2\log(21/20)<1/10$. Conversely the [existing thermal estimate](../lean/MassGap/ScaleAnomaly/ContinuumLogTwo.lean#L670) bounds $\log(1+R_s)$ by $1/19$ under the one-box test. These are comparison thresholds. Neither estimates $R_s$ at weak coupling. A lower bound on the first excitation constrains each summand, while the number of contributing states can grow with the volume.

A possible next step is to bound the change in $R_s$ under spatial blocking, including the discarded representations and their coupling to retained states. [PR 34](https://github.com/adambetka2/solved-conjectures/pull/34) at f69117b8 gives $(m+2)^3\le32D^2$ for a normalized real plaquette state in a translation-stable orthonormal link frame of dimension $D$ with deficit at most $1/m$. Applying that result to the weighted Wilson features would require proving the link-frame hypotheses. The dimension inequality alone gives no upper bound on $R_s$.

## Checks

The 21 lattice theorem roots and 3 continuum theorem roots use only `propext`, `Classical.choice` and `Quot.sound`. The default and paranoid Lean kernels, con-leche and con-ron accepted both exports. The two verified closures contain 48,267 and 58,298 declarations respectively. The continuum check uses the repository's pinned external sources and compatibility patches.

```sh
lake build +MassGap.QuantumRigidity.WilsonTrace +MassGap.QuantumRigidity.CompactTrace
CHECK_SHIFT=gram ./scripts/openai_continuum.sh
```
