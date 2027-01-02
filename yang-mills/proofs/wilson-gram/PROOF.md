# Gram bounds for the SU(2) Wilson transfer

On a periodic spatial lattice of sides $a,b,c$, let $n=3abc$ and let $T$ be the [Wilson transfer](../../lean/MassGap/VolumeGap/TransferOperator.lean) with coupling $\beta\ge0$ and top eigenvalue $\lambda_0$. Write $P_d$ for orthogonal projection onto the degree-$`d`$ frame below.

**Theorem.** For $d+1\ge4e\beta$ and every finite real sum $f$ of eigenvectors with eigenvalues at least $\lambda_0 e^{-B}$,
```math
\|P_df\|^2\ge\left(1-(n2^{-d-1}e^B)^2\right)\|f\|^2.
```
([`physical_gram_degree_bound`](../../lean/MassGap/QuantumRigidity/WilsonLocalTaylor.lean#L638))

## Proof

**1. One link.** Replace $k(u,v)=\exp(\beta\langle u,v\rangle)$ on the unit quaternions by
```math
k_d(u,v)=e^{-\beta}\sum_{j=0}^d\frac{[\beta(1+\langle u,v\rangle)]^j}{j!},
\qquad \rho_d=\frac{(2\beta)^{d+1}}{(d+1)!}.
```
Taylor's remainder gives $(1-\rho_d)k\le k_d\le k$. The factorial bound gives $\rho_d\le2^{-(d+1)}$ in the stated range.

**2. The frame.** The factor $1+\langle u,v\rangle$ is the inner product of $(1,u)$ and $(1,v)$. Expand the powers and multiply over the links. Include the spatial half-weight on each side and average over vertex gauge transformations. The resulting kernel $A_d$ is a finite sum of products of gauge-invariant features. Their span defines $P_d$. For $\rho_d\le1$ the same operations preserve
```math
q_d K\le A_d\le K,\qquad q_d=(1-\rho_d)^n,
```
where $K$ is the kernel of $T$. (`kernel_sandwich`, `localKernel_expansion`)

**3. Projection.** The pointwise bound gives $`\|T-A_d\|\le(1-q_d)\lambda_0`$. For $f=\sum_i z_i e_i$, set $h=\sum_i(z_i/\lambda_i)e_i$. Then $Th=f$, $`\|h\|\le e^B\|f\|/\lambda_0`$ and $(1-P_d)A_d h=0$. Apply Pythagoras and $1-q_d\le n\rho_d$.

For frame vectors $W_i$, put $G_{ij}=\langle W_i,W_j\rangle$ and $r_i=\langle W_i,f\rangle$. The [real Gram projection](../../lean/MassGap/QuantumRigidity/RealGram.lean) uses $GHG=G$. The normal equations give $`\|P_df\|^2=r^\top H r`$ even for singular $G$.

## Trace bounds

For a compact second-countable space with a probability measure and measurable opens, take a continuous nonnegative kernel $K$ and continuous real features $F_i$ indexed by a finite set. Put
```math
A(x,y)=\sum_i F_i(x)F_i(y),\qquad
B_{ij}=\int F_i(x)F_j(x)\,d\mu(x).
```
Write $Z_K(j)$ for the integral of the product of $K$ around a periodic chain of length $j$. For any $q>0$ with $qK\le A\le K$ pointwise, [trace_bounds](../../lean/MassGap/QuantumRigidity/GramTrace.lean#L100) gives, for every integer $j>0$,
```math
q^j Z_K(j)\le M(j)=\mathop{\mathrm{tr}}(B^j)=Z_A(j)\le Z_K(j).
```
The equality follows by integrating consecutive feature products. The inequalities follow by multiplying the pointwise bounds around the chain. Operator norm convergence on its own would give no such control of the sum over excited states.

For positive partition functions set
```math
D_s(Z)=2\log Z(s)-\log Z(2s),\qquad U_s=D_s(M)-2s\log q.
```
Applying the estimates at both times gives
```math
D_s(Z_K)\le U_s\le D_s(Z_K)-4s\log q.
```
For the Wilson transfer, the defect is minus the logarithm of the purity of the normalized transfer power. It counts contributions from all excited states.

## The thermal test

[WilsonTrace](../../lean/MassGap/QuantumRigidity/WilsonTrace.lean) uses the [gauge-averaged Taylor vectors](../../lean/MassGap/QuantumRigidity/WilsonLocalTaylor.lean) multiplied by square roots of their weights. For every $\beta\ge0$, integer $s>0$ and real $u$, `wilson_strict_iff` gives
```math
D_s(Z_K)< u
\quad\Longleftrightarrow\quad
\exists d,\quad \rho_d<1\quad\text{and}\quad U_{s,d}< u.
```
The reverse direction follows from the lower estimate. For the forward direction $q_d\to1$ and the strict margin eventually absorbs the error. At equality the limiting value need not be attained at a finite degree.

For $d+1\ge4e\beta$, `wilson_precision` gives
```math
0\le U_{s,d}-D_s(Z_K)\le8sn\,2^{-(d+1)}.
```
In particular on spatial side $4s$ the error is at most $1536s^4 2^{-(d+1)}$. This controls the degree. The raw feature index still has $(\sum_{k=0}^d5^k)^n$ elements and its Gram entries still involve spatial field integrals.

For $s\ge3$ on side $4s$, the non-strict test $\rho_d<1$, $U_{s,d}\le1/10$ supplies the input to [defect_and_pressure_of_4corner_tenth](../../lean/MassGap/ScaleAnomaly/ContinuumLogTwo.lean#L627). The theorem `wilson_pressure` yields a defect at $64s$ of at most $1/1000$ and pressure at $192s$ of at most $1/2000$. By [wilson_transferGap_of_defect](../../lean/MassGap/VolumeGap/TransferOperator.lean#L1868), `wilson_gap` gives the physical transfer gap for every spatial side $N\ge192s$ at this coupling and every time spacing $a_{\rm time}>0$, with
```math
m=\frac{\log(125/98)}{64s\,a_{\rm time}}.
```

## Compact groups

[CompactTrace](../../lean/MassGap/QuantumRigidity/CompactTrace.lean) treats every continuous symmetric strictly positive kernel on a compact Hausdorff space with measurable opens and a probability measure. The theorem `squared_approximation` constructs, for every $0< q<1$, finitely many points $u_i$ and nonnegative weights $w_i$ with
```math
qK^2(x,y)\le \sum_i w_i^2 K(x,u_i)K(y,u_i)\le K^2(x,y),
\qquad K^2(x,y)=\int K(x,z)K(z,y)\,d\mu(z).
```
For $q< r<1$, continuity and compactness give a neighborhood of each sample where $rK(x,u_i)K(y,u_i)$ lies between $qK(x,z)K(y,z)$ and $K(x,z)K(y,z)$ simultaneously for all $x,y$. Use a finite subcover and a subordinate partition of unity. The squared weights are $r$ times the integrals of the partition functions. There is no quantitative sample-count claim.

For a second-countable compact Hausdorff group with an inversion-invariant Borel probability measure positive on nonempty open sets and a [torus action](../../lean/MassGap/Torus/Grid.lean), `box_strict_iff` specializes the strict equivalence to the squared kernel. [Torus.table](../../lean/MassGap/Torus/Box.lean#L88) doubles all lengths. Its side $4t$ and times $t,2t$ therefore refer to actual side $8t$ and times $2t,4t$. For $t\ge3$, a strict certificate below $1/10$ gives pressure at $192t$ of at most $1/2000$ by `box_pressure`.

## Limits

[GramDecay](../../lean/Wightman/GramDecay.lean) uses the pinned external Wilson construction interface. Its `Window C L` requires arbitrarily large period indices $p$ and, for each such $p$, arbitrarily fine mesh indices $N$ admitting
```math
11\le t,\qquad 192t\le L\,\mathrm{den}(C,N),\qquad U_t<1/10
```
at $\beta=C.\mathrm{beta}(N,p)$. The integer $L>0$ is fixed. The witness $t$, features, dimension and precision may depend on $p,N$. The theorem `window_iff` replaces the finite test by the exact strict thermal inequality with precisely the same quantifiers.

Given both `run.Realizes B` and this window for the same family, `physical_decay` yields one increasing refinement with the Wightman axioms, an excluded spectral interval and physical decay at $\log(1900/96)/(2L)$. The theorem `all_groups` requires these inputs for every simple group. The [full repository target](../../statement/clay-statement/ClayProblem.lean#L24959) additionally requires a matched construction.

The strict test gives no bound on the excited trace along the running coupling. Check the continuum implication with `CHECK_SHIFT=gram ./scripts/openai_continuum.sh`.
