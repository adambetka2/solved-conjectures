# Physical gauge-field capacity in two spatial dimensions

**Paper-level analytical derivation, independently reviewed on paper; not Lean-verified.** The law concerns the actual compact pure-gauge Kogut–Susskind Hamiltonian, not a free approximation. The compatible-grid same-bare trace-ratio and conditional entropy proof components are recorded in [Physical shell](physical_shell.md). The source is [Tong's thermal spatial-discretization work](https://hexagonmath.org/2612.06184v1) and [subsequent spatial blocking work](https://hexagonmath.org/2612.12554v1); the uniform-grid extension uses the scalar saddle and actual group-general chart. The independent 3+1-dimensional directions do not assume these inputs. No continuum construction or formal verification is asserted.

## Statement

Fix physical side $L$, positive physical coupling $G$, and a compatible family of finer spatial lattices. Let $A_a=H_a-E_0(a)$ on the gauge-invariant Hilbert space of the square torus. For sufficiently large physical $E$ and $a\le\eta(L^2/E)^{1/3}$ on compatible uniform periodic grids (spatial counts $32m^j$, fixed sufficiently large dyadic grouping $m$, tested periods divisible by 32), the paper-level statement is
$$
c(LE)^{2/3}\le\log\operatorname{rank}{\bf1}_{[0,E]}(A_a)
\le C(LE)^{2/3}
$$
for sufficiently large $E$ and sufficiently fine $a$ relative to $E$, with constants depending on the fixed group and physical parameters. No mass gap is assumed. The argument treats each fixed $SU(N)$, not a claim uniform in $N$, changing physical volume, or dynamical matter.

## Terminal entropy and subtraction of the vacuum

An elementary ingredient is an exact Haar-coordinate count in three Euclidean dimensions. Let $v$ be the number of vertices of a rectangular periodic lattice, all periods at least two, and $k=\dim G_{\rm gauge}$. For a trial action $S$ satisfying $cW/t\le S\le CW/t$ on a regular curvature cap that contains fields of chord size $C\sqrt t$, write $I_t=\int_{\rm cap}e^{-S}$. Then
$$
e^{-Cv}t^{k(v+1/2)}\le I_t\le e^{Cv}t^{k(v-1)} .
$$
Indeed maximal-tree coordinates leave $2v+1$ Haar links: restrict them to a ball of radius $c\sqrt t$ for the lower bound. For the upper, the triangular integrations described in [QCD capacity](qcd_capacity.md) select $2v-2$ plaquettes on a three-dimensional torus. Integrate each selected factor $e^{-c v(U_p)/t}$ against its free link after the previous factors have integrated out. Each yields $O(t^{k/2})$. Faithful compact group charts give the quadratic-volume estimate. The three exceptional link coordinates contribute only a fixed logarithmic defect.

At temporal period $\beta$ and $2\beta$ with the same terminal mesh, the vertex counts are $v,2v$. Thus the extensive $|\log t|$ term cancels:
$$
2\log I_t(\beta)-\log I_t(2\beta)\le C v+(5k/2)|\log t|.
$$
To turn this into a physical heat trace estimate one needs the **same bare action** and common extensive scalar from all fine scales.

### Short-period comparison

Let $b\asymp\beta$ be a terminal dyadic scale, with a large fixed number $T_0$ of temporal cells at that scale. Write $n_\beta(u)=L^2\beta/(c u^3)$ for the number of cells at an intermediate scale $u$. The same-bare shell estimate is
$$
\log Z_a(\beta)=C_\beta(a,b)+\log I_{Gb}(\beta)+O(n_\beta(b)),\qquad C_{2\beta}(a,b)=2C_\beta(a,b).
$$
The usual local Taylor radius grows as $\log(1/(Gu))$, and need not fit the short temporal period near the stop. This prevents a direct appeal to the fixed-temperature convergence statement.

The remedy is to repeat the classical constrained stationary field and its multiplier on a larger torus until the Taylor box fits. The block constraint has finite stencil on the cover. For a repeated field, the gradient per fine site repeats because the variation of the total action along repeated variations is multiplied by the number of periods. The adjoint constraint derivative has the same covariance. By uniqueness on the regular chart, the repeated stationary pair equals the minimizer and multiplier on the larger torus. The classical density per period is identical there; the Taylor comparison can then be divided by the replication multiplicity. There is no $t^{-1}$ winding error at classical order zero. The flat classical minimum at identity is zero.

The higher loop terms have nonnegative powers of $Gu$, and their rooted full-value exterior comparison gives $O(e^{-\nu\beta/(cu)})$ per root when comparing with the larger torus. The dimensional factors and infinite-cover flat scalars are common and extensive. The resulting error budget is
$$
X_\beta(b)\le C\sum_{u\le b}n_\beta(u)\left((Gu)^5+e^{-\nu\beta/(cu)}\right)
\le C'n_\beta(b).
$$
For the last inequality write $u=b2^{-j}$ and use convergence of the geometric and exponential sums. At short aspect ratio the fixed-ratio Hessian, reflection tiles and terminal regular integral are uniform on the compatible periods. The first-failure recurrence, normal-window comparison and finite-degree tensor induction in [Physical shell](physical_shell.md) give the needed uniform history removal and common scalar normalization. This does not compare different bare actions or arbitrary nonuniform meshes.

With this same-bare comparison, $Z_a(\beta)=\operatorname{Tr}e^{-\beta H_a}$ and $Z_{\rm rel}(\beta)=\operatorname{Tr}e^{-\beta A_a}$ satisfy
$$
Z_{\rm rel}(\beta)\le \frac{Z_{\rm rel}(\beta)^2}{Z_{\rm rel}(2\beta)}
=\frac{Z_a(\beta)^2}{Z_a(2\beta)},\qquad
\log Z_{\rm rel}(\beta)\le C(L/\beta)^2 .
$$
The first inequality uses monotonicity on the nonnegative spectrum. Then $N_a(E)\le e^{\beta E}Z_{\rm rel}(\beta)$; optimizing at $\beta\asymp(L^2/E)^{1/3}$ gives the upper target.

## Measurement entropy lower bound

The lower direction is a separate deduction from spatial-only block estimates. The new useful local step is removal of the connector derivative by gauge covariance.

For fixed integer block factor $l$, define tent weights $w_\eta=\prod_j(l-|\eta_j|)_+/l^2$, with block paths $P_{e,\eta}=A_{x,\eta}M_{e,\eta}A_{y,\eta}^{-1}$, middle segments of length $l$ and matched endpoint connectors. On the good curvature chart project their weighted average equivariantly to the group using a tubular neighborhood, and make the map globally smooth and group-valued by interpolating to the straight path before leaving that chart. This agrees with the raw block map on regular inputs. Write a left-trivialized link variation as $\xi_e$. The derivative on plaquette chord cap $\delta$ is
$$
\xi'_e=(\zeta_x-\operatorname{Ad}(Q_e)\zeta_y)+T_e\xi+E_e\xi,
\quad\zeta_x=\sum_\eta w_\eta\xi_{A_{x,\eta}} .
$$
The parenthesized term is exactly an infinitesimal gauge transformation. Here $T_e\xi=\sum_\eta w_\eta\operatorname{Ad}(A_{x,\eta})\xi_{M_{e,\eta}}$; each error row and column has absolute block sum at most $C_l\delta$, by the smooth projection derivative and path-word differences on the small curvature chart. In two spatial dimensions the occurrence weights of the middle segments have row sum $l$ and column sum $1/l$: shifted longitudinal segments partition a line and transverse tent translates sum to $1/l$. Adjoint transports are isometric. Schur's test and exact annihilation of the gauge term by a gauge-invariant covector give
$$
\|\nabla(F\circ Q)\|_2\le(1+C_l\delta)\|\nabla F\|_2 .
$$
The same calculation has factor $l^{1-d/2}$ in spatial dimension $d$, but does not control irregular histories in three spatial dimensions.

At final retained spatial scale $r$, choose $M\asymp(L/r)^2$ separated faces and define $B_i={\bf1}_{\cos(\|\rho(U_{p_i})-I\|/\sqrt r)\ge0}$. Smooth the sign using a fixed transition interval and sine–cosine Kraus pair $f_{i,0},f_{i,1}$ with squares summing to one. The final gradient squared is $O(1/r)$. The spatial history estimate is that the probability of first failure at fine scale $u\le r$ in the fixed-temperature thermal law is at most $C u^{-3}e^{-c u^{-\xi}}$, $\xi>0$, on the regular caps with $\delta_u=O(u^{0.49})$. On a regular history the derivative product is bounded by $\prod_{u\le r}(1+C_l\delta_u)$; after first failure the global smooth map gives at most a fixed power of $r/u$. Transfer to the actual vacuum slice by the density domination $\Omega(U)^2\le Z_{\rm rel}(T)\,p_{T}(U)$ at a fixed positive temperature $T^{-1}$. The uniform fixed-$T$ heat trace upper and the failure sum then give $O(1/r)$ expected gradient cost per bit, independently of the fine mesh.

### Conditional entropy

The entropy argument requires the regular shell conditional chart of the spatial blocking work. In each chosen separated parent cell choose a spatial child face avoiding the reserved stars, so at least one of its non-forest edges is an unreserved free Lie vector $y_i$. Hold every other free vector fixed. Each bit then depends on its own $y_i$ only (as a function, not an assertion of probabilistic independence).

On the good conditional cube the potential $E_B(y)/r$ has uniform positive Hessian and exponentially decaying upper Hessian rows, and its minimum is $O(r^{0.49})$ in the local coordinates. Restrict unselected coordinates to a radius $d_0=C r^{0.49}$ about this minimum, selected coordinates to a radius $K d_0$, and choose separated cells at distance $D$. The gradient at the center of the $i$th conditional potential is at most $C d_0+C e^{-\nu D}K d_0$. Taking $K$ large, then $D$ large, makes this at most one quarter of the strong-convexity slope at the selected ball boundary. The conditional minimum is interior by a fixed fraction of its radius. Its conditional density, in rescaled coordinates $u=(y_i-y_{i,\min})/\sqrt r$, is bounded above and below by constant Gaussian multiples, by the Hessian inequalities and a margin much larger than $\sqrt r$. This is a local conditional comparison, not a Gaussian substitute for the vacuum.

Because the face excludes reserved edges its product is a single exponential (or inverse) between fixed unitary factors. In its regular logarithm chart the bit's radial argument on bounded $u$-balls has form $\|p+Ou\|+o(1)$, with $O$ orthogonal and $p$ unrestricted. Gaussian-comparable densities give both signs of $\cos\|p+Ou\|$ uniformly positive probability: choose a bounded displacement into a fixed-radius subball of either half-period along a radial direction. The probability of a transition band tends to zero uniformly in $p$ as the band shrinks. For bounded $p$ this follows by compactness, since sphere boundaries have zero measure; for unbounded $p$, pass to a subsequence of directions and phases modulo $2\pi$, on which the radial difference converges uniformly on bounded $u$-balls to a linear projection. The limiting boundary hyperplanes have zero measure. Gaussian tails control the complement of the bounded balls.

Thus on a good product event with probability $1-o(1)$, each conditional bit probability given all the other coordinates is at most $1-c_0$, and each transition probability can be made small. Iterated conditioning bounds the probability of any bit string by $C(1-c_0)^M$. Passing from the shell law to the exact thermal history requires the regular-history conditional density comparison, including the normalization of the marginal for the parent field. Vacuum domination on the time-zero slice then transfers this *good-event* string bound, and hence entropy at least $cM$, to the actual ground state. Only vanishing, not exponentially small in $M$, failure mass is needed. The actual group-general conditional normalization and safe-map agreement are detailed in [Physical shell](physical_shell.md).

### Energy and rank

The resulting postmeasurement ensemble of $\prod_i f_{i,o_i}\Omega$ has energy at most $CM/r$ by the exact scalar ground-state identity proved in [QCD capacity](qcd_capacity.md) (here the electric coefficient is a fixed physical multiple of $G$). It has outcome/bit mutual information at least $cM$, so its entropy is at least $cM$ by Holevo. The Gibbs variational principle gives $\log Z_{\rm rel}(\theta r)\ge c'M$ for a sufficiently small fixed $\theta>0$. By the upper relative trace bound at $\theta r/2$, the contribution from energies above $\Lambda=C'M/r$ is at most $e^{-\theta r\Lambda/2}Z_{\rm rel}(\theta r/2)$ and is exponentially small for large $C'$. Thus $N_a(\Lambda)\ge \tfrac12\exp(c'M)$. Select geometrically spaced $r\asymp (L^2/E)^{1/3}$ within the resolved compatible window, giving the matching lower target $(LE)^{2/3}$.

## Group extension and information consequence

For each fixed $SU(N)$ the matrix chart, Haar coarea, color-independent linear Maxwell lift and invariant linear-jet cancellation replace the quaternion-specific parts of the source. See [Physical shell](physical_shell.md). The arbitrary compact-group extension beyond this scope is not asserted.

Combining the two counting estimates, [coherent capacity](coherent_capacity.md) gives the corresponding matching information-level storage law
$$
q_*(E,\epsilon)=\Theta((LE/\epsilon^2)^{2/3})
$$
for sufficiently large $E/\epsilon^2$ and sufficiently fine cutoffs, including reference entanglement. This is $ \Theta(\epsilon^{-4/3}) $ at fixed positive $E,L$, not an efficient state-preparation or gate-complexity theorem. The spectral and operational arguments remain paper-level; no Lean verification, efficient end-to-end preparation, or continuum existence follows.

Adam Betka directed the research. OpenAI ChatGPT (Grace; exact model identifier unavailable) developed the analytical arguments.
