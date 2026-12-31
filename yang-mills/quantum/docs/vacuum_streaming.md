# Original-link vacuum streaming

**Analytical result; not Lean-verified.** This is a fixed-fidelity obstruction in the original link tensor product, including streaming state preparation. It does not obstruct nonlocal encodings of gauge-invariant observations.

## Statement

Let $G$ be a fixed compact connected Lie group of dimension $k>0$, with a faithful unitary representation $\rho$ of dimension $n_\rho$ and a fixed bi-invariant metric. On a periodic cubic spatial lattice of side $n\ge4$ and dimension $d\ge2$, use normalized product Haar measure and the compact Hamiltonian
$$
H=g^2\sum_e C_e+g^{-2}\sum_p v(U_p),\qquad v(U)=1-\operatorname{Re}\operatorname{tr}\rho(U)/n_\rho.
$$
Let $\Omega$ be its normalized vacuum. A sequential generator emits original-link registers in any prescribed order, cannot act on emitted registers, and has total persistent memory dimension $D$ at the cut after half of the links. It has no additional entangled resource or bypass. If the squared fidelity with $\Omega$ is at least $63/64$, then for sufficiently small $g$
$$
\log_2 D\ge c_d n^{d-1}\bigl(k\log_2(1/g)-C_{G,d}\bigr)-1.
$$
It suffices that the target be a physical pure state with $\sup_p\langle v(U_p)\rangle\le Cg^2$; hence the argument also applies with dynamical fermions under the energy estimate in [QCD capacity](qcd_capacity.md), including interleaved fermion registers.

## Magnetic input and Haar marginals

Smooth normalized link packets in an exponential coordinate ball of radius $g$ have kinetic energy $O(g^{-2})$ per link and plaquette deficit $O(g^2)$ by telescoping the product of four unitary matrices. Their product in the unrestricted Hilbert space gives ground energy at most $C n^d$. The compact heat kernel is strictly positive, so adding a bounded continuous real potential gives a unique positive normalized ground state by the positivity-improving semigroup and compact resolvent. Gauge transformations and translations preserve it. Nonnegativity of the electric and magnetic terms yields the stated plaquette bound for every orientation.

For any forest $S$ of links, the configuration marginal on $S$ is product Haar. Indeed, independent gauge transformations at its vertices act transitively on the edge values, by solving for each tree from a root. Averaging this action over product Haar sends every point to product Haar. Gauge invariance of the configuration marginal therefore gives the assertion. This argument also applies to the norm-squared gauge marginal of a Fock-valued gauge-invariant vector.

## Schmidt number across a mixed cut

Split the links into $A,B$. Suppose $s$ vertex-disjoint elementary plaquettes are mixed, in the sense that they use links on both sides. Let $S$ consist of their $A$-links. Each proper subset of a square is a forest, and the vertex-disjoint union is a forest. Write $x,y$ for the $A,B$ configurations. The event
$$
\mathcal E(x,y)=\left\{\sum_{p\ \mathrm{selected}}v(U_p(x,y))\le4Csg^2\right\}
$$
has vacuum probability at least $3/4$. For each fixed $y$, the selected plaquette products under product Haar on $S$ are independent Haar variables, by integrating one free factor from each square. Exponential Markov gives
$$
\Pr_{\mathrm{Haar},S}(\mathcal E(\cdot,y))\le
\left(e^{4C}\int_G e^{-v(u)/g^2}\,du\right)^s
\le(C' g^k)^s .
$$
The last step follows from the positive quadratic expansion of $v$ at identity (faithfulness of $d\rho$), smooth Haar density there and a positive minimum away from identity.

Let $\phi$ be any normalized output of Schmidt rank at most $D$, with $B$-support projector $R$. On measuring the $A$ configuration, the conditional $B$ vector belongs to $\operatorname{ran}R$ almost surely. For the multiplication projector $M_x$ of $\mathcal E(x,\cdot)$ its conditional success probability is bounded by $\min(1,\operatorname{Tr}RM_x)$. This depends only on $x_S$; summing over an orthonormal basis of $\operatorname{ran}R$ and applying Tonelli shows that its Haar integral is at most $D(C'g^k)^s$. If fermion registers are included on either side, $M_x$ is tensored with identity there; the same argument applies.

Squared fidelity $63/64$ implies trace distance at most $1/8$, so the probability of $\mathcal E$ for $\phi$ is at least $3/4-1/8$, and its $S$-marginal differs from Haar by total variation at most $1/8$. Thus
$$
D\ge \tfrac12(C'g^k)^{-s}.
$$
Mixed outputs of Schmidt number at most $D$ satisfy the same fidelity bound by linearity of the overlap with a fixed pure target. The argument extends to trace limits of such outputs by continuity. It estimates Schmidt rank at fixed global fidelity, not von Neumann entropy.

## Balanced cuts

Use a reference graph whose vertices are positive oriented links $(x,i)$. Join all orientations at a site and join each orientation to its nearest-neighbor translates in every spatial direction. At a balanced cut either some orientation layer has between $n^d/4$ and $3n^d/4$ of its vertices in $A$, or two layers have respectively more than $3n^d/4$ and fewer than $n^d/4$ (rounding does not affect a constant). In the second case there are at least $n^d/2$ onsite cut pairs. In the first case use coordinate-order torus paths with positive modular increments between ordered pairs of opposite colors. Each edge belongs to at most $n^{d+1}$ such paths: for an edge in direction $j$, the target earlier coordinates and source later coordinates are fixed, leaving $n^{d-1}n^2$ choices. There are at least $3n^{2d}/16$ ordered opposite-color pairs, so the cut has at least $c n^{d-1}$ reference edges.

The actual graph joins two links sharing an elementary plaquette. Onsite pairs and perpendicular translates are actual adjacencies. A parallel translate of link $i$ is routed through $(x,j),(x+e_i,j),(x+e_i,i)$ for any specified $j\ne i$. The route length and congestion are bounded in $d$, by translation equivariance and the finite set of directions. Therefore the actual graph has at least $c_d n^{d-1}$ crossing edges. Each plaquette accounts for at most six such pairs; each plaquette intersects only boundedly many others at vertices. Greedy selection yields $s\ge c'_d n^{d-1}$ vertex-disjoint mixed plaquettes.

At the halfway cut the emitted registers and persistent memory have Schmidt number at most $D$. Later channels on memory, with no access to emitted registers, cannot increase it across this cut. The preceding rank estimate proves the theorem. With $a=L/n$ and $g^2\asymp1/\log(1/a)$, the bound in three spatial dimensions is $\Omega(a^{-2}\log\log(1/a))$ qubits. This is a statement on that specified trajectory, not its continuum construction.

## Fixed cubical marginal (additional estimate)

If the joint local magnetic exponential estimate in [PR #50](https://github.com/adambetka2/solved-conjectures/pull/50) is available for a physical spectral window, a sharper bound holds for a fixed cubical region $A$. Let $b$ be its number of boundary vertices and select a tree of $b-1$ boundary edges. For each such edge choose a distinct outward plaquette with exactly that edge in $A$. Write $u$ for the tree values, $x$ for remaining $A$-links, and $y$ for exterior links. Set $B(u,y)=g^{-2}\sum v(U_p)$ over the selected plaquettes and
$$
F(u,x)=\int e^{\eta B(u,y)}|\psi(u,x,y)|^2\,dy.
$$
The joint estimate bounds $\int F\le C_E e^{C(b-1)}$; gauge invariance gives $\int F(u,x)\,dx=\int F$ for every $u$ (almost everywhere). Each plaquette product has one tree edge and three outside edges. The triangle inequality gives $B(u,y)+B(u',y)\ge c g^{-2}\sum_e\|\rho(u_e)-\rho(u'_e)\|^2$. Weighted Cauchy–Schwarz bounds the marginal kernel by $\sqrt{F(u,x)F(u',x')}\exp(-c\eta g^{-2}\sum_e\|\rho(u_e)-\rho(u'_e)\|^2)$. Fiberwise Cauchy–Schwarz and the Schur test give
$$
\|\rho_A\|_\infty\le C_E e^{C(b-1)}(C_1g^k)^{b-1}.
$$
Any register capturing probability $1-\epsilon$ therefore has dimension at least $(1-\epsilon)/\|\rho_A\|_\infty$. At fixed geometry this is the boundary exponent of the boundary-compatible encoding in [weak-coupling digitization](weak_coupling_digitization.md), now as a lower bound for each actual window vector rather than an inclusive requirement over a broad energy window. The exponential input is paper-level and separate from the unconditional streaming argument.

## Related work

Gauge-edge entanglement and sequential generation are established topics. The contribution asserted here is the simultaneous mixed-square forest argument and its fidelity bound, not a new equivalence between matrix-product states and sequential generators. See [Donnelly (2012)](https://arxiv.org/abs/1109.0036), [Radičević (2016)](https://arxiv.org/abs/1509.08478) for weak-coupling perturbative entanglement, and [Schön et al. (2005)](https://arxiv.org/abs/quant-ph/0501096). The recent [SU(2) tensor-network study](https://arxiv.org/abs/2612.04479) discusses area scaling for dressed-site truncations; the theorem here concerns original links and a specified global fidelity. No publication priority or Lean verification is asserted.

Adam Betka directed the research. OpenAI ChatGPT (Grace; exact model identifier unavailable) developed the analytical arguments.
