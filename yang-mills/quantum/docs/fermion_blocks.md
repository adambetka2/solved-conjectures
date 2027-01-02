# Gauge-covariant fermion blocks

**Analytical intermediate results and a flat-fiber obstruction; not a full gauge–fermion elimination theorem.** These statements concern the spatial one-particle Wilson operator in the actual Hamiltonian. They do not prove a spectral separation of the coupled many-body QCD Hamiltonian.

## Uniform one-step high-mode estimate

Let $h(U)$ denote the Hermitian Wilson one-particle Hamiltonian on the three-dimensional lattice and $\gamma_0^2=1$ its spin mass matrix. With Wilson parameter $r_W>0$, the real part of $\gamma_0 h$ is the bare mass plus a positive multiple of $a^{-1}\sum_e T_e^*T_e$, where $T_e f=f_x-U_e f_y$; the symmetric Dirac derivative is anti-Hermitian after multiplication by $\gamma_0$. Treat each mass flavor separately. Partition into cubic $\ell$-site blocks, at compatible periods, and choose a breadth-first spanning tree in each block, rooted at a corner and using internal nearest-neighbor edges. Each vertex is at graph distance at most $3(\ell-1)$ from the root, so its unique tree path has length at most $3(\ell-1)$. Let $T_x(U)$ be the unitary tree transport from root to site. The map $v\mapsto \ell^{-3/2}T_xv$ defines an isometry to the block-constant transported modes, with projection $P(U)$ commuting with spin $\gamma_0$. Set $Q=1-P$.

If $Q\phi=\phi$, then the mean of $T_x^{-1}\phi_x$ in each block is zero. Comparing with its root value and summing the telescoping path differences,
$$
\|\phi\|^2\le C_\ell\sum_{e\ {\rm in\ block\ trees}}\|T_e\phi\|^2,\qquad C_\ell\le C\ell^4 .
$$
Indeed the zero-mean squared norm is at most the sum of squared deviations from any fixed vector, and in the root frame each path difference is a sum of unitarily transported edge differences. Cauchy–Schwarz costs at most $3(\ell-1)$ per path. Each edge occurs in at most $\ell^3$ endpoint sums, so one may take $C_\ell=3\ell^4$ for arbitrary unitary links.

The depth restriction matters for this tree estimate. With identity links, a single nearest-neighbor path through all $m=\ell^3$ sites and centered data $\phi_j=(j-(m+1)/2)v$ for a unit vector $v$ give squared norm $m(m^2-1)/12$ and tree energy $m-1$. Their ratio grows as $\ell^6$.

When the dimensionless bare mass $am\ge-c/(2C_\ell)$, it implies
$$
\operatorname{Re}(\gamma_0 QhQ)\ge \Delta I_Q,\qquad \Delta=c/(aC_\ell)>0 .
$$
Because $\gamma_0$ is unitary on $Q$, the Hermitian compressed operator $h_Q=QhQ$ has no spectrum in $(-\Delta,\Delta)$.

For energies $|e|\le\Delta/2$, the exact Feshbach complement in $P$ is
$$
S(e)=PhP-eP-PhQ(h_Q-e)^{-1}QhP,\quad
S'(e)=-P-PhQ(h_Q-e)^{-2}QhP\le -P.
$$
The eigenvalues of $S(e)$ are strictly decreasing as functions of $e$. At zeros the eigenspaces correspond exactly to the eigenspaces of $h$ via the graph vector
$$
(v,-(h_Q-e)^{-1}QhPv).
$$
Thus at most $\operatorname{rank}P$ eigenvalues of $h$, with multiplicity, lie in the stated band. Its metric on these graph vectors is $G(e)=P+PhQ(h_Q-e)^{-2}QhP$. Expanding the inverse,
$$
\|S(e)-S(0)+eG(0)\|\le
\frac{e^2\|PhQ\|^2}{\Delta^2(\Delta-|e|)}.
$$
For bounded dimensionless bare masses $\|h\|\le C/a$, so for fixed $\ell$ the right side is $C_\ell' a e^2$. The metric-dressed Ritz matrix $G(0)^{-1/2}S(0)G(0)^{-1/2}$ approximates each such eigenvalue with this residual bound. This is pointwise in $U$, not an elimination of dynamical gauge derivatives. At fixed block pitch the inverse and metric dressing are exponentially local in the block graph by weighted conjugation and analytic functional calculus.

There is also a gauge-equivariant filled-sea dressing of $h_Q$. Its negative spectral projector $R_-$ has the rank of the negative $\gamma_0$ projector $P_-$ in $Q$, by the accretive straight-line homotopy from $h_Q$ to $a^{-1}\gamma_0$. For any unit negative spectral vector $u$, $\langle u,h_Q u\rangle\le-\Delta$, whereas $\langle v,h_Qv\rangle\ge\Delta\|v\|^2$ for $v$ in the positive $\gamma_0$ subspace. Comparing expectations of $u$ and its positive component bounds the negative $\gamma_0$ norm below by $c\Delta/\|h_Q\|$. By equal rank, $\|R_- -P_-\|<1$ uniformly at fixed $\ell$. The direct rotation
$$
\big(R_-P_-+(1-R_-)(1-P_-)\big)\big(I-(R_- -P_-)^2\big)^{-1/2}
$$
is a smooth gauge-equivariant unitary onto the negative sea. The tree basis and a fixed block-mean complement give a reference determinant line transforming trivially for $SU(3)$, since the color representation has determinant one. With $E_Q(U)=\operatorname{Tr}(h_Q)_-$ denoting the sum of negative eigenvalues (not the positive negative-part operator), the second quantization satisfies $d\Gamma(h_Q)-E_Q(U)\ge\Delta N_{\rm exc}$ relative to this filled sea. The gauge electric derivatives of its dressing and the gauge-dependent sea energy must be retained. The off-diagonal $PhQ$ in the full one-particle Hamiltonian has order $1/a$ and is not assumed perturbatively small.

## First-order obstruction at physical block size

The preceding gap estimate uses the Wilson Laplacian: even an optimal block Poincaré constant $O(\ell^2)$ would only give $a/r^2$ for physical radius $r=a\ell$. Replacing it by a first-order Dirac gap for a spin-independent block-polynomial projection is not valid, even on a flat massless fiber.

Let $P_1$ be any finite-dimensional real smooth function space on $[0,r]$ containing constants. The span of constants and indefinite integrals of elements of $P_1$ has dimension $\dim P_1+1$. Choose a nonzero real $\phi$ in this span orthogonal to $P_1$. Then $\phi'\in P_1$ and
$$
0=\int_0^r\phi\,\phi'=\tfrac12(\phi(r)^2-\phi(0)^2).
$$
Repeat $\phi$, with alternating signs if necessary, across an even periodic number of blocks. The copies join continuously and belong to $H^1$, are orthogonal to the block-local projection, and their derivatives lie in its range. Tensor with constants in the other two spatial coordinates and a fixed spinor. The complement compression of the flat massless first-order Dirac operator has a nonzero exact zero mode. A block mean gives a piecewise-linear triangular example. For a fixed-degree polynomial space on a fine lattice, use its discrete orthogonal polynomial of degree one higher, of the corresponding endpoint parity; the centered first difference and second difference of the polynomial in the interior are lower-degree polynomials. Only $O(a/r)$ of the links in boundary layers have a mismatch of size $O(1/r)$ relative to the normalized scale. Projection decreases the norm, giving an approximate zero mode with residual $O(\sqrt{a/r}/r)$ in the massless flat Wilson fiber. This is an obstruction to a mass-independent uniform complementary first-order gap for such local projections, not to all gauge-covariant coarse spaces or to the full Dirac operator.

A route around it uses spin-dependent shifted subspaces (cf. [perfect staggered actions](https://arxiv.org/abs/hep-lat/9612007) and [multigrid for staggered fermions](https://arxiv.org/abs/1801.07823)). Whether a uniformly separated, smoothly dressed complement can be maintained on the actual rough gauge vacuum at fixed physical scales is unresolved. The controlled one-step result and this obstruction do not establish that physical theorem.

Adam Betka directed the research. OpenAI ChatGPT (Grace; exact model identifier unavailable) developed the analytical arguments.
