# Adaptive gauge compression

**Status.** Partial Lean formalization verified under [`Digitization`](../lean/Digitization.lean) and type-locked in [`StatementAudit.lean`](../lean/Digitization/StatementAudit.lean) (target `weak-coupling-digitization`, 26 theorem roots for this note). See [Lean formalization and scope](#lean-formalization-and-scope) below for the exact theorem list, scope breakdown, and unformalized geometric/PDE bridges. The model, spectral window and time convention are those of [weak-coupling digitization](weak_coupling_digitization.md). This note concerns memory of embedded form-Galerkin spaces, not a gate implementation of those spaces. The gate theorem in the companion note uses independent link registers.

## 1. Fixed geometry and topology

For a fixed connected finite contractible cubical spatial region with full gauge invariance at every vertex, the whole genuine energy window and its bounded-time dynamics admit an embedded finite-dimensional form space whose dimension is bounded independently of $g$ at fixed window, time and error. The same proof on a fixed three-dimensional periodic cube gives the upper rank
$$
 D_g\leq C_{N,\Gamma,E,T,\epsilon}\,g^{-3(d+r)/2},
 \qquad d=N^2-1,\quad r=N-1.
$$
For sufficiently broad fixed excitation windows, the periodic rank needed for uniform embedded norm retention is at least $c_{N,\Gamma,E}g^{-d}$. For $SU(3)$ these exponents are $15$ and $8$, respectively. This is not a matching periodic rank theorem. In particular it is not a claim that arbitrary measurements or the entire physical space can be encoded in constant memory.

### 1.1 Gauge coordinates and energy estimates

Use a spanning tree rooted at a vertex. The tree-path holonomies $h_v$ and the root-based chord holonomies $x_i$ form global smooth coordinates on the original link product. Haar measure factors: recursive translations replace the tree links by independent tree-path holonomies, and conditional translations replace each remaining link by its chord. Full interior gauge invariance removes the tree variables; the residual root action is simultaneous conjugation of the chord variables.

On a contractible box each fundamental chord loop is a finite product of conjugates of actual plaquette loops or inverses. On a periodic cube choose three root-based chords $q_1,q_2,q_3$ representing the winding generators. The fundamental group is $\mathbb Z^3$; every other chord $x_i$ differs from a word $W_i(q)$ by a product of conjugates of true plaquette relators, and each $[q_i,q_j]$ is such a product. In the Haar-preserving equivariant coordinates $y_i=x_i W_i(q)^{-1}$,
$$
 \sum_i\|y_i-I\|_F^2\leq C_\Gamma V,\qquad
 \max_{i,j}\|q_iq_j-q_jq_i\|_F\leq C_\Gamma\sqrt V ,
 \qquad V=\sum_p V_p.
$$
These estimates use telescoping products of unitary matrices, not a parametrization of the singular flat-connection quotient.

Write $w=\sqrt V/g$. For a unit vector in the genuine window, the absolute energy is bounded at fixed geometry by $E_0+E\leq C_\Gamma+E$, using the identity-cap product trial. Exact integration by parts on the product group gives
$$
 \|H_g u\|^2=\|g^2K u\|^2+\|w^2u\|^2+
       2\int w^2 |g\nabla u|^2+\int (KV)|u|^2.
$$
Here $K=-\Delta$ with the positive sign convention, and $KV$ is a bounded function. The product Bochner identity (nonnegative Ricci curvature for the compact bi-invariant metrics) bounds $g^2\operatorname{Hess}u$ in $L^2$. The kinetic form controls $g\nabla u$. Also $|\nabla V|^2\leq CV$ by the trace identity and bounded incidence. Thus $w$ is uniformly Lipschitz for the metric scaled by $g^{-2}$, and the scaled $H^2$, $w$-weighted first derivative and $w^2u$ norms are uniformly bounded. All of these estimates transfer through the fixed smooth Haar coordinate changes.

Choose a smooth cutoff $\chi=\zeta(V/(R^2g^2))$, equal to one for $w\leq R$ and zero for $w\geq2R$. On the complement, the estimates above bound the $L^2$ norm, scaled first derivative and $w$-weighted norm of $(1-\chi)u$ by $C/R$ in total. The cutoff derivatives obey $|g\nabla\chi|\leq C/R$ and $|g^2\operatorname{Hess}\chi|\leq C/R^2$ at fixed geometry, so $\chi u$ has the required scaled second derivative and weighted first derivative bounds. On its support the contractible chord variables have size $O(Rg)$ about identity.

### 1.2 Periodic orbit coverings

For the three winding holonomies, almost-commuting unitary triples in fixed dimension admit commuting approximants at distance $O(\sqrt\delta)$ if their commutators have norm at most $\delta$. One elementary fixed-dimension proof diagonalizes the first unitary and clusters its eigenvalues by joining chordal distances at most $\sqrt\delta$. Distinct clusters have separation at least $\sqrt\delta$, so the off-diagonal blocks of the other matrices are $O(\sqrt\delta)$. Polar correction of their diagonal blocks costs $O(\delta)$, because the loss of unitarity is quadratic in the off-diagonal blocks. The induced within-block commutators are $O(\delta)$ as well. Induction on the tuple, replacing the clustered first matrix by a scalar in each block, gives commuting approximants with the stated error; central scalar determinant corrections preserve commutativity and the bound. The constants here depend on $N$ and the fixed tuple length. This is a fixed-dimensional commuting approximation argument, not a new dimension-independent matrix theorem.

Apply it with $\delta=O(Rg)$. Each simultaneous-conjugation orbit has a representative in an $O(\sqrt g)$ tube around a fixed maximal torus cubed, and contractible chords have size $O(g)$. Cover the torus cubed on scale $\sqrt g$ (at most $C g^{-3r/2}$ points), then cover each ambient ball of radius $O(\sqrt g)$ in the three winding coordinates at scale $gh$ (at most $C_hg^{-3d/2}$ points). The contractible chord caps of radius $O(g)$ each cost only a fixed number of scaled-mesh $h$ balls. Thus the active quotient can be covered with at most $C_hg^{-3(d+r)/2}$ balls in the scaled metric. In a contractible region the corresponding count is bounded in $g$.

Here is a way to turn the quotient cover into a form approximation without needing smooth quotient charts near singular orbits. On the ambient compact product with scaled metric, choose a maximal $h/2$-separated collection of orbit classes in the active set. Orbit balls have bounded multiplicity at this scale: if several orbit centers lie within scaled distance $Ch$ of the same orbit, move each to a point within distance $Ch$ of a common representative. Their mutual distances are at least $h/2$, and the product manifold has uniformly bounded local doubling constants. For a center $x_j$ let $m_j(h)$ be the Haar orbit probability of the ambient radius-$h$ ball. Covering a radius-$Ch$ portion of an orbit with a bounded number of radius-$h/2$ ambient balls, followed by moving centers to the orbit, gives $m_j(Ch/2)\leq C m_j(h)$ after adjusting radii. Homogeneous orbit measure is used here, not a lower bound uniform over stabilizers.

Choose smooth ambient cutoffs $\varphi_j$ equal to one in the radius-$h$ ball and zero outside radius $2h$, with scaled derivative $O(h^{-1})$. Average over the compact conjugation group $G$ with weight $b_j=1/m_j(h)$. The denominator
$$
 S(x)=\sum_j b_j\int_G\varphi_j(a^{-1}x)\,da
$$
is bounded, is bounded below on the active set, and has derivative $O(h^{-1})$. Indeed each orbit-tube contribution is bounded by the orbit ball comparison and the orbit-tube overlap is bounded; the lower bound follows from maximal separation. Choose a smooth bounded reciprocal function equal to $1/S$ where $S$ is bounded below and zero near $S=0$.

For invariant $f=\chi u$, on the ambient ball of each center take the affine approximation $p_j$ from local averages of $f$ and its first derivatives in scaled normal coordinates. Local scaled Poincaré estimates give second-order $L^2$ error $O(h^2)$ and first-order gradient error $O(h)$ in the local second derivative norms; the first-order $L^2$ bound also holds. In the weighted error use $w$ Lipschitz and compare $w(x)$ to its value at the center; this bounds it by $O(h)$ times weighted first derivative and ordinary derivative norms. Form the invariant approximation using the reciprocal and numerator
$$
 \sum_j b_j\int_G\varphi_j(a^{-1}x)p_j(a^{-1}x)\,da.
$$
The rank is at most the number of centers times the fixed ambient affine dimension. In the error identity the reciprocal is exact on the support of $f$, and $f$ is zero elsewhere. Cauchy–Schwarz with the orbit weights and differentiation of the normalized sum bound the scaled first derivative error by the local gradient errors plus $O(h^{-1})$ times the second-order value errors. For an invariant nonnegative integrand $q$, $b_j\int_{B(x_j,2h)}q$ is bounded by a constant times $\int_{\mathrm{tube}_j}q$: average over the group, use bounded normalized orbit ball probability and invariance. Bounded tube overlap therefore sums all local estimates with uniform constants. This yields form error $O(h)$ for the cut-off vector and total form error $O(h+R^{-1})$ for the original window. Fix $R$ and $h$ in terms of the desired accuracy. Section 1.3 of [weak-coupling digitization](weak_coupling_digitization.md#13-hard-wall-evolution-without-a-bare-magnetic-prefactor) gives the form-projection real-time argument for any common form subspace (the same proof uses a best form approximation in place of a taper).

### 1.3 Periodic rank obstruction

For a sufficiently wide fixed window consider the central quartic region
$$
 q_i=\exp(\sqrt g X_i),\quad X_i\in\mathfrak{su}(N)\text{ bounded},
 \qquad y_i=\exp(g Z_i),\quad Z_i\text{ bounded}.
$$
Each commutator is $O(g)$. Any relator word with $y$ set to identity is trivial in the free abelian winding group, hence is a fixed product of conjugates of commutators. Consequently $V=O(g^2)$ in this region.

Choose a smooth regular conjugation slice for the $X$ triples: $X_1$ has distinct ordered diagonal eigenvalues, $X_2$ fixes the remaining maximal torus by taking its adjacent upper off-diagonal entries real and positive, and $X_3$ varies freely. On a compact slice box away from degeneracies the common stabilizer is the center and the quotient coordinate dimension is $3d-d=2d$. Haar density in the scaled $X$ coordinates is a smooth Jacobian times $g^{3d/2}$, uniformly comparable on this compact box. The slice-and-orbit map has bounded nonsingular derivatives there. Choose disjoint invariant bump packets on a grid of spacing $O(\sqrt g)$ in the $2d$ slice coordinates, with identical localized $Z$ chord packets. Their number is at least $c g^{-d}$. A derivative in a winding coordinate costs at most $O(g^{-1})$ (the coordinate scaling and grid spacing each cost $g^{-1/2}$); contractible coordinates cost $O(g^{-1})$ as well. After normalization each packet has Rayleigh quotient bounded uniformly in $g$. Their disjoint supports make both magnetic and local differential cross-forms zero; all vectors in their span have the same uniform Rayleigh bound. Min-max implies the physical spectrum below a fixed absolute energy has rank at least $c g^{-d}$. Since $E_0\geq0$, taking the excitation width at least this fixed absolute energy puts all these states inside the target window. A proposed embedded subspace of smaller rank misses a unit vector in the window, proving the obstruction for uniform norm error below one.

## 2. Boundary-compatible patches

Take a connected simply connected cubical patch with $b\geq1$ designated boundary vertices, only imposing gauge invariance at interior vertices. All independent boundary gauge actions must remain available. Root the tree at a boundary vertex. The exact coordinate reduction leaves $b-1$ tree frames $h_v\in G$ and all chord loops $x_i\in G$. Boundary action is left multiplication by the root gauge and right multiplication by the gauge at the frame's endpoint, together with simultaneous conjugation of the chords by the root gauge. The patch magnetic potential depends only on the chords, which are near identity on the curvature cutoff. At fixed patch, the common finite covariant form-space dimension is
$$
 D_g=O(g^{-(b-1)d}),
$$
and for sufficiently broad fixed windows this is matching as a lower bound for uniform norm retention of all boundary-charge sectors.

For the upper bound, use a fixed scaled logarithmic chart $x_i=\exp(gz_i)$ on the chord support, multiplying by the square root of the Haar Jacobian to obtain an equivariant $L^2$ chart. Take a fixed-dimensional Dirichlet spectral span on each scaled chord ball, invariant under the adjoint group; zero extension is in the form domain. Scaled second derivatives give small first derivative and value errors as the fixed spectral radius is increased. For frames take a Peter–Weyl radius of order $g^{-1}$, commuting with left and right translations. The weighted norm commutes with frame projection here because $V$ does not depend on the frames. The product rank has the asserted exponent, and the global form argument gives dynamics.

For the lower bound, take disjoint frame packets of radius $g$ and identical chord packets centered at identity of radius $g$, normalized by Haar. There are $c g^{-(b-1)d}$ such frame packets. Their scaled kinetic energies and magnetic potentials are uniformly bounded at fixed patch; cross forms vanish. Min-max gives at least that many states in a sufficiently broad true window. Thus retaining all boundary-charge states in norm cannot in general be achieved with coupling-independent memory.

## 3. Gluing with all crossing plaquettes retained

For the periodic cubic lattice of side $L\geq3$, choose $\ell\mid L$ with $1\leq\ell\leq L/2$. Let $M=3L^3$. Assign every positive oriented edge to its source block, each block containing $\ell^3$ vertices. Each patch consists of the cubical grid, all its internal plaquettes, and its $3\ell^2$ outgoing dangling edges; these have distinct endpoints within the patch. Internal plaquettes give a simply connected complex. Shared vertices are declared boundary in every incident patch. Its boundary vertices are the union of lower faces plus the outgoing endpoints, so
$$
 b-1=6\ell^2-3\ell,\qquad \sum_{\text{patch}}(b-1)=(2/\ell-1/\ell^2)M.
$$
The tensor product of patch interior invariant Hilbert spaces contains the actual global physical space, which is exactly the common fixed space under the diagonal shared-boundary actions. The full electric form splits over patches. **All** crossing magnetic plaquette terms remain in the full Hamiltonian, including those absent from an isolated patch potential.

The following upper bound on the total logical memory holds for the entire genuine global window and its dynamics, at fixed error:
$$
 Q\leq d(2/\ell-1/\ell^2)M\log_2(1/g)
       +C_N M\log_2(2+M+E+T+\epsilon^{-1}).
 \tag{1}
$$
This is not a matching globally optimal lower bound, nor a gate cost. Its point is the coefficient of $\log(1/g)$ is a boundary count rather than the number of bulk links. We give polynomial-volume estimates to avoid concealing uncontrolled geometry constants.

### 3.1 Polynomial control

Put $X=2+M+E+T+\epsilon^{-1}$. In this section $\operatorname{poly}(X)$ denotes a polynomial with constants and degree depending only on fixed $N$ and spatial dimension. Since the pure identity-cap trial gives $E_0\leq C_NM$ and $|KV|\leq C_NM$, the energy identity of §1.1 bounds $\|g^2\operatorname{Hess}u\|$, $\|g\nabla u\|$, $\|w^2u\|$, $\|w g\nabla u\|$ by $\operatorname{poly}(X)$. Also $|\nabla V|^2\leq C_NV$ by bounded incidence. The smooth global curvature cutoff $\chi$ as above with $R=\operatorname{poly}(X)$ thus gives arbitrarily small form error $\eta=\epsilon/[C(3+T(1+E))]$ and preserves polynomial scaled estimates, since $\|g^2\operatorname{Hess}\chi\|_\infty\leq C(1+M)/R^2$.

Use coordinate-ordered tree paths in each cubical box of length at most $3\ell$ and extend to dangling leaves. Every coordinate or inverse coordinate is a group word of length $O(\ell)$ (in the inverse, $U_e=h_s^{-1}x_eh_t$, with $x_e=I$ on the tree). First and second derivatives in fixed invariant frames are bounded by polynomials in $M$, by the product rule and compactness of the fixed group. Each chord is a product of at most $C\ell^2$ conjugated true internal plaquette loops: move the single added edge into coordinate order by adjacent swaps of coordinate steps on the monotone box paths, then cancel opposite steps. Thus $\|x_i-I\|\leq C\ell^2\sqrt V$ and on the global curvature cutoff each chord lies within $C\ell^2Rg$ of identity. For $g\leq c/(\ell^2R)$ use per-chord scaled logarithmic charts on adjoint invariant balls of radius $D_0=\operatorname{poly}(X)$ with fixed support margin.

Haar chart compensation is the exact unitary multiplication by the product of square roots of the smooth Jacobians. Use bounded logarithmic derivatives of each factor to transfer derivatives, rather than comparing high-dimensional product densities pointwise. Each factor has first scaled derivative $O(g)$ and second $O(g^2)$; the number of factors is at most $M$, so the constants remain polynomial.

### 3.2 Approximation in the tensor registers

Let $P_x$ be the product of Dirichlet Laplacian cutoffs on the scaled chord balls, radius $L_x=\operatorname{poly}(X)$. For the cut-off chart vector $f$, any discarded joint coefficient has at least one Dirichlet eigenvalue above $L_x^2$. Therefore the $L^2$ error is bounded by $L_x^{-1}\|\nabla_zf\|$, gradient error by $L_x^{-1}\|\Delta_zf\|$, and mixed frame derivative error by $L_x^{-1}\|gD_hD_zf\|$. The rank per chord is at most $C_N(1+D_0 L_x)^d$, by Dirichlet monotonicity with the enclosing cube. Each cutoff commutes with the adjoint action.

Crossing plaquettes prevent commuting the global weight $w$ with the coordinate projectors. For each frame tuple $h$ put $w_0(h)=\min_z w(h,z)$ over the product of the closed scaled balls. The scaled Lipschitz bound and coordinate derivative bounds give $w_0\leq w\leq w_0+\operatorname{poly}(X)$. Then
$$
 \|w(1-P_x)f\|\leq\|(1-P_x)(w_0 f)\|
       +\operatorname{poly}(X)\|(1-P_x)f\|.
$$
The first term is at most $L_x^{-1}\|w_0\nabla_zf\|$, since $w_0$ commutes with the chord projector. This supplies weighted accuracy despite the crossing interactions. For $f'=P_xf$, weighted frame first derivatives remain polynomially bounded: $w_0 gD_hf'=P_x(w_0 gD_hf)$ and $w-w_0$ is bounded as above. Mixed frame-chord derivatives and frame second derivatives stay bounded by contraction of the Dirichlet gradient and commutation of frame derivatives. The zero extension need not retain a global chord second derivative; none is used after this step.

On each frame use a central positive polynomial convolution. With $t=\operatorname{Re}\operatorname{tr}U/N$ and $z=t+i\sqrt{1-t^2}$, normalize the kernel
$$
 J_m(U)\ \propto\ \left|\sum_{j=0}^{m-1}z^j\right|^{2k}.
$$
Here $k$ is fixed large enough depending on $N$. The squared modulus is a polynomial in $t$, and $t$ is a polynomial of bounded degree in the matrix entries on $SU(N)$ (conjugate entries are adjugates). The geometric sum is at most $\min(m,C/\|U-I\|_F)$ and at least $m/2$ in a radius-$c/m$ identity cap. Haar cap measure is comparable to radius to the power $d$; annular summation gives first distance moment $O_N(m^{-1})$. Convolution range lies in the restriction of polynomials of degree $O_N(m)$ in the matrix entries. Its dimension is $O_N(m^d)$: among all monomials, multiplication by the nonzero polynomial $\det-1$ injects the space of degree at most $n-N$ into the kernel of restriction at degree $n$, giving the difference of the two monomial binomial counts. The central kernel commutes with all left and right group translations.

Translation by a tuple $v$ on the frames costs at most $C\sum\|v_i-I\|_F/g$ times the scaled derivative norm in $L^2$, by integration along group paths. Invariant derivatives from right translations commute with left translation, so the same estimate applies to the mixed first derivatives of $f'$. The weighted estimate follows from
$$
 w(f'-\tau f')=(1-\tau)(w f')+(\tau w-w)\tau f'.
$$
The scaled Lipschitz bound for $w$ controls both the derivative of $wf'$ and the commutator factor. Integrate over the product of independent normalized central kernels; the sum of their first moments is $O(M/m)$. Thus the frame convolution has ordinary, first derivative and potential-weighted error $\operatorname{poly}(X)/(gm)$. Choose $m=\lceil\operatorname{poly}(X)/g\rceil$ large enough for the remaining form accuracy. All approximants remain global physical vectors, since the cutoff, the chord projectors and the frame polynomial spaces intertwine every boundary action.

The product space now has one rank-$O_N(m^d)$ register per frame and one rank-$\operatorname{poly}(X)$ register per chord. Sum the logarithms and round separately per patch. This gives (1). When $g>c/(\ell^2R)$ the original product hard-wall proof, equation (5) of the companion note, uses a polynomial radius in $X$; even grouping links by patch and projecting interior gauge constraints only decreases the dimension, so the same upper bound covers this regime.

The exact finite form compression of $H_g$ is used. Each compressed electric term acts on one patch and each magnetic term on at most the patches containing its four edges. The form-resolvent residual proof in the companion note gives true global norm evolution uniformly on the window. This proves an interacting product-register upper bound, not a decomposition into independent patch dynamics.

## 4. Normalized energy readouts at fixed geometry

For fixed geometry, or the polynomial-volume global approximation above, normalized local magnetic and electric two-time readouts are also controlled. Let $Q$ denote either $B_p=g^{-2}V_p$ or $T_e=g^2K_e$. On the true window the energy identity in §1.1 gives $\|Q\Pi_E\|$ bounded polynomially in $M,E$. Indeed $0\leq B_p\leq w^2$ as multiplication, and $T_e\leq g^2K$ as commuting positive Casimirs, also in operator norm on each vector. The commutators on the smooth spectral window are
$$
 [H_g,B_p]=K(V_p)-2\nabla V_p\cdot\nabla,\qquad
 [H_g,T_e]=-[K_e,V]
$$
with the positive Laplacian convention. Their norms on the window are bounded by the weighted first derivative estimate and fixed local differentiation of $V$. Thus $\|(H_g+1)Q\Pi_E\|$ is bounded polynomially in $M,E$, and applying the energy identity to $Q\psi$ gives a bound for $\|Q^2\Pi_E\|$ as well. Clip $Q$ at a large $L_0$; the clip error on the window is $O(1/L_0)$ times this bound. The inserted vector $Q\psi$ has norm tail $O((1+E')^{-1})$ above an enlarged window of width $E'$.

For two such observables $Q_i,Q_j$, use the finite compressed clipped observables $P Q_i^{(L_0)}P$ and $P Q_j^{(L_0)}P$ with the actual form evolution in the enlarged window. Split each inserted vector into its enlarged-window component and its high-energy tail. The uniform evolution and initial projection estimates compare
$$
 \langle Q_i e^{-itH_g}\psi,e^{-itH_g}Q_j\psi\rangle
$$
with the corresponding finite expression, by two vector norm bounds and Cauchy–Schwarz. Choose the clip and enlarged window first and the form tolerance second. All choices remain polynomial in geometry and inverse accuracy; the same weak-coupling rank exponent in (1) is retained. The common vacuum phase cancels. This gives a bounded-time normalized signal certificate; volume-independent unbounded magnetic local readout is not obtained by this global argument.

## Prior work and scope

The local/winding separation in periodic two-dimensional gauge theories and coupling-adapted bases are already developed by Fontana, Miranda-Riaza and Celi [1]. Froland, Grabowska and Li [2] demonstrate mixed-basis dynamics for two open $SU(2)$ plaquettes; D'Andrea, Grabowska and Bauer [3] develop the corresponding $SU(3)$ basis and high-accuracy numerical one-plaquette weak-coupling energies. D'Andrea's dissertation [4] gives a constant weak-coupling resource result for a single $SU(3)$ plaquette and explicitly leaves the general multi-plaquette property unproved. Jakobs et al. [5] also demonstrate constant-cost weak coupling for a single $SU(2)$ plaquette by partitioning. Li et al. [6] analyze a different noncompact Hamiltonian with a spatial approximation. Boundary fusion and partial gauge fixing are established techniques. The question here is the quantitative entire-window form approximation of the original compact Hamiltonian, with actual crossing interactions and retained boundary actions, not the invention of a gauge-fixed basis or boundary charge decomposition. No publication priority is asserted.

## Lean formalization and scope

Part of the `Digitization` library ([`Digitization.lean`](../lean/Digitization.lean), [`StatementAudit.lean`](../lean/Digitization/StatementAudit.lean), target `weak-coupling-digitization`). For this note (26 theorem roots):

- **Concrete $SU(N)$ / $SU(N)^M$ / $U(N)$ theorems (10):**
  - [`AlmostCommuting.lean`](../lean/Digitization/AlmostCommuting.lean): `almost_commuting_unitary_approx`, `almost_commuting_sun_approx`.
  - [`GaugeCoordinates.lean`](../lean/Digitization/GaugeCoordinates.lean): `chordTransform_measurePreserving`, `chord_relator_frob_sq_bound`, `winding_commutator_frob_bound`, `energy_sq_ibp_identity` (exact product-Haar IBP identity for `SmoothIBPData`, inhabited by the nontrivial Wilson-deficit witness `smoothIBPData_nonvacuity` in `StatementAudit.lean`), `simultaneous_sun_diagonalize`, `quartic_region_commutator_bound` (along with the single-plaquette Lie derivative helper `wilson_axis_deriv_sq_le` under the unit Frobenius basis `sunLieBasis`).
  - [`BoundaryGluing.lean`](../lean/Digitization/BoundaryGluing.lean): `boundary_patch_rank_lower`, `sun_poly_restriction_dim_le`.
- **Abstract operator / measure-space / finite-sum theorems (10):**
  - [`GaugeCoordinates.lean`](../lean/Digitization/GaugeCoordinates.lean): `wilson_grad_sq_le_potential` (volume-independent bounded-incidence Cauchy–Schwarz aggregation taking the single-plaquette bound `(dV)^2 ≤ (2/N) V` as hypothesis), `curvature_cutoff_tail_bounds`, `orbit_weighted_form_approx` ($L^2$ weighted partition-of-unity bound), `periodic_rank_obstruction`.
  - [`BoundaryGluing.lean`](../lean/Digitization/BoundaryGluing.lean): `crossing_plaquette_weighted_proj`, `weighted_translation_commutator_norm`, `annular_first_moment_bound`, `clipped_observable_error`, `enlarged_window_tail_bound`, `two_time_readout_approx`.
- **Parameter / scaling-algebra / combinatorics theorems (6):**
  - [`GaugeCoordinates.lean`](../lean/Digitization/GaugeCoordinates.lean): `periodic_orbit_covering_count`, `quartic_slice_grid_count`.
  - [`BoundaryGluing.lean`](../lean/Digitization/BoundaryGluing.lean): `patch_boundary_frame_count`, `total_boundary_frames_identity`, `boundary_patch_rank_upper`, `glued_global_qubit_bound`.

**Unformalized bridges.** The following geometric, PDE, and harmonic-analysis steps remain paper-level: product Bochner identity ($\mathrm{Ric} \ge 0$) bounding $\|g^2 \operatorname{Hess} u\|_{L^2}$, boundedness of $KV$ and cutoff derivative/Hessian bounds, explicit spanning-tree coordinate change and $O(\ell^2)$ cubical chord relators, square-root Haar Jacobian chart compensation, singular-quotient orbit-tube doubling / reciprocal denominator $1/S$ / normal-coordinate affine Poincaré and gradient/weighted summation, the regular conjugation slice and disjoint bump-packet Rayleigh min-max feeding `periodic_rank_obstruction`, scaled-ball Dirichlet Laplacian cutoffs, concrete $SU(N)$ Fejér-like kernel $J_m(U)$ bounds feeding `annular_first_moment_bound`, and concrete commutator bounds $[H_g, B_p]$, $[H_g, T_e]$ feeding the readout bounds.

See [weak-coupling digitization](weak_coupling_digitization.md#lean-formalization-and-scope) for build, axiom, and kernel-check commands.

**Research note.** Adam Betka directed the research; OpenAI ChatGPT (Grace) developed and drafted the paper-level arguments; the partial Lean formalization under [`yang-mills/quantum/lean/Digitization/`](../lean/Digitization/) verifies the 26 theorem statements listed above and locked in [`StatementAudit.lean`](../lean/Digitization/StatementAudit.lean).

[1] [arXiv:2409.04441](https://arxiv.org/abs/2409.04441).

[2] [arXiv:2512.22782](https://arxiv.org/abs/2512.22782).

[3] [arXiv:2612.29425](https://arxiv.org/abs/2612.29425).

[4] [The mixed basis approach to digitizing gauge fields](https://escholarship.org/uc/item/28k0t722).

[5] [Dynamics in Hamiltonian lattice gauge theory: approaching the continuum limit with partitionings of SU(2)](https://doi.org/10.1140/epjc/s10052-025-15120-x).

[6] [arXiv:2608.27267](https://arxiv.org/abs/2608.27267).
