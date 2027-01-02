# Fixed-lattice information capacity

**Analytical result; independently reviewed on paper, not Lean-verified.** Fix a finite periodic spatial lattice of dimension $d=2$ or $3$, with at least two sites in each direction and $V$ vertices. The spatial lattice is held fixed throughout the weak-coupling limit. In lattice units let
$$
H_g=c_e g^2\sum_e C_e+c_m g^{-2}W+F(U),\qquad
W=\sum_p\|\rho(U_p)-I\|_{\mathrm{HS}}^2,
$$
where $c_e,c_m>0$, $C_e$ is the electric Casimir, the gauge group $G$ is compact and connected, and $\rho$ is faithful. The electric metric is positive and bi-invariant. The optional fixed-dimensional matter Hamiltonian $F$ is gauge covariant, uniformly bounded as $g\to0$, and its Fock space contains an on-site gauge-singlet product. These assumptions include bounded dimensionless Wilson masses, nondegenerate flavors and pure gauge theory. Write $A_g=H_g-E_0(g)$ on the physical Hilbert space and $N_g(E)=\operatorname{rank}{\bf1}_{[0,E]}(A_g)$.

Let $k$ be the dimension of the Lie algebra center, $D_s$ the dimension of its semisimple part, and $\nu$ the number of simple ideals isomorphic to $\mathfrak{su}(2)$. For $d=3$ and every sufficiently broad fixed window $E\ge E_*$,
$$
N_g(E)\asymp g^{-(3k+D_s)}(1+\log(1/g))^\nu.
$$
For $d=2$ and $G=SU(N)$, the corresponding orders are
$$
\begin{array}{c|c}
G&N_g(E)\\ \hline
SU(2)&g^{-2}\\
SU(3)&g^{-4}(1+\log(1/g))\\
SU(N),\ N\ge4&g^{-(N^2-1)/2}.
\end{array}
$$
For every fixed inverse lattice temperature $T>0$, the relative thermal trace has the same order. The constants depend on the fixed lattice and, for the counting statement, on the window. In particular these are total physical spectral ranks, not a local link truncation. No uniformity under lattice refinement is asserted.

## Axial coordinates

Fix the maximal axial tree. In three dimensions take all nonwrapping $x$-links, then nonwrapping $y$-links on $x=0$, and nonwrapping $z$-links on $x=y=0$. Tree elimination is a triangular Haar-preserving change of variables, and the remaining $M=2V+1$ link variables have product Haar measure with simultaneous root conjugation as the remaining gauge action.

Take the three base wrapping links $H_1,H_2,H_3$ as independent winding coordinates. The remaining $M-3$ variables can be chosen to be rooted elementary plaquette products $P_j$. Recover the $z$-links on $x=0$ successively in $y$ from nonwrapping $yz$-plaquettes, then the $y$-wrapping links on $x=0$ successively in $z$. Recover the $y,z$-links for $x\ge1$ by nonwrapping $xy,xz$-plaquettes; finally recover $x$-wrapping links first along $z$ at $y=0$, then along $y$. Each equation uses a new link once, with known factors on either side or inversion, so its Haar Jacobian is one. In two dimensions the analogous sweep first recovers $y$-links along $x$, then $x$-wrapping links along $y$; $M=V+1$.

Write $\|U-I\|$ for the chord in the faithful representation. At fixed lattice the actual magnetic function is comparable, above and below, to
$$
W_*(P,H)=\sum_j\|P_j-I\|^2+\sum_{i<j}\|[H_i,H_j]-I\|^2.
$$
One direction follows by filling the winding commutator with finitely many transported plaquettes. For the other, express each plaquette in the triangular coordinates. Deleting its $P_j$-factors leaves a winding word with zero abelian exponent; finitely many adjacent interchanges reduce it to the identity, with cost bounded by the winding commutator chords. Restoring the $P_j$-factors costs their chord sum. The square of each finite sum is bounded by the sum of squares times its length. All the coordinate maps and their inverses are smooth on compact products, so the electric quadratic form on root-invariant functions is comparable to the product gradient form in $(P,H)$. For the lower comparison one may vary the original non-tree links holding the tree fixed. No global section of the conjugation quotient is taken.

## Trace upper bound

Put $D=\dim G$. Form comparison, min-max and Golden–Thompson on the root-invariant subspace bound the pure-gauge trace by
$$
\int e^{-cT W_*/g^2}\int_G\prod_{x=P_j,H_i}
 K_{cTg^2}(x,hxh^{-1})\,dh\,d(P,H).
$$
Here $K_t$ is the heat kernel of a bi-invariant Laplacian. Its fixed-compact-group Gaussian bound is $C_T g^{-D}\exp(-c_T\|x-hxh^{-1}\|^2/g^2)$. Each $P_j$-integral cancels one factor $g^{-D}$ by the ordinary compact small-ball estimate. Consequently
$$
\operatorname{Tr}_{\rm phys}e^{-TH_g}\le C_T g^{-dD} I_{d+1,G}(g),\qquad
I_{l,G}(g)=\int_{G^l}\exp\left(-c g^{-2}\sum_{i<j}\|[U_i,U_j]-I\|^2\right)dU.
$$
The extra variable in $I_{d+1,G}$ is the root gauge average, not an extra physical link.

### Compact commuting integrals

For $SU(2)$, represent each element by a unit quaternion with vector part $v$. The commutator chord is comparable to $|v\times w|$. Split the largest vector radius into dyadic shells $r\ge\sqrt g$, and the region $r\le\sqrt g$. The latter has measure $O(g^{3l/2})$. In a shell the largest vector has measure $O(r^3)$; every other one contributes at most $Cg^2/r$ (longitudinal interval $O(r)$, perpendicular Gaussian integral $O(g^2/r^2)$). For radii bounded away from zero the two-coordinate quaternion marginal is bounded, giving the same estimate with adjusted constants. Thus the shell contribution is $Cg^{2(l-1)}r^{4-l}$. In particular
$$
I_{4,SU(2)}(g)\le Cg^6(1+\log(1/g)),\qquad
I_{3,SU(2)}(g)\le Cg^4.
$$
The identical Euclidean vector calculation bounds four- and three-variable Lie-algebra integrals on a bounded ball.

For the general four-variable estimate, consider an exact commuting tuple $h$ in $G^4$, with $\mathfrak c=\bigcap_j\ker(1-\operatorname{Ad}h_j)$ and $\mathfrak m=\mathfrak c^\perp$. Define
$$
LZ=((1-\operatorname{Ad}h_j)Z)_j,\quad
M\in\mathfrak m^4\ominus\operatorname{ran}L.
$$
Coordinates $e^Z e^{C_j+M_j}h_j e^{-Z}$, $Z\in\mathfrak m$, $C_j\in\mathfrak c$, form a local smooth chart by the inverse function theorem. In the complexified simultaneous eigenspaces of the commuting orthogonal adjoint maps, the linearization of the $\mathfrak m$-part of the commutators is the exterior product of $M$ with the vector of eigenvalues $1-\operatorname{Ad}h_j$. On the orthogonal complement of this vector,
$$
\sum_{i<j}|\lambda_jM_i-\lambda_iM_j|^2=\Big(\sum_i|\lambda_i|^2\Big)\sum_i|M_i|^2.
$$
The right side has positive lower bound relative to $\|M\|^2$. The $\mathfrak m$-part vanishes identically at $M=0$, so Taylor expansion in $M$ on a sufficiently small chart bounds $\|M\|$ by the commutator norms. At $M=0$ the base tuple centralizes the $C_j$; the exponential commutator integral identity bounds the Lie commutators $[C_i,C_j]$ by the group commutator chords, with relative error $O(\max\|C_j\|)$. The full commutator differs from its $M=0$ value by $O(\|M\|)$. Hence the local action bounds
$$
c\left(\|M\|^2+\sum_{i<j}\|[C_i,C_j]\|^2\right).
$$
Its off-centralizer Gaussian integral costs $g^{3o}$, where $o=\dim\mathfrak m$. This proof includes non-toral commuting tuples.

For a simple Lie algebra of dimension $D_i$, set $z=\dim Z(\mathfrak c)$. For a proper common centralizer, $o\ge2z$; the inequality is strict in rank at least two. To see this, embed its central torus in a maximal torus. Active positive roots, those with nonzero restriction to the center of the centralizer, span its dual and their planes belong to $\mathfrak m$. If $o=2z>0$, their restrictions are a basis. Reflection by an inactive root fixes each active root since it preserves its restriction. Reflection of one distinct active root in another cannot produce a linear combination of two basis restrictions; hence the active roots are pairwise orthogonal and orthogonal to inactive roots. This contradicts irreducibility except in rank one. When $z=0$, properness gives strictness directly.

There is an identical chart for commuting Lie-algebra tuples on the normalized annulus, with the commuting skew-adjoint maps $\operatorname{ad}h_j$ in place of the adjoint group maps. Induct on the simple Lie-algebra dimension, the rank-one base being the quaternion/vector calculation. If the proper centralizer has semisimple simple factors of dimensions $D'_i$, integration in its local chart costs at most
$$
g^{3o+2\sum_iD'_i}(1+|\log g|)^C
=g^{2D_i+o-2z}(1+|\log g|)^C .
$$
On a normalized annulus in a simple algebra of rank at least two, a commuting tuple not identically zero has proper centralizer. Compactness gives a finite cover, and away from this cover the action is strictly positive. Thus the annulus exponent exceeds $2D_i$. Scaling a shell of radius $r$ to unit radius replaces $g$ by $g/r^2$, with volume factor $r^{4D_i}$; summation of the shells $r\ge\sqrt g$ gives $O(g^{2D_i})$, as does the inner ball. This proves the Lie integral estimate.

For the compact group, use the local chart around each commuting tuple, splitting the Lie algebra into its center and simple ideals (the adjoint action of a connected group preserves each). On an ideal where all adjoint maps are trivial, use the corresponding Lie-integral estimate. On a proper centralizer of a rank-at-least-two ideal the positive excess above absorbs every lower-factor logarithm; on a proper rank-one centralizer there is no simple factor and $o\ge2z$. A finite cover and the positive action away from it give
$$
I_{4,G}(g)\le Cg^{2D_s}(1+|\log g|)^\nu .
$$
No assumption on lifting the commuting tuple to a central cover was used.

For three variables and $SU(N)$, use the same local chart, now with $2o$ off-centralizer coordinates. Simultaneous eigenblocks have sizes $n_1,\ldots,n_b$, $o=N^2-\sum n_i^2$. For $N=3$, the proper partitions $(2,1)$ and $(1,1,1)$ give respectively $2o+4=12$ and $2o=12$; their Lie-annulus radial summation adds exactly one logarithm. For $N\ge4$, induction gives exponent
$$
e=2o+\frac32\sum_i(n_i^2-1)-\frac12\#\{i:n_i=2\}.
$$
It strictly exceeds $3(N^2-1)/2$: twice the excess is $o-3(b-1)-\#\{n_i=2\}$, bounded below by
$$
(b-1)(b-3)+(2b-3)\sum_i(n_i-1)>0
$$
for a proper partition with $N\ge4$. The excess absorbs any inherited $SU(3)$ logarithms. Rescaling the Lie annuli and using exponential charts at central tuples gives the compact upper estimates $I_{3,SU(3)}\le Cg^{12}(1+|\log g|)$ and $I_{3,SU(N)}\le Cg^{3D/2}$ for $N\ge4$. These estimates and the projected trace give the announced upper powers.

## Matching count lower bound

Let $d_Q$ be the metric of the simultaneous-conjugation quotient of $G^M$. At any point with $W_*\le Cg^2$, choose a gauge-invariant Lipschitz packet equal to one on the orbit tube of radius $cg$, zero outside radius $2cg$, with derivative bounded by $C/g$. The tube volume ratio is uniform: maximal $cg$-separated orbit centers have disjoint ambient balls of a fixed smaller radius; larger ambient balls cover the larger tube, and Haar volumes at these radii have uniformly bounded ratios. Normalizing the packet yields actual electric energy $O(1)$, and its magnetic energy is $O(1)$ by the Lipschitz bound on $\sqrt{W_*}$. Centers separated in $d_Q$ by a suitable multiple of $g$ give disjoint supports and therefore an entire trial subspace of uniformly bounded Rayleigh quotient.

Take $P_j=I$. Each central torus factor contributes a fixed small cube of $d k$ independent angles at mesh $g$. For a simple factor take a regular Lie-algebra tuple with trivial common centralizer in the adjoint group (one regular toral element and a second with nonzero components in all simple-root planes suffice). A local quotient slice has dimension $(d-1)D_i$; scale it by $\sqrt g$ in exponential coordinates. Its commutators are $O(g)$ and its quotient metric is comparable to the slice metric after scaling. Packing at spacing $g$ gives $g^{-(d-1)D_i/2}$ points. Finite central quotients do not change this argument in a sufficiently small identity chart.

For $SU(2)$ in $d=3$, an additional logarithm arises from separated dyadic shells $C\sqrt g\le r\le c_0$. In quaternion coordinates take $v_1=r_1e_3$, $v_2=z_2e_3+w_2e_1$, $v_3=z_3e_3+w_{31}e_1+w_{32}e_2$. The three longitudinal coordinates vary over intervals comparable to $r$, and the transverse coordinates over intervals comparable to $\delta=cg/r$, with $w_2\ge\delta$. All commutators are $O(g)$. Comparing tuples up to rotation first pins the largest axis up to $O(\varepsilon/r)$, then the residual rotation about the axis up to $O(\varepsilon/\delta)$, whenever quotient distance is $\varepsilon$ below the respective scales. Larger errors need no phase recovery. This proves uniform metric separation of the slice grids. Each shell supplies $(r/g)^3(\delta/g)^3\asymp g^{-3}$ centers. Different shells are separated by the first radius. For $SU(2)$, $d=2$, a regular commuting diagonal pair instead supplies $g^{-2}$ centers.

For $SU(3)$, $d=2$, use $H_1=\exp(r\,\operatorname{diag}(a))$, $H_2=\exp(r\,\operatorname{diag}(b)+\delta Y)$ in a regular ordered Weyl patch. Each diagonal coordinate has two parameters; the offdiagonal skew-Hermitian $Y$ has positive real entries in the two simple-root positions and an arbitrary complex entry in the remaining positive-root position, giving four transverse parameters. Let $\delta=cg/r$ and use the same dyadic shells. The regular eigenvalue separation $cr$ pins conjugation up to the diagonal torus with error $O(\varepsilon/r)$; the two positive simple-root entries pin its phases up to $O(\varepsilon/\delta)$. Each shell packs $(r/g)^4(\delta/g)^4\asymp g^{-4}$ centers. The logarithm follows. For $N\ge4$ use the regular Lie pair slice of dimension $D$ above.

The packet min-max argument gives the matching lower counts in a broad fixed energy window. A single packet gives a uniform pure ground energy upper bound, and the ground energy is nonnegative. At any fixed $T$, the rank lower also gives a relative heat-trace lower.

## Bounded Wilson matter

The full bounded Fock term changes absolute Rayleigh quotients and ground energy by at most a fixed constant. Tensor the pure physical trial packets with the on-site gauge-singlet Fock product for the lower bound. For the upper, bounded perturbation and physical gauge projection give
$$
\operatorname{Tr}_{\rm phys}e^{-TH_g}
\le e^{TC}\int d\gamma\,
\operatorname{Tr}(U_\gamma e^{-TH_g^{\rm pure}})
\operatorname{Tr}_{\rm Fock}(U_\gamma).
$$
The scalar gauge heat kernel is positive, so each twisted gauge trace is nonnegative, and the modulus of the Fock character is bounded by its dimension. The right side is at most $e^{TC}\dim(\mathrm{Fock})\operatorname{Tr}_{\rm pure,phys}e^{-TH_g^{\rm pure}}$. This does not require determinant positivity or a paired mass assumption. All bounds survive ground-energy subtraction.

## Related work

The critical bosonic matrix-integral convergence exponents are established by [Austing and Wheater](https://arxiv.org/abs/hep-th/0101071) and their [compact semisimple extension](https://arxiv.org/abs/hep-th/0103159). The calculation above concerns their role in the compact, gauge-projected Hamiltonian trace and matching physical orbit-packet ranks. No publication priority is asserted. For joint energy and accuracy dependence see [Accuracy capacity](accuracy_capacity.md).

Adam Betka directed the research. OpenAI ChatGPT (Grace; exact model identifier unavailable) developed the analytical arguments.
