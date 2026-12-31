# Joint coupling and accuracy capacity

**Analytical result; independently reviewed on paper, not Lean-verified.** Use the actual fixed-lattice Hamiltonian and hypotheses of [Lattice capacity](lattice_capacity.md). Let $D=\dim G$, $M=(d-1)V+1$, and $q=MD-D_s$, the dimension of the principal conjugation quotient. In three spatial dimensions put $\alpha=3k+D_s$, $\nu=\#\{\mathfrak{su}(2)\text{ simple factors}\}$. In two spatial dimensions for $SU(N)$, put $(\alpha,\nu)=(2,0),(4,1),(D/2,0)$ for $N=2,3,\ge4$, respectively. There are fixed-lattice constants $E_*,c>0$ such that uniformly for $E_*\le E\le c/g^2$,
$$
N_g(E)\asymp g^{-\alpha}E^{q-\alpha/2}
 \left(1+\log\frac1{g\sqrt E}\right)^\nu .
$$
For $E\ge c/g^2$, the order is $g^{-q}E^{q/2}$. The crossover constants can depend on the fixed lattice. The statement includes the bounded Wilson matter extension. In particular for $SU(3)$ in $d=3$, $q=16V,\alpha=8,\nu=0$.

## Gauge-quotient metric packing and physical Haar measure

In the axial coordinates write $X=G^M$, $Y=X/\operatorname{Ad}G$, with the quotient metric, and let $T_r(x)$ be the tubular neighborhood of the orbit of $x$ in $X$. The metric quotient of a compact bi-invariant Riemannian product by an isometric compact group is an Alexandrov space of nonnegative curvature. Its dimension is $q$, since a generic pair has stabilizer the center. Bishop–Gromov comparison for the $q$-dimensional Hausdorff measure gives a uniform packing bound $C_q(R/r)^q$ for $r$-separated points in a quotient ball of radius $R\ge r$. Indeed their disjoint smaller balls have measures bounded below by $c(r/R)^q$ times the central ball measure, by inclusion and relative volume comparison; the sum is bounded by the doubled-ball measure. This metric argument applies at singular orbits. It does not identify Hausdorff measure with the actual physical Haar measure.

For Haar measure use the following local inequality. For an invariant $H^1$ function $f$, let $m_x(f)$ be its mean in the ambient ball $B_{2r}(x)$. All translates of this ball along the orbit have the same mean. Choose a maximal $r$-separated net in the orbit, so that its ambient $2r$-balls cover $T_r(x)$, with uniformly bounded overlap of the enlarged balls by ambient doubling. Ordinary compact-manifold Poincaré on each ball gives
$$
\int_{T_r(x)}|f-m_x(f)|^2\,dU
\le Cr^2\int_{T_{4r}(x)}|\nabla f|^2\,dU .
$$
For $r$-separated centers in the quotient, the enlarged tubes overlap uniformly by the metric packing estimate. The same proof applies to Hilbert-valued functions.

## Counting upper bound

Set $w=g\sqrt E,\ h=g/\sqrt E$. The uniform fixed-lattice ground upper bound and the quadratic form comparison of [Lattice capacity](lattice_capacity.md) imply, for every normalized member $f$ of the actual pure spectral subspace $A_g\le E$,
$$
\int W_*|f|^2\le Cw^2,\qquad \int|\nabla f|^2\le Ch^{-2}.
$$
Choose $A$ large so that the mass outside $S=\{W_*\le Aw^2\}$ is at most $1/4$. Take a maximal $r=c_0 h$-separated quotient net of $S$. The vector of ambient means at its centers is an injective linear map on the spectral subspace: zero means would force mass on $S$ at most $Cr^2h^{-2}\le1/4$ by tube Poincaré and bounded overlap, contradicting normalization.

First cover $S/G$ by a maximal $w$-separated net. Bumps at these centers with disjoint supports of radius $cw$ have uniformly bounded Rayleigh quotient for the actual Hamiltonian at coupling $w$, by the packet argument of the preceding note. Thus their number is at most $Cw^{-\alpha}(1+|\log w|)^\nu$. Refining each covering ball to $r=c_0 h$ costs at most $C(w/h)^q=CE^q$ centers. Injectivity proves the upper bound. When $w$ is bounded away from zero use a global quotient net at scale $h$ and the same Poincaré argument on the whole space, giving $Ch^{-q}$.

## Counting lower bound

Now allow every selected plaquette variable $P_j$ to range independently over an exponential coordinate cube of radius $cw$; each contributes a mesh factor $(w/h)^D=E^D$. Use the winding packets of the previous note with magnetic tolerance $w$ and resolution $h$ instead of $g$ and $g$.

For every simple rank-at-least-two factor, a free local Lie tuple slice scaled by $\sqrt w$ pins the conjugator up to its center with error $O(\varepsilon/\sqrt w)$ for quotient distances $\varepsilon$ below this scale. This follows by the inverse of the local orbit-and-slice chart and compactness away from the stabilizer. Acting on the additional plaquette coordinates of size $w$ changes them by at most $C\varepsilon$. Thus the plaquette-coordinate grids multiply the winding slice grid, rather than overcounting a gauge orbit. The central torus angles have mesh $h$. For the rank-one dyadic slices, the two alignment errors are $O(\varepsilon/r)$ and $O(\varepsilon/\delta)$, with $\delta=cw/r$, and change a plaquette variable by at most $Cw(\varepsilon/r+\varepsilon/\delta)\le C\varepsilon$. The same holds for the $SU(3)$ two-dimensional Weyl slice. If $\varepsilon$ exceeds a transverse scale, those additional coordinate errors are bounded directly by their diameter.

For $SU(2)$ in $d=2$, use a first winding with a regular angle, and a second with a regular diagonal angle and one transverse entry of size between $cw$ and $Cw$. The transverse amplitude pins the residual circle, contributing one factor $w/h$, and the two angles contribute $h^{-2}$. The estimates for the additional plaquette variables are again uniform.

In $d=3$ the resulting count is
$$
E^{(M-3)D}\,h^{-3k}
\prod_{\text{simple factors }i}(\sqrt w/h)^{2D_i}
(1+|\log w|)^\nu ,
$$
where the rank-one dyadic grids give $(w/h^2)^3(1+|\log w|)$, the same factor with $D_i=3$. In $d=2$, for $N\ge4$ the winding factor is $(\sqrt w/h)^D$; for $SU(3)$ it is $(w/h^2)^4(1+|\log w|)$; for $SU(2)$ it is $h^{-2}(w/h)$. Multiplication by the $(M-2)$ plaquette factors gives the stated exponents. All selected centers obey $W_*\le Cw^2$. Disjoint orbit packets of radius $ch$ have kinetic energy $O(g^2/h^2)=O(E)$ and magnetic energy $O(w^2/g^2)=O(E)$. Apply the construction at $E/C'$ for a sufficiently large fixed $C'$ and use min-max; the orders are unchanged. Above the crossover a fixed regular open quotient chart packs at mesh $h$, with potential bounded by $C/g^2$; a fixed-factor rescaling of $E$ handles the overlap of the regimes.

For matter, the same trial packets tensored with a singlet product give the lower bound. For the upper at inverse temperature $T=1/E$, use the character comparison from [Lattice capacity](lattice_capacity.md). Integration of the pure counting function against $e^{-s}$ gives $\operatorname{Tr}e^{-A_g/E}\le C N_{\rm bound}(E)$: below $s=1$ use monotonicity and above it use the polynomial $s^{q-\alpha/2}$ with a nonincreasing logarithmic factor; the global high-energy estimate fits this bound since $\alpha\le q$. For the high-energy regime use the global $h^{-q}$ estimate. The relative ground shifts are bounded uniformly in $g$ at the fixed lattice. The coupled counting function is at most $e$ times its relative trace.

## Operational consequence

The reference-preserving coherent bounds in [Coherent capacity](coherent_capacity.md) apply at cutoffs proportional to $E_{\rm in}/\epsilon^2$. For a fixed positive dimensionless mean-energy budget $E_{\rm in}$, in the weak-coupling window covered by the theorem the optimal quantum-register cost is therefore
$$
\log_2 d_*=\alpha\log_2(1/g)+(q-\alpha/2)\log_2(E_{\rm in}/\epsilon^2)
+\nu\log_2\left(1+\log\frac{\epsilon}{g\sqrt{E_{\rm in}}}\right)+O(1).
$$
The logarithm is evaluated in the prescribed window, or truncated to zero beyond it; sufficiently near the crossover use the high-energy law. The constants are not uniform as $E_{\rm in}\to0$. For $SU(3)$ in three spatial dimensions the first two terms are $8\log_2(1/g)+(16V-4)\log_2(E_{\rm in}/\epsilon^2)$, and $\nu=0$. This distinguishes total low-energy weak-coupling capacity from the extensive cost of demanding very high fidelity. It is not a fixed-physical-volume continuum result; the dimensionless energy, lattice size and constants in this statement matter.

At fixed positive $g^2 E$ and in the deep high-energy regime, the appropriate classical comparison is [Küster–Ramacher's equivariant semiclassical Weyl law](https://arxiv.org/abs/1508.03540) and [Ramacher's equivariant elliptic Weyl law](https://arxiv.org/abs/1001.1515). These give reduced phase-volume asymptotics for invariant operators; they should not be extrapolated to a shrinking singular low-field window $g^2 E\to0$. The uniform small-field bounds above address precisely that regime. The metric volume comparison used above is standard Alexandrov geometry (see [Burago, Gromov and Perelman](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/386.pdf)). The physical Haar local-average argument is separate. The [geometric encoding](geometric_encoding.md) gives a non-spectral construction at this order.

Adam Betka directed the research. OpenAI ChatGPT (Grace; exact model identifier unavailable) developed the analytical arguments.
