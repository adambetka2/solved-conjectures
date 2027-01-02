# Positive concentration

**Paper-level analytical results, not Lean-verified.** Two scopes are distinguished: an exact normalized noncommuting Gaussian reference for the compact repeated map, and an exact positive ordinary high-coordinate law with local analytic Hessian estimates. Neither implies rarity of the arbitrary signed compact complement of the physical QCD measure.

## Noncommuting Gaussian compact-map benchmark

Let $a_e,q_v$ be centered joint Gaussian Lie-algebra arrays on a compatible periodic cubic fine lattice of side $R$, invariant under simultaneous global adjoint $SU(N)$. Their covariance in the real link/site Hilbert space is bounded by $C x^{-1}(-\Delta)^{-1}\otimes I$, with constant modes projected out. Put $U_e=e^{a_e}$ and $\Omega_v=Z e^{kq_v}$, where $Z$ is a fixed central element, $0<k\le1$. This is a Gaussian reference in vector-potential coordinates, not the physical compact Gibbs law. It produces noncommuting compact fields.

Use the actual fixed-pitch $M$ uniform centered same-offset polar maps described in [Compact blocking geometry](compact_geometry.md), repeated $j$ times, $n=M^j$. For any specified final magnetic or mixed row and small fixed $\delta>0$,
$$
\Pr\{F'_p\ge\delta\ \text{or}\ G'_e\ge\delta\}
\le C n^3\exp(-c x\delta^2/n).
$$
A joint fixed local target follows by finite union. Constants depend on fixed group, pitch and connector convention, not the volume, depth or $x$.

**Exact recursive gauge rebase.** Let $T_v(s)$ be the actual root-to-offset internal connector and $P_e(s)$ the straight same-offset path. Define
$$
G_v=P(\operatorname{avg}_sT_v(s)),\qquad
R_e=G_v^*Q_eG_w,qquad
R_{\Omega,v}=G_v^*Q_{\Omega,v}G_v.
$$
This is an exact site gauge transform of the canonical coarse output. The original blocking is gauge-covariant at its roots, so recursively rebasing at each stage produces a field gauge-equivalent to the literal original iteration at every stage, retaining all physical row magnitudes. Fallbacks outside the small chart play no part in the first-exit proof.

In small link log coordinates the derivative of $\log R_e$ at zero is exactly the signed uniform average of straight length-$M$ line integrals: the linear connector sums cancel between $Q_e$ and $G_v,G_w$. For site variables the new normalized log equals
$$
q'_v=\frac{M}{k}\log P\left(\operatorname{avg}_s
\exp[k\operatorname{Ad}_{G_v^*T_v(s)}q_s]\right).
$$
Centrality of $Z$ gives this identity by group-equivariance. The numerator vanishes at $k=0$, so the expression extends analytically with bounded derivatives through $k=0$ on a common small log chart. Its linear term is $M\operatorname{avg}_s q_s$. The gauge linear operator has $\ell^2$ norm at most $M^{-1/2}$ by path Cauchy and offset counting (each fine edge counted exactly $M$ offsets); the site operator has the same norm by disjoint block averaging. The remaining analytic terms vanish to second order. For two inputs in a common maximum cap $b$ their local $\ell^2$ Lipschitz bound is $M^{-1/2}+C_M b$, by the segment in log coordinates and bounded stencil incidence.

**Local covariance and first exit.** For a raw test array supported on $O(m^3)$ sites in a patch of diameter $O(m)$, split the periodic Fourier sum for the inverse Laplacian into $|p|\le1/m$ and its complement. The low-frequency sum $R^{-3}\sum_{0<|p|\le1/m}|p|^{-2}\le C/m$, while the squared Fourier amplitude is bounded by $C R^{-3}m^3\|f\|^2$. The high-frequency multiplier is at most $Cm^2$. Parseval thus gives Gaussian marginal covariance norm at most $Cm^2/x$ on this patch, independent total volume.

Take tapering log caps $b_h=b_* M^{-(j-h)/4}$ with $b_*$ small proportional to $\delta$. For a target coordinate at stage $h$, its raw ancestry patch has diameter $O(M^h)$ and $O(M^{3h})$ slots. On the set obeying all prior caps, the preceding pairwise comparison yields Lipschitz constant
$$
\prod_{l<h}(M^{-1/2}+C_Mb_l)\le C M^{-h/2},
$$
since $\sum_h b_h$ is uniformly bounded. This set contains zero and is invariant under global adjoint rotations, though convexity is not required. Extend each real Lie-algebra component to the full raw array by the McShane Lipschitz extension, combine into a vector and average over global adjoint rotations to make it equivariant. It still agrees with the actual log on the prior-good set. Its mean under the invariant Gaussian is zero, since the adjoint-fixed subspace of $\mathfrak{su}(N)$ is zero. Gaussian Lipschitz concentration with the patch covariance gives an unconditional first-exit bound $C\exp(-c x b_h^2/M^h)$. This exponent is at least $c x b_*^2/n$ for every $h$. Union over the $O(n^3)$ tested rows in the nested ancestry. On no exit the final magnetic chord is at most four final link log caps, and the normalized mixed chord at most two site log caps. This proves the claimed bound for the actual nonlinear compact map.

The argument handles central background holonomy, not arbitrary noncentral exterior after conditioning. It does not replace the physical interacting reference by a bare Gaussian.

## Exact positive ordinary high-coordinate law

Let $z_i$ be real coordinates in a finite chart with independent standard Gaussian reference. The tilt can couple the coordinates. Consider the normalized density
$$
d\mu=Z_\mu^{-1}e^{-\frac12\sum_i z_i^2-R(z)}
\prod_i\chi_i(z_i)\,dz,
$$
on a product of intervals symmetric about zero, where $R$ is real $C^2$, the caps $\chi_i$ are even and log-concave, and
$$
|\partial_iR(0)|\le r,\qquad
\sup_z|\partial_{ij}R(z)|\le\epsilon_{ij},\qquad
\sup_i\sum_j\epsilon_{ij}\le\epsilon<1/2.
$$
Take symmetric majorants $\epsilon_{ij}$. This absolute-coordinate bound, not merely an unweighted spectral comparison, ensures dimension-independent center control.

Let $m_i=(\mathbb E z_i^2)^{1/2}$. Conditional integration by parts with $z_i$ gives, using $-\log\chi_i$ even convex,
$$
(1-\epsilon_{ii}) m_i^2\le1+r m_i+m_i\sum_{j\ne i}\epsilon_{ij}m_j .
$$
For hard symmetric boxes the boundary flux has the favorable sign; smooth convex vanishing caps follow directly. At the maximum $m_i$, this gives $\sup_i m_i\le C(1+r)$.

For the one-dimensional even capped Gaussian with density $p_i$, its Stein kernel is
$$
\tau_i(t)=p_i(t)^{-1}\int_t^{r_i}s p_i(s)\,ds,
$$
where $r_i$ is the upper endpoint. It is even and $0\le\tau_i\le1$, because $-p_i'(t)\ge t p_i(t)$ for $t\ge0$. Use $(\tau_ip_i)'=-t p_i$ in the actual tilted conditional density. The exact mean identity
$$
\mathbb E_\mu z_i=-\mathbb E_\mu[\tau_i(z_i)\partial_iR(z)]
$$
gives $|\mathbb E_\mu z_i|\le r+C\epsilon(1+r)$ even for a nonflat conditioned background.

The negative log density has Hessian at least $(1-\epsilon)I$ on the convex domain. Brascamp--Lieb variance under any linear tilt, followed by integrating the second derivative of the logarithmic moment, gives
$$
\mathbb E_\mu e^{\langle t,z-\mathbb E z\rangle}
\le\exp(\|t\|^2/[2(1-\epsilon)]) .
$$
Hard boxes follow by convex barrier approximation. If $T$ is a set of distinct coordinates with thresholds $b_i>r+C\epsilon(1+r)$, use each sign pattern and the optimal coordinatewise linear tilt. Union over signs proves
$$
\mu\{|z_i|\ge b_i\ \forall i\in T\}
\le2^{|T|}\exp[-(1-\epsilon)\sum_{i\in T}(b_i-r-C\epsilon(1+r))^2/2].
$$
There is no volume-dependent normalization loss.

## Ordinary static application

In the admitted ordinary fixed-pitch high chart of the actual regular program, tree gauge and active elimination leave a bounded number $D_M$ of independent physical real angles per new block, although the inherited positive row fibres may have many ancestors. At the actual shifted stationary point let $A$ be the positive high Hessian divided by its stiffness $\lambda=xk$. Use a local block-diagonal mass preconditioner $R_0$, with gauge-angle component $(I+M_v^*M_v)^{1/2}$ for normalized $M_v=(\operatorname{Ad}_{\Omega_v^{-1}}-I)/k$, and identity on normalized holonomy coordinates. The ordinary mass-slot gap and derivative graph bounds give $H=R_0^{-1} A R_0^{-1}$ spectrum in $[c_M,C_M]$ and a fixed exponential weighted resolvent bound. The latter follows by a small weighted commutator and a relative Neumann inverse. Hence the exact integral
$$
H^{-1/2}=\pi^{-1}\int_0^\infty t^{-1/2}(H+t)^{-1}\,dt
$$
is uniformly spatially localized in the admitted chart. The independent physical map $E=R_0^{-1}H^{-1/2}$ satisfies $E^*AE=I$. Put $y=y_*+Ez/\sqrt\lambda$; its determinant is a fixed normalization at the retained field. A sufficiently small prospective symmetric product cap on $z$ remains inside the actual admitted independent high-coordinate chart and preserves the exact low constraints.

On the ordinary analytic graph, the relative Hessian difference from its value at the stationary point is $O_M(\rho+P_x/(xk^2))$ in the mass-normalized fixed weighted norm, where $\rho$ is the small ordinary radius and $P_x=x^{o(1)}$ denotes the prior regular scalar bound. Thus in whitened independent coordinates it is bounded by the same small quantity with fixed constants. Each entry has a uniform additional $e^{-\mu d(i,j)}$ factor by applying the weight centered on its root. The absolute row sum of entry suprema is small because $D_M$ is fixed and spatial exponential sums converge. Any ordinary coarea gradient left outside the shifted stationary equation is of order $P_x/\sqrt\lambda$ in these coordinates. This establishes the hypotheses of the positive-law estimate on the admitted real product cap, whenever the existing ordinary graph bounds and literal real positive scalar/reference are valid. The contact positivity and reality checks are in [Wilson contact positivity](contact_positivity.md).

A true ordinary high annulus label at a distinct root requires at least one of its bounded number of standardized physical high slots to exceed $\sqrt\lambda r_{\rm inner}$, for an actual inner threshold inside this admitted outer chart. Write $b=\sqrt\lambda r_{\rm inner}$ and $m_*=r+C\epsilon(1+r)$. The joint estimate gives $(2D_M)^{|T|}\exp[-(1-\epsilon)(b-m_*)_+^2|T|/2]$, with the trivial probability bound when $b\le m_*$. For $b\ge 2m_*$ this yields a normalized bound $(2D_M)^{|T|}\exp(-c\lambda r_{\rm inner}^2 |T|)$ for a set of such distinct roots, after taking the finite union over slots. The bound is conditional on the actual retained field and real positive reference, with center measured relative to its actual shifted stationary point, not a bare Gaussian.

The ordinary graph and prospective common real product-cap replay are essential hypotheses. A historical nonproduct cutoff or uncharted hard field must remain in an exact separate complement. An absolute moment estimate on the signed density can transfer an upper numerator by Hölder, but cannot justify division by an uncontrolled signed normalization. These statements do not close that compact complement, periodic signed pressure, continuum spectral counting or efficient encoding.
