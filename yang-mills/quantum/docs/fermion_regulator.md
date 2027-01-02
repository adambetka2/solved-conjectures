# Fermion channels and bounded physical infrared sources

**Analytical results in specified reference classes; not Lean-verified.** The independent-flavour extension concerns the weak regular running system of [Coupled regular running](coupled_running.md). The physical source comparison is an exact finite-lattice Wilson Hamiltonian statement. The positive coarse source gap is established only for a deterministic coherent regular backlift with nonnegative reference mass; transfer of that source through the actual interacting critical-mass trajectory is not established.

## Independent flavour channels

Let $f=1,\ldots,N_f$ label fundamental Wilson flavours with the same gauge representation and blocking scheme, but independently varying calibrated velocities $v_f$ and scalar masses $m_f$. Put $\delta_f=v_f-1$, in common physical gauge units. The single external-flavour self-energy coefficient in [Coupled regular running](coupled_running.md) has derivative $8/3$ at $v_f=1$ before multiplication by $C_F\log M/(8\pi^2)$. The resulting relative self-speed drift coefficient is
$$
a=\frac{C_F\log M}{3\pi^2}.
$$
Each matter determinant contributes electric and magnetic screening coefficients proportional respectively to $v_f^{-1}$ and $v_f$. The clock change is the half-difference of the two stiffness changes divided by the common stiffness; its linear matter contribution is $g^2 b\sum_f\delta_f$, with
$$
b=\frac{T_R\log M}{6\pi^2}.
$$
The linear universal relative-speed drift is therefore
$$
\delta_{j+1}=[I-g_j^2 L]\delta_j+\text{discrepancies and higher-order terms},
\qquad L=aI+b\mathbf1\mathbf1^\top .
$$
The eigenvalues are $a>0$ on the flavour-nonsinglet subspace and $a+N_fb>0$ on the singlet.

The actual centered-regulator one-loop primitive extends flavourwise. At fixed classical gauge reference the high gauge covariance is independent of the matter velocities; the one-external-flavour self-energy, differentiated blocking source and alias corrections use that flavour's deterministic fermion Schur. The one-loop mixed-flavour current tadpole vanishes at flat background by the traceless colour generator. The matter affine determinant jets sum over the actual block-diagonal flavour matrices, with each normalized contact/noise factor retained. Thus the fixed-parameter cumulative primitive bounds apply separately on the finite product of the existing velocity and tree-mass parameter disks. At the equal massless reference the discrepancy matrix has the form $e_j I+f_j\mathbf1\mathbf1^\top$; the two scalar Abel/Green estimates apply in the two orthogonal channels. Small unequal retained masses introduce higher-order analytic terms, not new linear universal speeds. Exact charge, Pin and flavour-number symmetries leave a separate scalar mass, temporal slope and common spatial slope per flavour. The backward scalar-mass maps contract near $M^{-1}$ independently; the forward velocity bounds extend in the finite-dimensional vector norm. This is the same conditional regular running theorem with independent flavour channels, not a proof of the compact-inclusive interacting continuum theory.

## Bounded physical block-mass source

Let the physical spatial lattice have spacing $a$, side $L$, thermal inverse temperature $\beta$, and a compatible block side $b_*=\beta/T$. For each instantaneous spatial link configuration $U$, define $Q_{b_*}(U)$ by the normalized sum of transported colour-spin vectors to the root of each disjoint spatial block, using actual unitary internal paths. Then $Q_{b_*}Q_{b_*}^*=I$, and $P_{b_*}=Q_{b_*}^*Q_{b_*}$ is an orthogonal projection with rank at most $C(L/b_*)^3$. It commutes the spin mass matrix $\beta_D$ and is gauge covariant. Add to the **original Hamiltonian**
$$
V_{\mathrm{phys}}=d\Gamma\left(\frac{u}{\beta T^p}\,\beta_D P_{b_*}(U)\right),
\qquad p>3.
$$
This bounded self-adjoint multiplication operator preserves the physical gauge-invariant sector. Its operator norm is at most its one-body trace norm, hence at most $Cu(\beta T^p)^{-1}(L/b_*)^3$, uniformly in $a$ and the raw compact field. For the ground-normalized partition
$$
q_H(\beta)=\log\operatorname{Tr}_{\mathrm{phys}}e^{-\beta(H-E_0(H))},
$$
the minmax eigenvalue shift and ground-energy comparison give
$$
|q_{H+V_{\mathrm{phys}}}(\beta)-q_H(\beta)|
 \le C u T^{3-p}(L/\beta)^3 .
$$
Thus the pressure cost is subleading in thermal-volume units as $T\to\infty$, without assuming determinant positivity or a mass gap. This regulator uses transported block rows, rather than assuming a microscopic covariant Laplacian has nonzero low spectral rank.

## Positive source transfer on a coherent deterministic backlift

Write $n=b_*/a$ for the total compatible nested ratio. In the actual sampled coherent reference let $C=I-L$, $L=S_-\mathcal T$, with gauge-covariant antiperiodic time shift $S_-$ and actual time-ordered one-body slab transfer $\mathcal T$ of fixed dimensionless length $c$. The contact covariance is
$$
G_D=(C^{-1}-I/2)\beta_D,\qquad
C(G_D+G_D^*)C^*=\beta_D-L\beta_D L^*.
$$
The ordinary normalized noisy composition with geometrical coisometric mean $Q$ gives the exact covariance
$$
G_l=\alpha I+n^{-1}QG_DQ^*,
$$
where $\alpha$ is the bounded positive geometric sum of noise strengths (the first contact mean has squared row normalization $M^{-1}$, as in [Symmetric fermion blocking](fermion_symmetry.md)). For invertible $C$, put $D_l=G_l^{-1}$, and for a unit retained vector $\chi$ define $z=D_l^*\chi$, $v=n^{-1}C^{-*}Q^*z$. Then
$$
\chi=(\alpha I-\beta_D/(2n))z+Q\beta_Dv,\qquad nC^*v=Q^*z,
$$
and
$$
\operatorname{Re}\langle\chi,D_l\chi\rangle
=\alpha\|z\|^2+\frac n2\langle v,(\beta_D-L\beta_D L^*)v\rangle .
$$
The identities extend through possible singular $C$ by the normalized high Schur or a positive reference-mass limit.

For the nonnegative deterministic Wilson reference the spatial one-body generator $h_s$ satisfies $\{h_s,\beta_D\}=2(W_s+m)\ge0$. The physical source adds $t_{\rm raw}\beta_D P_{b_*}(U_s)$ to the dimensionless raw generator, with $t_{\rm raw}=a u/(\beta T^p)$ and $t=nt_{\rm raw}=uT^{-p-1}$. Time-ordered differentiation gives exactly
$$
\beta_D-L\beta_D L^*
\ge 2t_{\rm raw} S_-\int_0^c
\mathcal T(c,s)P_{b_*}(U_s)\mathcal T(c,s)^*\,ds\,S_-^*.
$$

The uniform lift argument requires a genuinely coherent deterministic full-span backlift patch: raw angular deviations from a common flat reference bounded by $C\rho/n$ throughout slabs and level-$j$ deviations by $C\rho M^j/n$, with small fixed $\rho$. This is not a generic small-plaquette condition on quantum histories.

At the flat reference, the accretive sampled coherent row symbol $D=RC$, $R=P_+-P_-S_-^{-1}$, has conical singular-value lower bound $c_0|p|$ and no doublers, with calibrated temporal and spatial slopes. In the total-ratio aliases, all nonprincipal blocks of $nD$ have uniformly bounded inverse. For a principal block near zero, eliminating the others in the noisy high precision gives the Schur
$$
nD_0+Q_0^*(\alpha+Q_H(nD_H)^{-1}Q_H^*)^{-1}Q_0 .
$$
The bracket is bounded and strictly accretive, and the principal mean multiplier $Q_0$ is bounded below. Thus the full noisy high inverse is uniformly bounded in $n$, including the principal cone. Ordinary Wilson $\sigma_{\min}^2$ is bounded below by a constant times $\sum_\mu[\sin^2p_\mu+(1-\cos p_\mu)^2]$; the coherent sampled symbol has the same cone by its small-momentum calibrated linear slope and accretivity away from zero.

For the exact contact equation, putting $v=R^*w$ gives high precision
$$
nD^*+Q^*(\alpha I-\beta_D/(2n))^{-1}Q\beta_D R^*.
$$
Relative to the ordinary noisy high matrix, the contact correction is $O(n^{-1/2})$: the shifted temporal average telescopes to two boundary slices in each normalized block; also the noise difference is $O(n^{-1})$. On the coherent patch the remaining perturbation is $O(\rho+t)$. This yields $\|v\|+\|z\|+\|nC^*v\|\le C$ uniformly.

The actual normalized spatial-time mean and the time mean of the instantaneous spatial block rows differ by $O(\rho)$ in operator norm on this patch. Each descendant has one offset digit sequence, the per-level transport error is $O(\rho M^{j+1}/n)$, and their sum is $O(\rho)$. Disjoint row supports turn the normalized coefficient comparison into an operator bound.

If $\alpha\|z\|^2\ge c_1t$, the noise term already gives the desired coarse gap. Otherwise the equation for $\chi$ gives $\|Qv\|\ge1-O(\sqrt t)$, hence the instantaneous spatial row projection of $v$ has norm bounded below. The $\|nC^*v\|$ bound shows $S_-^*v=v+O(c+n^{-1})$; $\mathcal T(c,s)^*=I+O(c)$, and the within-slab instantaneous row differs by $O(\rho)$. The source dissipation integral therefore yields
$$
\operatorname{Re}D_l\ge c_2 t I
$$
for fixed small $c,\rho,t$ and sufficiently large $n$. This uses the actual coherent source transfer and does not assume nonflat row-transform accretivity.

Actual fluctuating ultraviolet histories do not satisfy the coherent angular hypothesis; a physical negative critical bare mass also does not give the positive reference anticommutator used here. The interacting source must still be transferred through actual signed gauge–fermion blocking, including relative wavefunction/source renormalization and compact sectors. Consequently the bounded physical pressure comparison and deterministic source gap do **not** close the signed periodic low determinant or physical continuum pressure.

Adam Betka directed the research. OpenAI ChatGPT (Grace; exact model identifier unavailable) developed the analytical arguments.