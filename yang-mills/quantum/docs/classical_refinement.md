# Regular classical refinement

**Analytical result in the regular classical chart; not Lean-verified.** The construction treats the actual continuous-time Wilson classical action, sampled at a sufficiently small fixed time aspect, followed by centered discrete $4$-dimensional blocking. The bounds below are for each fixed $SU(N)$ and compatible periods. The nonlinear induction uses the local seam-gauge and calibrated graph estimates specified below. A constrained local minimum is not a global compact minimum or a quantum partition-function estimate.

## Continuous slab and the scalar reference

Write $s=t/c\in[0,1]$ in a slab of fixed dimensionless length $c$. Let $U^-,U^+$ be the spatial endpoint links and $W_x$ the sampled temporal transporter. In the lower frame set
$$
\bar U_e=W_xU_e^+W_y^{-1},\qquad
Z_e=\log((U_e^-)^{-1}\bar U_e),\qquad
q_e(s)=U_e^-\exp(sZ_e)\exp v_e(s),\quad v_e(0)=v_e(1)=0.
$$
The classical rate function, up to the fixed calibrated metric factors, is
$$
S=\frac1{2c}\int_0^1\sum_e|q_e^{-1}q_e'|^2\,ds+
c\int_0^1\sum_pV_W(q_p)\,ds.
$$
The Maurer velocity is $\operatorname{Ad}_{e^{-v}}Z+J(v)v'$, with $J(0)=I$ and $J$ analytic. Inverting the principal kinetic matrix $J^\sharp J$, the exact Euler equations have Dirichlet form $-v''=K(v,v',Z)+c^2M(q,v)$. Here $K$ is local and at least quadratic about zero, while $M$ is the actual finite-stencil magnetic force. The Dirichlet Green operator on $[0,1]$ is bounded $C^0\to C^1$. Taylor-expand in the finitely many local $v,v'$ arguments at fixed radius. Substituted coefficients attach their connecting supports; the absolute local graph sum is convergent when the correction norm is small. The residual is bounded by $C((\delta+r)^2+c^2(\delta+r))$ and the Lipschitz bound is $C(\delta+r+\|v\|+c^2)$, where $\delta$ bounds the endpoint curvature and $r$ the complex link tube. First choose $c$ small and then the radius. The resulting Picard series is the actual stationary branch. Dirichlet Poincaré and the kinetic Hessian give strict positivity for zero-endpoint variations.

At flat fields its Hessian is precisely the free transverse oscillator and longitudinal electric interpolation, not a Gaussian replacement of the nonlinear action. In linear slab notation, $X=X_0+v$, $X_0=(1-s)A^-+s(A^+-d_s a_0)$,
$$
v=-c^2(-\partial_s^2)^{-1}d_s^\sharp d_s(X_0+v).
$$
Neumann expansion in a fixed exponentially weighted spatial row and $C^1$ time norm gives $v,v'$ as curvature-input rows, since $d_s^2=0$. The exact electric field is the sampled temporal curl plus $v'$, and the magnetic field is the linear interpolation of spatial sampled curls plus $d_s v$. The positive sum of their squared norms is a local-density representation of the exact quadratic action. Endpoint trace and Cauchy–Schwarz bound sampled curls by integrals of these rows on a fixed collar.

## One-offset constrained Fourier saddle

For the actual odd centered all-shortest-contour map in four sampled coordinates the ordinary scalar mean uses **one uniform centered offset**, not the tent (two-offset) symbol of a different map. Internal connector derivatives are a coarse gradient, removed in the quotient. For total ratio $n$ and coarse frequency $\theta$, let $p_i=\exp(i(\theta_i+2\pi a_i)/n)$, $q_i=n(p_i-1)$, $v_i=n^{-1}\sum_{l=0}^{n-1}p_i^l$ (centered phases inserted consistently), and $m_a$ the product of the centered offset multipliers. The ordinary output is the line mean $L_iA=\sum_a m_av_i A_{ai}$, with $q_iv_i=e^{i\theta_i}-1$ up to the common centered phase. Centered base-$M$ digits and concatenation of the lines give exact nesting. Write $M_s\phi=\sum_a m_a\phi_a$. The free action is a uniformly elliptic transverse curl form $K$. Its sampled electric weight is $c^{-1}$ and its spatial curl weight is the actual oscillator weight, positive for small fixed $c$.

Use the smoothed divergence gauge $h_a=m_a^\sharp/(1+Q_a^2)$, $Q_a=|q_a|$, and $P_h$ orthogonal projection perpendicular to $h$ on the real slice. The normalized saddle is
$$
\begin{pmatrix} K+qP_hq^\sharp&L^\sharp\\ L&0\end{pmatrix}.
$$
This is the actual constrained physical quotient: a gauge correction with $M_s\phi=0$ can set $q^\sharp A=h\xi$, by $\phi_a=(h_a\xi-q_a^\sharp A_a)/Q_a^2$, choosing $\xi$ from the positive sum $\sum_a |m_a|^2/((1+Q_a^2)Q_a^2)$. At the zero mode choose $\xi=0$ and use the unconstrained constant scalar for the mean. Thus adding the divergence penalty does not change the constrained curl minimum. The principal alias has uniform lower multiplier and the other folded frequencies have a positive lower bound. Decompose each $A_a$ into transverse and longitudinal components; the output equation bounds the one remaining longitudinal component, using $Lv q$ and the positive sum above. Near the principal zero mode first estimate the nonprincipal components and then use the principal output constraint. This gives a uniform $H^1$ coercivity estimate on $\ker L$. In the saddle equation invert the diagonal $K+qq^\sharp$ on $Q_a\ge1$; $qh$ has bounded $\ell^2$ norm and the multiplier is bounded by the principal right inverse. The resulting inverse maps $\ell^2$ forcing to $H^2$ uniformly in $n,\theta$.

The same estimate holds in a fixed complex strip using sharp adjoints (opposite Fourier exponents) and the uniform real inverse and Neumann perturbation. Orthogonality of offset sums gives the bounded $\ell^2$ rows, including $qh$. For zero fine forcing, the diagonal equation gives
$$
 |A_a|\le C |B|(1+Q_a)^{-2}\prod_i(1+|q_{ai}|)^{-1}.
$$
Grouping by maximum folded alias $k$ reduces the absolute derivative and $\gamma$-Hölder sum to $\sum_{k\ge1} k^{-2+\gamma}(1+\log k)^3<\infty$ for $\gamma<1$. Fourier contour shift gives exponential coarse-block rows. In physical angular coordinates the deep angle row is $O(n^{-1})$, curl row $O(n^{-2})$, and curl differences have the stated Hölder gain. Rows annihilating coarse gradients can be expressed in coarse curls by one common linear tree filling: each selected face is joined to its root by paths of linear length, with polynomial count paid by the exponential reserve. Jensen for the one-offset face flux (area $n^2$, normalized offset count $n^4$) gives local positive-density recovery of a coarse curl from a fixed physical collar. Assigning the actual microscopic positive electric and magnetic rows to their coarse root yields a uniform coefficient norm, since $n^4$ rows of size $n^{-2}$ are squared.

For the actual internal-tree high tangent, let $J$ send an ordinary constrained cochain to its free tree coordinates by the connector root-gauge correction and let $T$ reconstruct the tree tangent. $J$ removes the constrained pure gauges and is onto, using the scalar mean lift. If $S$ denotes the upper-left block of the normalized ordinary saddle inverse, testing the gauge-removed stationary equation against ordinary lifts of all tree tangents gives the exact formula
$$
 A_{\rm high}^{-1}=M^2 J S J^* .
$$
All adjoints here are in original unweighted angular coordinates. In a unitary four-dimensional Bloch transform the constraint normalization is $ML_{\rm physical}$; rescaling that constraint does not change $S$ on zero-output forcing. The $M^2$ is the kinetic scaling. Tree paths, the finite distinguished crossing derivative and block row/column conversion cost only powers of $M$; the coarse exponential rate is fixed. This corrects the literal use of a tent multiplier for the centered 4D map. It does not change the separate 2+1 tent construction.

## Canonical quadratic reference and cubic remainder

Let $Q_j$ be the exact nested free quadratic minimum, and choose its positive covariant completion $Q_j^{\rm cov}$ from the above local curvature rows. Transport coefficients have a fixed larger analytic radius, since their length costs are paid by the exponential reserve. Suppose a regular classical effective action is
$$
 E_j=Q_j^{\rm cov}+U_j,\qquad
 \|U_j\|_{\mu,\rho}\le A\rho^3 ,
$$
where every scalar graph vertex of $U_j$ is invariant and its individual flat jets through degree two vanish. The norm is a rooted sum of $e^{\mu|X|}$ times sup on the fixed compact-relative holomorphic link tube. Repeated traversals of a short transport word do not enlarge its true support or require an absolute word expansion.

The free tree lift has a local base obtained by truncating the curvature-input correction row at coarse distance $C_0\log M$. For a fine connected hull of size $\ell$ its actual base support has size at most $C\log^4 M(1+\ell/M)$, by segmenting a traversal of length $O(\ell)$. Linear truncation errors are polynomial in $M$ times $e^{-c C_0\log M}$. Use the actual connector seam gauge: subtract the root connector average and internal tree gradients. The free fine relative link derivative after this gauge is $O(M^{-1})$ and its curvature derivative $O(M^{-2})$. Local holomorphic nonlinear derivatives at fixed $M$ perturb the estimates by $O(C_M\rho)$; choose $\rho$ small after $M$. The same bounds hold on independent high-coordinate marks of radius $r_v=\rho M^{-k}$ for fixed sufficiently large $k$. The proof gauge is used for the analytic norm only: equality on the small complex germ and analytic continuation show that the underlying vertex depends only on its actual support. For a short lifted hull the additional tree gauge path stays in the tube, since its complex departure from the compact tree gauge is $O(\ell\rho/M)$.

In the stronger output exponent $K_0\mu$, a multivariate Cauchy expansion about the local base and high correction of norm $\tau$ has factor
$$
 \exp(K_0\mu C\log^4M(1+\ell/M))(1-C\tau/r_v)^{-CM^4\ell}.
$$
Choose $M$ large, $\mu\asymp(\log M)^{-4}$ once, and $\tau=c\mu r_v M^{-4}$. This leaves a fixed positive fraction of the incoming exponential reserve. Terms attach the actual selected high correction supports, not an enclosing Picard ball. Calibrate all primitive flat force rows by the same linear root filling, so aggregate cancellations survive curvature conversion. The reference force residual is bounded by $M^C e^{-cC_0\log M}\rho+C_M\rho^2$ and the difference of its derivative from the path-covariant flat Hessian by $C_M\rho$. The cubic force and its derivative are $O(C_M A\rho^2)$ and $O(C_M A\rho)$ by the independent marks. The high inverse above and its covariantized Neumann correction therefore give a contraction on the graph ball $\tau$. The covariantized positive high Hessian retains a gap: path-covariantize the flat square root of the Hessian minus half its gap and bound the local product defect by curvature and weighted path tails.

Choose $C_0$ to beat the fixed polynomial linear factors, then $M,\mu$, then the amplitude $A$ below and finally $\rho$. These choices are independent of depth. Starting the convergent marked Picard series at zero proves the regular stationary equation. Each correction term vanishes at least linearly at flat. The exact envelope
$$
 F(Q_j^{\rm cov}+U_j)-F(Q_j^{\rm cov})=\int_0^1 U_j(Y_s)\,ds
$$
now applies to the actual small stationary branches. On short hulls $\ell\le C\mu^{-1}\log M$, all marked fine curvature is $O(\rho/M^2)$. The local tree-gauged links are $O(\ell^2\rho/M^2)$, giving a cubic gain $C\ell^6 M^{-6}$ before Cauchy summation. Long hulls spend the remaining exponent. Assign each scalar coefficient to the ancestor of its original root, so there are exactly $M^4$ fine roots (fixed orientation multiplicity), not an additional power of $M$. The contraction factor is at most $C M^{-2}\mu^{-C}+CM^{-6}<1/2$. This uses the actual local seam and calibrated marked estimates just described.

## Exact elimination of a zero-Hessian pair remainder

Compute the reference-only $F(Q_j^{\rm cov})$ at a fixed larger radius independent of $A,\rho$. Its flat Hessian is exactly $Q_{j+1}$. Subtract each primitive constant (aggregate zero), and extract primitive second jets in the common linear curvature filling. The invariant first jet vanishes for the simple Lie algebra. The resulting translation-invariant real pair kernel $R$ satisfies
$$ d_1^\sharp R d_1=0.$$
Reflection compatibility excludes the constant wedge tensor: a bilinear on two-forms vanishing on all pairs $k\wedge A,k\wedge B$ is a multiple of wedge into the volume form, and changes sign under a coordinate reflection. Hence $R(1)=0$. This is an essential hypothesis, not a consequence of the periodic curl Hessian alone.

For Laurent variables $z_i$, put $q_i=z_i-1$ and define the divided difference $D_i f=(f-f|_{z_i=1})/q_i$. The contraction Koszul complex $\partial=\sum q_i\iota_i$ has homotopy $e_i\wedge D_i$, with anticommutator $I-P_i$ (the coordinate evaluation projection on components lacking $e_i$). The product homotopy gives local primitives for positive-degree cycles. Difference quotients have polynomial path count and fixed exponential reserve; they reduce vanishing order at $1$ by at most one. Apply first to $R d_1$ using negative-exponent contraction to obtain $d_2^\sharp U=R d_1$. Then $U d_0$ is a cycle with primitive $z_0$ vanishing at $1$; write $z_0=V d_0$ by coordinate telescoping. Subtract $d_3^\sharp V$ from $U$, apply the positive-exponent row homotopy to factor the result through $d_1$, and factor the remaining $R-d_2^\sharp T$ through $d_2$. Hermitian symmetrization gives
$$ R=d_2^\sharp T+T^\sharp d_2 $$
with exponentially local coefficients, without division by a Laplace symbol.

In the actual compact regular chart this is an **exact cubic rewrite**. Each difference of two transports along equal-endpoint lifted paths is the sum of adjacent-step swaps, each inserting $U_p-I=F_p G(F_p)$ with $G$ entire and $F_p=\log U_p$. Pair it with two curvature factors. The exact six-face cube identity gives $\prod_{i=1}^6\exp X_i=I$ for the oriented transported face logs. With $E_i=e^{X_i}-I$ it yields
$$
 \sum_i X_i=-\sum_i(E_i-X_i)-\sum_{|I|\ge2}\prod_{i\in I}^{\rm ordered}E_i .
$$
Every term on the right has degree at least two; replacing the canonical divergence by this expression inside the pair factorization gives individually invariant cubic vertices. Path and cube terms have bounded linear support inflation and polynomial count; strong-to-final exponent reserve absorbs it. This eliminates the unwanted quadratic wrapper, not merely its pointwise size. Other reference-only primitive remainders are cubic by their outer-radius Taylor estimate.

The actual initial slab stationary energy initializes this class by the same flat-Hessian extraction and exact cubic rewrite. Consequently
$$ \|U_{j+1}\|_{\mu,\rho}\le \theta\|U_j\|_{\mu,\rho}+C_M\rho^3,\quad\theta<1,$$
with fixed radius and geometric exponent and $A$ chosen to dominate the forcing. The regular branch can be back-lifted at every finite nested refinement: real curvature shrinks by $C'/M^2<1$ each step (not an exact interacting $n^{-2}$ law), the nested stationary equations compose and positive high Hessians/Schur complements give a strict local minimum of the original constrained classical action. This does not control its rough global competitors.

## Smooth compact extension

A generic cubic local holomorphic vertex admits a real smooth extension with the same support. Let $K_X$ be the compact set of restrictions of regular real fields, invariant under endpoint gauges, and let $\chi_X$ be the indicator of a small product-metric neighbourhood of $K_X$ convolved with a tensor product of central smooth normalized group kernels. Choose radii so $\chi_X=1$ near $K_X$, and its support lies strictly within the vertex's holomorphic tube. The extension $\tilde f_X=\chi_X f_X$ is globally smooth and gauge invariant. For a fixed derivative order $k$, the per-coordinate mixed derivative bound is $C_k b_X\rho^{-k}$, where $b_X$ is the original tube norm. Indeed differentiate the normalized product convolution or use local Cauchy estimates; undifferentiated kernels have $L^1$ norm one. The support remains $X$.

On any real compact field, tree gauge on a lifted connected hull and unitary product telescoping through elementary faces give link chords at most $C\ell^2\max_{p\in {\rm box}(X)}\sqrt{q_p}$. If these are small compared to $\rho$, the cubic radial estimate applies; otherwise use $b_X$. In either case
$$
 |\tilde f_X|\le C b_X \ell^4\rho^{-2}\max_{{\rm box}(X)}q_p.
$$
Summing uses polynomial filling-box incidence and the exponential reserve, giving $|\tilde U|\le C_\mu A\rho W$ for $W=\sum_p q_p$, together with exponentially local mixed derivative rows. Positive local recovery from $Q_j^{\rm cov}$ plus a fixed hard-collar penalty then supplies a globally coercive positive auxiliary extension after reducing $\rho$. This smooth extension agrees with the regular germ but is **not holomorphic through the hard cutoff**. It is not a statement that the actual compact projective law equals that auxiliary reference.
