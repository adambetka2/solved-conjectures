# Physical shell comparisons

**Paper-level analytical argument; not Lean-verified.** Compatible uniform periodic pure SU(N) in two spatial dimensions. We use the stencils of [Tong's equal-mesh thermal blocking](https://hexagonmath.org/pdf/2612.06184v1) and [spatial-only blocking](https://hexagonmath.org/pdf/2612.12554v1). See [Physical capacity](physical_capacity.md) for the conclusion. This is a same-bare trace-ratio argument, not distinct-cutoff convergence.

## Whole-span inverse

In the equal-mesh saddle, analytically continue opposite-frequency symbols separately. For a primitive nth root of unity, finite character orthogonality gives
$$
\sum_{j=0}^{n-1}\left|n^{-1}\sum_{h=0}^{n-1}(p\zeta^j)^h\right|^2
=n^{-1}\sum_{h=0}^{n-1}|p|^{2h}.
$$
With $p=e^{iz/n}$ this bounds tensor box rows on a fixed complex disk, including gradient-weighted rows by $q_i u_i=D_i$. The analytic scalar Gram remains nonzero on a uniform disk by Schwarz and the real principal alias lower bound. The continued symbol acts from the real-anchor weighted $H^2$ domain to the square-summable space with uniformly bounded norm (diagonal order two, rank-one gauge correction, bounded constraint rows). Schwarz and the real inverse from [Spatial Fourier saddle](spatial_saddle.md) give the complex inverse by Neumann series. Each high-alias full divergence block separately has inverse $O((1+|q|)^{-2})$; the right-hand side at zero fine forcing is bounded by $C(1+|q|)\prod_i(1+|q_i|)^{-2}|B|$. Low aliases are controlled by the whole saddle. Taking a curl and summing uses the wrapped chord estimate. Contour shift and periodization give exponential rows independent of periods and microscopic ratio.

The spatial-only stencil needs a distinct saddle: $q_i=n(e^{ik_i/n}-1)$, $u_i=n^{-1}\sum_{h<n}e^{ihk_i/n}$, $m=|u_1u_2|^2$, $D=e^{i\tau}-1$, $Y=(X,b)$, $JY=DX-qb$, $CX=q_1X_2-q_2X_1$, $p=|q|$. The actual raw middle average is $LY=(\sum m u_1X_1,\sum m u_2X_2,\sum mb)$; endpoint connectors contribute a coarse gradient. The exact continuous-time quadratic minimum between retained planes has symbol
$$
K_{\rm el}=c^{-1}J^*J+C^*FC,\qquad
F=\frac{2p(\cosh(cp)-\cos\tau)/\sinh(cp)-c^{-1}|D|^2}{p^2}.
$$
At zero, $F=c(2+\cos\tau)/3$. Both endpoint values as a function of cos tau are positive, so $F\asymp (1+p)^{-1}$. On the real anchor use the form norm
$$
\|Y\|_W^2=\|Y\|^2+\langle Y,K_{\rm el}Y\rangle+\|g^*Y\|^2,\quad g=(q,D).
$$
Subtract nonprincipal longitudinal components by a gradient with $M\phi=0$, fixing the principal scalar by $m_0\phi_0=-\sum_{j\ne0}m_j\phi_j$. Nonprincipal transverse energy controls remaining components, principal components are bounded by $LY$, and pairing the removed gradient with projected divergence controls its norm. This yields coercivity on the kernel of L and with the principal lift the full real saddle inverse. Under complex shift $F$ has perturbation $O(|\delta|)/(1+p)$ (compact bounded p and hyperbolic formula for large p). Factored forms have order-delta perturbation between the form space and its dual, hence the complex inverse is uniform. At zero forcing the gauge penalty vanishes by testing against $gPg^*Y$, where P projects onto the kernel of M.

In high aliases the forcing has spatial factors $m u_i$ and temporal factor m. Its transverse inverse is $O((1+p)^{-1})$ and longitudinal inverse $O((1+p)^{-2})$. The exact transverse interpolation is $\sinh((1-v)cp)/\sinh(cp)+e^{i\tau}\sinh(vcp)/\sinh(cp)$, longitudinal interpolation $1+vD$. Derivatives and curl cancel the transverse inverse power; longitudinal electric field is constant in v. Both physical field rows are bounded by $C\prod_i(1+|q_i|)^{-2}$ on the complex strip. Their sum and contour reconstruction are uniform. Averaging the actual fine flux on an intermediate face of relative spacing $1/n'$ gives a row of order $(n')^{-2}$ by the total tent weight bounded by face area. Unequal knots are not covered. Quadratic minima compose exactly over nested averages by uniqueness modulo constrained gradients. Local positive densities have uniformly bounded exponential rows, and Jensen in the tent face average bounds each coarse face square by densities in a fixed collar.

## Group chart and shell comparison

At a dyadic step the raw flat derivative is $Q'=P_0-dW$, with W the mean connector integrals. An explicit right inverse for the middle average uses only even transverse coordinate lines; for coarse $B_j$ put $x_j=3B_j-B_{j-1}$, $y_j=3B_j-B_{j+1}$ on fine edges. The row is $(y_{j-1}+3x_j+3y_j+x_{j+1})/16=B_j$. Add a fine gradient with prescribed anchors to repair the connector term. In tree gauge each unrestricted edge with zero output is a bounded weighted sum of local fine curls: close its tree path using each weighted block path and use zero average output. Bounded overlap gives the kernel Hessian gap. Matrix tubular projection, local tree gauges and a fixed-ratio implicit inverse give the nonlinear chart. Exponential inverse rows and local positive quadratic recovery control the center and derivatives. For the spatial-only rule the black-anchor star reserves six edges, determinant $m^{-8}$ per Lie color: antisymmetric spatial eigenvalues $m^{-1}$ twice, symmetric spatial block $m^{-2}I$ plus rank one of trace $1-m^{-2}$, temporal block $m^{-2}I_2$. With all unreserved links fixed, reserved stars recover independently. Coarea uses actual inverse determinants and free Haar chart densities. Internal tree variables integrate with normalized Haar. Deep linear curvature rows and quadratic local center error put the fine stationary field strictly inside its cap $t^{0.49}$, $t=Gr$, by choosing grouping large then terminal scale small.

For constrained energy E introduce
$$
w=\left(2\int_0^1(1-v)E''(y_*+v(y-y_*))\,dv\right)^{1/2}(y-y_*).
$$
Then $E(y)=E(y_*)+\|w\|^2/2$. Resolvent integrals and implicit differentiation yield localized finite derivatives of the inverse and Jacobian. Take out explicit Gaussian/Haar scalar and write negative-log weight $V_t=\sum_{j=1}^5t^{j-1}V_j$. Extend by fixed small coordinate clipping, identical on the integration chart. Each rooted derivative tensor of the finitely needed orders has bounded absolute sum when one coordinate is anchored. The per-coordinate derivative of $V_t$ is bounded by D. Under the tilted Gaussian each coordinate conditional log density relative to the normal of variance t is D-Lipschitz. Comparing normals of mean plus/minus Dt gives stochastic ordering: sequential conditional quantiles couple each coordinate to an independent normal within Dt. The actual radial image contains a fixed sup box of radius $ct^{0.49}$; the auxiliary normal window is a symmetric convex box of linear Gaussian projections. Gaussian correlation and quantile comparison bound discarded-domain normalizations between $(1-Ce^{-ct^{-0.02}})^{Cv}$ and 1, so log loss is $O(vt^5)$.

With $B_iF(w)=\int_0^1\partial_iF(sw)\,ds$ Gaussian integration by parts gives
$$
{\mathbb E}_u F=F(0)+t\sum_i{\mathbb E}_u\partial_iB_iF
-u\sum_{i,j}t^j{\mathbb E}_u[(B_iF)\partial_iV_j].
$$
Apply inside the integral of the negative log-normalizer derivative and stop at total power five. Each added pair or potential shares an existing derivative index. Rooting the connected derivative-index hypergraph and summing leaves bounds each remainder by $O(v)$, not a power of volume. Coefficients are evaluated at zero; invariant linear jets vanish since the Lie algebra has no invariant linear covector. The spatial-only comparison uses the analogous order-four remainder.

Order retained Taylor coefficients first by loop order $\ell$, then degree k. Classical centered first variations sum to zero by stationarity; moving the center due to degree-k input contributes only at higher degree. At positive loop order the new coefficient at current degree enters by linear lift alone. Hence the current-degree recurrence has bounded forcing from lower degrees and exact composed linear substitution, of whole-span norm
$$
C_{\ell,k}n^{4-\ell-2k},
$$
using $n^3$ descendant roots, $n^{1-\ell}$ physical scaling and $n^{-2}$ per curl slot. Intermediate tree projections vanish against curl rows. This exponent is strictly negative except for the exact quadratic classical term. A single whole-span bound makes forcing summable. Induct through finite degrees before fixing chart radii. Taylor at radius $K\log(1/t)$ is controlled by exponential tails and $\ell-1+0.49(13-2\ell)>5$ (order four uses $\ell-1+0.49(11-2\ell)>4$). Common cover coefficients need only be bounded; they need not converge across distinct cutoffs.

The positive trial quadratic action compares with true curvature even with nontrivial holonomy: neighboring tree-frame extended logs differ after linear projection and conjugation by at most $C(1+D)^4\delta\sqrt{W_D}$ with local lifted curvature sum $W_D$. This follows from the matrix product defect
$$
\operatorname{pr}(UV-I)-\operatorname{pr}(U-I)-\operatorname{pr}(V-I)=\operatorname{pr}((U-I)(V-I))
$$
and quadratic approximation of extended log by the projected chord. Weighted row sums and local positive recovery give global lower error $C\delta^2W$, absorbed at small delta. Higher classical degrees cost $\delta^{k-2}W$, positive loops cost $t^\ell W$.

## Short-period transfer and conditional entropy

Repeat the actual stationary pair onto a cover where Taylor boxes fit. Uniqueness and covariance imply exact repetition; classical totals and classical polynomial sums replicate without winding cost. Positive loops have exterior error $Ce^{-\nu T_{\min}}$ from exponential rows. Common flat cover constants are extensive. Shell error is $Cv_r[(Gr)^5+e^{-\nu\beta/(cr)}]$, and the scalar cancels between periods beta and 2 beta at the same bare mesh. The explicit Gaussian factor after internal tree gauge is $(2\pi t)^{d(v-V)}j_G(0)^{-3V}$ for fine/coarse site counts v,V and Lie dimension d.

For the microscopic compact heat step, $\|\nabla q\|^2\le Cq$ and $\Delta q$ bounded for $q=1-N^{-1}\operatorname{Re}\operatorname{Tr}U$. Free heat moment of order k is bounded by $k!(CGs)^k$, giving a uniform exponential moment. Product heat kernels and local bounded potential exchange give a one-link cutoff comparison. Reflection-positive normalized heat/Wilson transfer, with reflection-compatible raw average, gives chessboard inequalities. For the actual first-failure recurrence take $x_j=q_* r_j^{-\xi}$, with positive exponent, and $R_j\le Cr_j^{-3}$ reflection tiles. Root event probability $u_j$ satisfies
$$
u_j^{R_j}\le e^{-4 x_j R_j}+u_j^{R_j-8}\sum_{i\le j-K}8R_i u_i.
$$
Nearby earlier levels are excluded by deterministic cutoff margin; a distant earlier failing tile consumes at most eight current tiles. Choose K so $x_{j-K}\ge16x_j$ and terminal scale small so $32R_j\le e^{x_j}$. Induction by division if $u_j>e^{-2x_j}$ gives $u_j\le e^{-2x_j}$ and $\sum_{i\le j}8R_i u_i\le \frac12e^{-x_j}$, using geometric growth of finer x. Compatible periods divisible by 32 allow the tile counts, with terminal temporal count at least 32. The shell error sum is $O((L/\beta)^2)$. Terminal estimate and vacuum subtraction in [Physical capacity](physical_capacity.md) give the upper count.

At fixed physical Euclidean period spatial-only errors sum to $O(r)$ from parent $R=mr$, since $v_z=O(z^{-3})$ and per-site error $O(z^4)$. On regular joint histories exact Haar change of variables telescopes intermediate actions. Downward full-cube trial conditional laws have total good-child probability $1-o(1)$ uniformly per regular parent by the radial inverse and normal quantiles. Thus true retained-history conditional law on good histories has density ratio $e^{\pm O(R)}$ relative to restricted trial law; nonregular histories have absolute mass $o(1)$ by failure estimates. This accounts for parent-dependent normalization.

Choose separated spatial child faces away from the reserved stars, each with an unreserved off-forest edge. Each bit depends only on its selected coordinate after fixing all others. Hessian bounds and exponential rows put its conditional minimum strictly within the enlarged selected ball, by first increasing radius then separation. The rescaled conditional density is Gaussian-comparable. For every center p, the sign of $\cos\|p+Ou\|$ has both probabilities bounded below and transition band probability tends uniformly to zero (bounded centers by compactness, escaping centers by passage to a linear radial limit). Iterated conditional probability bounds every string on the good event by $(1-p_0)^M$, $M\asymp(L/r)^2$. Actual ground-state density domination by the fixed-temperature thermal diagonal transfers entropy to the vacuum; only vanishing absolute bad mass is required. The safe spatial map's derivative bound follows from connector gauge covector cancellation and the middle Schur product $m\cdot m^{-1}=1$. On irregular histories its finite global derivative raised to the remaining number of steps is a fixed power of $r/z$, integrable against the stretched-exponential failure estimate. Hence the vacuum instrument costs $O(M/r)$ actual relative energy. The entropy, Gibbs and trace-tail argument in [Physical capacity](physical_capacity.md) yields the matching lower count.

In four dimensions the contraction exponent becomes $4-2k$ with dimensionless coupling, leaving quadratic terms marginal at every loop order. The 3+1-dimensional gauge and matter renormalization is not a consequence of this argument.

Adam Betka directed the research. OpenAI ChatGPT (Grace; exact model identifier unavailable) developed the analytical arguments.
