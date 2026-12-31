# Buffered physical-probe preparation

**Unchecked analytical candidate in pure $2+1$-dimensional theory.** This is a more restricted question than the universal state register in [physical capacity](physical_capacity.md). It proposes a finite simulator of a fixed experiment composed of bounded, reflection-symmetric spacetime-block insertions in actual compact Hamiltonian paths. It is not a construction for ordinary instantaneous Wilson loops, all physical inputs, or interacting $3+1$-dimensional QCD. It relies on the thermal and vacuum-selection estimates discussed below; neither the full construction nor general-rank extension is independently verified.

## Operator and target

At each block step let $X$ be the transported weighted path average and $U_0$ the straight path. Use the globally smooth group-valued map
$$
Q(U)=U_0\exp\!\left[\theta(\|U_0^{-1}X-I\|^2)
  \log(U_0^{-1}P_G(X))\right],
$$
where $P_G$ is the nearest-point projection in a fixed tubular chart and $\theta$ has support strictly inside the chart and equals one on a smaller tube. Use $U_0$ outside. It is endpoint-gauge equivariant, including inversion under reflection, and agrees with raw averaging on the regular history; otherwise it is still defined. Its compositions at every scale make a fixed definition independent of accuracy.

At fixed physical scale $\ell$, take a bounded real reflection-symmetric mark $F$, for example $f(v(P_\ell)/\ell)$ on a coarse spatial plaquette of this spacetime block with $f(s)=s/(1+s)$. On a marked time slab with free buffer $d>0$ at each end, let $C_a$ be the ground-shifted middle insertion kernel obtained by integrating the actual compact Hamiltonian heat paths with mark $F$. Pointwise $|C_a(x,y)|\le K_{\rm middle}(x,y)$, by positivity of the pure-gauge heat paths. Reflection gives self-adjointness, and $\|C_a\|\le1$. The actual quantum operator is $B_a=e^{-dA_a}C_a e^{-dA_a}$. Products with heat intervals are exactly concatenated path marks. This definition is not an efficient implementation of the corresponding instantaneous laboratory probe.

The proposed end-to-end bound for a fixed finite protocol with these operators in a fixed physical box is $\operatorname{polylog}(1/\epsilon)$ total working memory (classical bits, logical qubits, ancillas and arithmetic precision), uniformly in the target fine spacing. The reference-grid size is polynomial in $1/\epsilon$ and its fine field need not be stored. Time remains quasi-polynomial, not polynomial. The following gives the construction under the explicitly stated multiscale inputs.

## Reference grid and nonstatic test

Use the regular-shell density comparison in [Tong's spatial-discretization analysis](https://hexagonmath.org/2612.06184v1). The candidate uniform-in-temperature comparison at aligned intermediate scale $b$ has variation error
$$
C\beta\left(b^2+b^{-4}(a/b)^{1/8}\right)+C e^{-c b^{-1/50}}
$$
for the block field after safe continuation, provided the required regular histories have been controlled uniformly. Taking an intermediate dyadic $b\asymp a_{\rm ref}^{1/64}$ gives error bounded by $C\beta a_{\rm ref}^{1/32}+C e^{-c b^{-1/50}}$ when comparing a reference mesh $a_{\rm ref}$ with a finer target. Shifted mark anchors are chosen on the common intermediate grid; all bounded mark words on aligned disjoint slabs are functions of this field. Total variation contraction therefore avoids a separate fine-mesh estimate for each word.

For arbitrary accuracy this step also needs uniform **fixed-volume vacuum selection** on the given trajectory, e.g. a positive spectral separation $\delta$ from the ground and uniform $Z_{\rm rel}(\beta_0)$, or an equally strong quantitative direct vacuum comparison. The [subsequent $SU(2)$ analysis](https://hexagonmath.org/2612.12554v1) reports a fixed-volume gap and an original-link circuit, not the compressed construction here. Its transfer to $SU(N)$ and the precise reference comparison are separate unchecked obligations. With such a vacuum estimate, for Euclidean words of duration $s$ and operator norm at most one, the difference between the normalized thermal trace and vacuum evaluation is bounded by $2Z_{\rm rel}(\beta_0)e^{-\delta(\beta-s-\beta_0)}$. Thus $\beta=O(\log(1/\eta))$, $a_{\rm ref}$ polynomial in $\eta$, suffice for word tolerance $\eta$. The regular-history induction must in particular be uniform for these logarithmically growing periods.

Nontriviality of the fixed-scale probe is another obligation. The candidate short-scale test uses the linear conditional shell comparison of actual regular histories, not a Gaussian simulator for finite $\ell$. The closed coarse spatial square kills the connector and gradient contributions. Its limiting normalized circulation covariance per color, in spatial dimension two, is proportional to
$$
\int_{\mathbb R^2}\frac{|J(q)|^2|\widehat w(q_1)\widehat w(q_2)|^2}{2|q|}
\int_{-c}^c\int_{-c}^c w_c(v)w_c(w)e^{-|T+v-w||q|}\,dv\,dw\ \frac{d^2q}{(2\pi)^2},
$$
where $J(q)$ is the oriented line integral of the unit square of the plane wave, $\widehat w(q)=(\sin(q/2)/(q/2))^2$, and $w_c(v)=(c-|v|)_+/c^2$. The integrand is integrable (the closed current vanishes at zero and the tent weights dominate the tails), positive on a nonempty open set, and strictly decreasing for $T>2c$. Hermite expansion of a nonconstant bounded function of squared Gaussian magnitude then gives a strictly decreasing two-point covariance. To transfer this calculation to actual fixed physical $\ell$ and the true vacuum, one needs quantitative errors for the nonlinear regular reconstruction and spatial averaging of the reflected slab words; an exponentially local shell row estimate permits dropping shells above $\ell^{1/2}$ and localizing remaining Gaussian noises to radius $\ell^{1/4}$ for the self-averaging step. The proposed endpoint is
$\langle\Omega,B(e^{-c\ell A}-e^{-2c\ell A})B\Omega\rangle>c_*>0$ uniformly fine at one fixed $\ell$. This would imply a nonzero bounded real-time commutator response by the Laplace sine identity $\int_0^\infty e^{-u}\sin(ux)\,du=x/(1+x^2)$. The actual-vacuum matching errors are not an established result in this PR.

## Buffered Gram computation and sparse likelihood correction

For the fixed bounded, heat-buffered operators, the Euclidean Gram construction in [PR #50](https://github.com/adambetka2/solved-conjectures/pull/50) uses polynomial approximations in $e^{-\tau A}$ with dyadic $\tau\asymp1/\log(1/\epsilon)$. For fixed pulse count and times, the candidate degree and matrix count are polynomial in $\log(1/\epsilon)$, with word accuracy $\eta=\epsilon^C$. The Gram data are vacuum words, not inputs supplied by a state oracle. Their estimation is the classical bottleneck.

In the regular shell integration $u\to U=lu$, let $t=Gu$. Its exact fiber scalar takes the form of a stationary density times a tilted Gaussian integral times a regular-window ratio. In the source expansion the smooth tilted integral has a rooted logarithm remainder of size $O(t^5)$ per cell after subtracting the low-degree polynomial. A bounded local score representation of that remainder uses the identity
$$
\mathbb E_\nu h=h(0)+t\sum_i\mathbb E_\nu\partial_i B_i h
 -s\sum_{i,j}t^j\mathbb E_\nu[(B_i h)\partial_i V_j],
\quad B_i h(z)=\int_0^1\partial_i h(vz)\,dv ,
$$
for the tilted centered Gaussian with tilt parameter $0\le s\le1$ and perturbations $V_j$. This is ordinary Gaussian integration by parts. Expand branches only while the total power is below five, retain the first-stopped expectations, and assign each nonempty branch to its first pair site. At most five pairs use at most ten derivatives. The proposed rooted exponential derivative bounds, with one additional derivative in reserve, give bounded stopped scores $R_{u,z}$ after division by $t^5$, and exponential tails when cutting off their attachment indices. Deterministic Taylor remainders for the stationary density require the same localization and sufficient powers of the regular cap; constant parts cancel in the likelihood ratio. The exact window ratios and irregular histories cannot be silently discarded.

Let $S$ be the terminal coarse mesh, with $S^{-1}\asymp[\log(\beta/\eta)]^{50}$. For a candidate regular reference history the smooth log likelihood correction is
$$
\Delta=\sum_{u,z}t_u^5\,\mathbb E R_{u,z},\qquad |\Delta|\le B_0=C\beta S^2 .
$$
This follows from the volume count $O(\beta u^{-3})$. Sample a shell/root proportional to its coefficient $t_u^5$, evaluate the corresponding random stopped score, and rescale to a variable $Z\in[-B_0,B_0]$ with $\mathbb EZ=\Delta$. If the local score construction holds, there is an exact acceptance coin: draw $K\sim{\rm Poisson}(2B_0)$, draw independent scores $Z_j$ conditional on the candidate, and accept if each coin with probability $(B_0+Z_j)/(2B_0)$ passes. The probability of acceptance conditional on the candidate is $e^{\Delta-B_0}$. This follows by the Poisson generating function, with mean acceptance at least $e^{-2B_0}$. Thus one need not store or sum all local fine-grid scores. All query locations and the independent auxiliary variables can be selected before generating a candidate history; truncate $K$ with error at most $\eta$. Projection of bad-chart histories and the true conditional window factors must be charged separately to a genuine $O(\eta)$ error.

## Local-query workspace

Each preselected root is needed only in a neighborhood of radius polynomial in $\log(N_{\rm ref}/\eta)$ if the rooted locality estimates hold. Plan all its ancestor neighborhoods before sampling: a child ball of radius $R$ projects to a parent ball of radius at most $R/l+C\Lambda$ with $\Lambda=\operatorname{polylog}(N_{\rm ref}/\eta)$. At each level only a polynomial in the logarithm number of cells is needed, even after merging overlapping boxes. Generate one shared fresh Gaussian noise per required coordinate and timestep, coupling to the conceptual full-grid sampler through these same noises. No random-access tape, supplied microscopic state, or uncounted stored random field is necessary.

For the conditional smooth tilted Gaussian, in rescaled variable $z=w/\sqrt t$, the Euler update is
$$
z_{j+1}=(1-\delta)z_j-\delta s\sqrt t\,\nabla V_B(\sqrt t z_j)+\sqrt{2\delta}\xi_j.
$$
The candidate exponentially weighted Hessian bound is $\sup_i\sum_j e^{\gamma d(i,j)}|\partial_{ij}V_B|\le C$. At small enough $t$, couple a local and conceptual full draw with shared noises. Away from the patch exterior, their component error satisfies
$$
e_{k+1,i}\le(1-\delta)e_{k,i}+
  \delta t C\sum_j e^{-\nu d(i,j)}e_{k,j}+
  C\delta\sqrt t\,(e_B+e^{-\nu d_i}),
$$
where $e_B$ is the local background error, and $d_i$ is the distance from the included exterior. Here $k$ denotes the Euler step and $j$ the coordinate index. With uniformly sub-Gaussian coordinate tails (bounded perturbing force in the Euler recursion), the barrier $C e_B+CM e^{-\gamma d_i}$ is stable, with $M=O(\sqrt{\log(N_{\rm ref}/\eta)})$ on a failure event of probability $O(\eta)$. The factor $tC_\gamma$ is chosen $<1/2$. Matched-background locality of the nonlinear stationary chart, reconstruction and root scores, with polynomial losses in inverse scale and prescribed working precision, must also be verified. After $O(\log N_{\rm ref})$ levels log-polynomial margins and precision suffice in this proposed comparison. Finite-bit generation uses truncated Gaussian coordinates and Lipschitz comparison, not total variation between continuous and discretized draws.

Terminal Haar rejection costs at most $\exp(C N_S\log(2+S^{-1}))$ in the proposed positive regular measure, with $N_S=O(\beta S^{-3})$. Therefore the overall candidate time bound is
$$
\exp\!\left[C(1+\log(1/\epsilon))^{151}\log(2+\log(1/\epsilon))\right]
\operatorname{poly}(1/\epsilon)
$$
for fixed protocol parameters, and the proposed stored data (terminal field, local boxes, root tensors, counters, finite Gram matrices) occupy $\operatorname{polylog}(1/\epsilon)$ total space. The coarse terminal rejection cost is emphatically not an efficient polynomial-time preparation theorem.

The coupled path law in this argument is the actual compact pure-gauge law if all the enumerated comparisons are established. The outstanding verification includes the uniform growing-period reference estimate, fixed-volume vacuum selection, the full smooth remainder locality and finite-bit sampler error, and the $SU(N)$ conditional chart transfer. These are unchecked analytical candidates, not solved conjunctions of constant memory, efficient evolution and efficient oracle-free preparation. There is no 3+1-dimensional matter result in this note.

Adam Betka directed the research. OpenAI ChatGPT (Grace; exact model identifier unavailable) developed the analytical arguments.
