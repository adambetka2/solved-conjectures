# Terminal gauge pressure

**Analytical result independently reviewed on paper; not Lean-verified.** Actual pure compact SU(N) periodic spatial Wilson Hamiltonian, dimension $d=3$ (the argument also applies in $d=2$), normalized Haar, fixed dimensionless inverse temperature $T>0$. Take the spatial thermodynamic limit before weak coupling or sufficiently large compatible boxes as specified below. The actual absolute pressure density tends to that of the transverse harmonic lattice gas:
$$
\lim \frac{1}{V}\log Z_g(T)=-D(d-1)\int_{[-\pi,\pi]^d}\log[2\sinh(T\sqrt{c_ec_mc_\rho\lambda(k)})]\,\frac{d^dk}{(2\pi)^d},\quad
\lambda(k)=4\sum_i\sin^2(k_i/2).
$$
Here $c_\rho$ relates the representation chord quadratic norm to the electric Lie metric, $D=\dim SU(N)$, and $V$ is spatial volume in sites. The actual vacuum-subtracted pressure tends to the corresponding Bose pressure. The estimates below allow $T$ growing by any fixed power of $1+\log(1/g)$ with compatible sufficiently large blocks; the error can be made $o(T^{-d})$. This is a terminal weak-coupling theorem, not the physical $T=\beta/a$ theorem for the microscopic Hamiltonian. For comparison see Chatterjee's [Euclidean free-energy weak-coupling result](https://arxiv.org/abs/1602.01222), with different geometry and no quantum thermal trace.

## Actual sampled partition

Use [Temporal transfer](temporal_transfer.md) with no matter. Write $L_g=1+\log(1/g)$, choose $n=T/\tau$ and $\tau$ inverse-polylogarithmic sufficiently small that sampling error per volume is $o(1)$ (or any desired inverse-log power when $T$ grows polylogarithmically). The sampled physical trace is the integral over spatial and temporal Haar links, each mixed plaquette weighted by actual heat kernel $K_{c_e g^2\tau}$ and each spatial plaquette by Wilson magnetic weight $\exp(-c_m\tau W/g^2)$. Inserting commuting gauge projection at every sample is exact by idempotence; the integral is gauge invariant at every spacetime vertex.

Cut spatial lattice into open cubes of side $R$, retaining periodic time of $n$ samples. Choose $R$ a sufficiently large fixed power of $L_g$ (e.g. power eight for $n=O(L_g^4)$ at fixed $T$). For $b=R^d$, $e=d(R-1)R^{d-1}$, fix a spatial axial tree independently each slice and a temporal tree of roots, leaving one root holonomy $H$. There are $e-b+1$ selected independent actual spatial plaquettes per slice, from the axial triangular sweep, and $b-1$ selected mixed plaquettes along tree edges, which recover temporal links by tree recursion (spatial tree links have been set to identity). The resulting $ne$ independent plaquette variables $P$ and single $H$ have normalized product Haar. At $P=I$ all actual plaquettes are identity for every $H$. Other words are products of polynomially many selected factors and conjugations by $H$; all tree integrals equal one.

## Uniform Gaussian comparison on the polylog block

Use $P=\exp(g y)$ and cutoff $\delta=g^{1/4}$ for the maximum chord of $P$. On that chart actual plaquette logarithms are small by word length times $\delta$. Their quadratic approximation errors are bounded in squared norm relative to the linearized action by $\varepsilon_g=\operatorname{poly}(R,n,\tau^{-1})\delta=o(1)$: the selected plaquettes alone give linearized lower bound $c\tau\sum|\log P|^2$, and the word Taylor remainder has norm at most $\operatorname{poly}(R,n)\delta\|\log P\|_2$. Uniform compact heat kernel parametrix in the common small normal chart gives
$$
K_{c_e g^2\tau}(\exp\xi)=
j_G(0)^{-1}(4\pi c_e g^2\tau)^{-D/2} e^{-|\xi|^2/(4c_e g^2\tau)}
(1+O(|\xi|^2+g^2\tau)).
$$
The $ne$ heat prefactors exactly cancel the $ne$ independent Haar factors $j_G(0)g^D$; remaining prefactor is $(4\pi c_e\tau)^{-Dne/2}$. The Haar Jacobian and coefficient error cost $o(b)$ in log integral even for polylog $n,T$. Uniformity in $H$ uses bounded adjoint transports and exact independent plaquette lower bound. If a selected chord exceeds $\delta$, the global heat Gaussian upper and magnetic positivity bound that contribution by $\exp[-c\tau\delta^2/g^2+Cne(\log(1/g)+\log(1/\tau))]$, negligible relative to the Gaussian normalizer lower $\exp(-\operatorname{poly}(L_g))$. Gaussian precision upper polynomial and lower $c\tau$ also make the Gaussian chart truncation negligible. Thus the small-field linearized Gaussian integral gives the actual block log partition up to $o(b)$; by selecting larger fixed powers of $L_g$ all sampling, coefficient and subsequent boundary errors can be made smaller than any fixed inverse-log power per site.

## Determinant at temporal holonomy

At the linear level change from independent plaquette variables to the tree-gauged spatial links $a_t$ and root-pinned relative temporal link logarithms $\alpha_t$ by determinant-one triangular variables. With $d_s$ spatial gradient on scalars and curl on links, the quadratic action is
$$
\sum_t (4c_e\tau)^{-1}\|a_{t+1}^{\rm twist}-a_t-d_s\alpha_t\|^2
+c_m c_\rho\tau\|d_s a_t\|_{\rm curl}^2.
$$
Only the temporal seam is twisted by $\operatorname{Ad}H$. Integrate the Gaussian $\alpha_t$, eliminating the longitudinal part of the spatial difference, to obtain $(4\pi c_e\tau)^{D(b-1)/2}(\det d_s^*d_s)^{-D/2}$ per slice (root pinned). The change from tree-complement $a_t$ to its transverse orthogonal projection has Jacobian inverse exactly $(\det d_s^*d_s)^{D/2}$: the original gradient+tree-complement parametrization has determinant one by the unimodular tree gradient submatrix, and the orthogonal gradient parametrization has that square-root determinant. Cancellation leaves only the transverse heat prefactor.

On a simply connected open cube the transverse curl spectrum $\lambda$ is positive. For a temporal adjoint eigenphase $\theta$ the oscillator temporal determinant, with heat normalization, is $2(\cosh(2n\operatorname{arsinh}(\tau\sqrt{c_e c_m c_\rho\lambda}))-\cos\theta)$, minimized at $\theta=0$. One uses the inverse square root in the corresponding real oscillator grouping (complexification trace counts the real multiplicities). Therefore the block Gaussian partition at arbitrary $H$ is bounded above by its untwisted value. For the lower restrict the single $H$ to a ball of radius $g\sqrt\tau$ about identity; log Haar loss $O(\log(1/g)+\log(1/\tau))$, log determinant variation negligible by polynomial inverse bounds. The untwisted oscillator partition is $[2\sinh(n\operatorname{arsinh}(\tau\sqrt{c_e c_m c_\rho\lambda}))]^{-1}$ per real mode. Its log differs from the continuous oscillator partition by $O((T+1)\tau^2)$ uniformly down to small nonzero $\lambda$.

For completeness the open interval scalar eigenvalues are $4\sin^2(\pi j/(2R))$, $j=0,\ldots,R-1$; edge eigenvalues omit $j=0$. Tensor cubical Hodge decomposition gives a vector multiplicity equal to the number of positive components of a nonzero multi-index, then subtract one gradient; the bulk multiplicity is $d-1$, indices with a zero component $O(R^{d-1})$. The resulting Riemann sum differs from the displayed bulk integral by $O((T+\log R)/R)$: the logarithmic singularity at the origin is integrable, away from zero the derivative of the thermal Bose term is bounded by $C/|k|$, and the zero-point dispersion is Lipschitz. This also supplies polynomial lower bounds on the nonzero open eigenvalues.

## Spatial gluing

Upper full sampled trace: drop the magnetic plaquettes crossing blocks, bound each mixed heat kernel for a crossing spatial link by $C(g\sqrt\tau)^{-D}$ and integrate its Haar. Remaining block integrals factor exactly; log loss per site $O(n(\log(1/g)+\log(1/\tau))/R)$ tends to zero.

For lower, perform the same partial gauge fix on all blocks of the full lattice, transforming crossing links by endpoint site gauges (Haar preserved). Within each block restrict $H$ as above and the actual tree-gauged spatial and temporal link variables in a fixed thickness boundary collar to a ball of radius $Cg\sqrt\tau$; crossing spatial links at each slice to radius $g\sqrt\tau$. Every crossing mixed plaquette then has heat lower $c(g\sqrt\tau)^{-D}$, crossing magnetic factor bounded below by a constant, and crossing Haar integrals cancel the divergent heat powers exactly. Total crossing loss $\exp(-CnV/R)$.

The boundary restriction within each Gaussian block costs only the boundary size: actual linearized link logs divided by $g$ are linear Gaussian forms in $y$, with variances bounded by a fixed polynomial of $R,n,\tau^{-1}$. Restrict each real coordinate of each boundary linear form to an interval of radius $c\sqrt\tau$. Symmetric convex Gaussian correlation gives product lower probability $\exp[-C nR^{d-1}\log L_g]$, including zero-variance forms automatically. To pass to the actual links, simultaneously restrict $\max |y|\le L_g^K$ for a sufficiently large fixed $K$ so the Gaussian complement tail is less than half that probability. All selected variables are then in the Taylor chart and nonlinear word errors $O(g^2\operatorname{poly}(L_g))$ are $o(g\sqrt\tau)$; reduce the linear interval constants to ensure the actual boundary cap. Twisted Gaussian with $H$ in the small lower cap satisfies the same bounds. Thus this restriction changes the lower log block partition by $O(nR^{d-1}\log L_g)$ and the single root holonomy cap loss, both negligible per volume. This is a positive actual path-integral gluing, not an independence assumption on the boundary.

These upper and lower bounds prove the absolute sampled density limit and transfer to the true Hamiltonian using the sampling inequality. At fixed $g,T,n$ spatial thermodynamic existence follows by the same upper/lower cutting with fixed compact heat max/min and bounded magnetic factor (surface cost), and uniform time-sampling subsequently transfers existence. Compatible tilings suffice for the simultaneous weak-$g$ result.

## True relative pressure and terminal high-temperature regime

The pure actual ground density has a uniform upper bound (link packets, gauge-invariant positive ground) and is nonnegative. Let $f_g(T)=V^{-1}\log Z_g(T)$, $e_g=E_0/V$. Actual relative trace logarithm is nonnegative and decreases with $T$, and its density at any fixed $T_{\min}>0$ is bounded by the just-proved absolute density and uniform ground upper. Hence
$$
-f_g(T)/T\le e_g\le-f_g(T)/T+C_{T_{\min}}/T.
$$
First take the weak-coupling thermodynamic limit at fixed $T$, then let $T$ grow to infer $e_g$ tends to the transverse zero-point density. Thus the actual relative pressure tends to
$$
-D(d-1)\int \log(1-e^{-2T\sqrt{c_e c_m c_\rho\lambda(k)}})\,\frac{d^d k}{(2\pi)^d}.
$$

More generally for $T\in[T_{\min},L_g^A]$, any fixed $A$, choose $\tau$ a sufficiently small inverse power of $L_g$, $R$ a sufficiently large power, and spatial boxes permitting these tilings. Sampling, Gaussian and boundary estimates above give any chosen inverse-log accuracy for the absolute density. Use an auxiliary larger polylogarithmic $T_0\gg T^{d+1}$ with still larger compatible blocks to bound the actual ground-density error by $O(1/T_0)$ plus the negligible free thermal and approximation errors. This yields $o(T^{-d})$ absolute relative-pressure difference when $T$ grows within the polylog range. Rescale momentum by $T$ in the resulting free integral for the transverse massless terminal coefficient.

The actual dressed matter comparison in [Fixed-temperature matter pressure](thermal_pressure.md) is uniform for $T\ge T_{\min}$ with relative density error $O((T+1)g^{2/(d+3)})$ and compatible matter block tilings: uniform energy density follows from relative trace at fixed $T_{\min}/2$ and monotonicity, comparison costs at most $T$ times the form error, and the singlet cap bound is temperature uniform. This is $o(T^{-d})$ for polylog $T$. For Wilson mass branch tending to zero with $T|m|\to0$, gapped doubler branches contribute negligibly and the free Wilson dispersion momentum rescaling gives the massless fermion terminal coefficient. Common electric/matter physical clock is needed. The coefficient is not a priority claim for the known Stefan–Boltzmann law, but is a terminal pressure estimate for actual compact gauge and bounded Wilson matter. A genuine all-shell renormalization is needed to reach this regime at fixed physical scales from the original microscopic lattice.

Adam Betka directed the research. OpenAI ChatGPT (Grace; exact model identifier unavailable) developed the analytical arguments.
