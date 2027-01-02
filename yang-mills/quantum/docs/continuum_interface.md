# Continuum construction and thermal trace interface

**Analytical comparison and precise remaining target; no new Lean formalization.** The November continuum existence constructions provide verified inputs on the overlapping Euclidean Wilson model. They do not have to be reproved for their own sake. The task is to extract the quantitative interface needed by [Temporal transfer](temporal_transfer.md), [Spectral transfer](spectral_transfer.md) and [Physical counting corrections](counting_corrections.md).

## Checked external input

The pinned November pure construction [Wilson existence proof](https://github.com/yang-mills-group/OpenAI-YM-20261104/tree/c1bb5a5566b2bad9d593980d470439f815895317) treats compact matrix groups with simple Lie algebra. The [verification record](https://github.com/yang-mills-group/submissions/tree/main/reviews/openai-20261104) reports standard axioms only and successful Comparator checks of existence, matching and independent acceptance targets. The physical dictionary of the matching reference is still under human review. The [massive-QCD assessment](https://github.com/yang-mills-group/QCD) records completed compilation and Comparator checks for six fundamental massive SU(3) Wilson flavours with dynamical determinants, and open conventional mass/current/coupling identifications. These are substantial constructive results; neither provides a finite-volume quantitative coherent quantum capacity or a separate Hamiltonian spectral counting theorem. The [QCD normalization audit](https://github.com/yang-mills-group/QCD/blob/main/docs/mass-current-normalization.md) should be kept separate from the verified lattice identities when using mass parameters.

The actual pure public definitions are [WilsonLattice](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/WilsonLattice.lean), [CutoffTrajectory](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/CutoffTrajectory.lean), [FiniteVolume](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/FiniteVolume.lean) and [Existence](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/Existence.lean). They specify genuine normalized Wilson moments at equal-mesh cubic four-dimensional periodic lattices, with a cutoff/period indexed bare inverse coupling. The fixed-period limits control local separated moments. The existence theorem connects these to subsequential infinite-volume reconstructed hierarchies. It is not a statement of rectangular thermal trace convergence.

There is a directly useful stronger finite-scale identity in the native [represented histories](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RG/History.lean). The represented density contains an explicit extensive scalar, regular additive activities, and a forced activity gas. Their exact theorem **History.partition_eq** relates the integral of each represented density to the original unnormalized Wilson partition at its actual cutoff and period. The [kernel](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RG/Block.lean) is nonnegative and normalized against probability Haar. This is the type of identity needed for transfer traces: unlike normalized correlation convergence alone, it keeps the vacuum scalar. The history-level theorem is conditional on the native Selected history predicate; use the actual constructed native witness and verify its interface, not an arbitrary instance of the structure.

## Terminal pressure squeeze from native activity bounds

This is a direct implication for a selected native Euclidean history, using its actual finite-level coefficients. Write the density at the selected stopping level in ordinary scalar notation as
$$
 D(U)=e^{vV-S(U)-E(U)}\,G(U),
$$
where $V$ is the number of sites, $v$ the native extensive scalar, $S$ the actual base/channel action, $E$ the masked additive activity, and $G$ the forced activity gas. The [native activity bounds](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RG/Activities.lean) give regular and forced absolute budgets $\delta,\omega$ per site: the mass weights are at least one, as proved in [BudgetPoint.loMass](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RG/Masks.lean). Therefore $|E(U)|\le \delta V$. If $b_i$ are the forced absolute coefficient majorants then $\sum_i b_i\le\omega V$, since forced inventories and hence supports are nonempty. The forced gas is a sum of products on disjoint exact flag covers; dropping compatibility for an upper bound and using nonnegative majorants yields
$$
 |G(U)|\le\prod_i(1+b_i)\le e^{\omega V}.
$$
Countable products are justified by the summable majorants. On the all-good set $\mathcal G$ with no forced flags, the exact native **gas_one** identity gives $G=1$. The density is nonnegative on the actual selected history: the cutoff density is positive and each exact push in the native history integrates against the nonnegative original kernel. Backward induction along the actual history proves this without requiring every forced coefficient to be positive.

Combining partition_eq with these facts gives the finite-level inequalities
$$
 e^{(v-\delta)V}\int_{\mathcal G}e^{-S}\,dU
 \ \le\ Z_{\rm bare}\ \le\
 e^{(v+\delta+\omega)V}\int e^{-S}\,dU .
$$
This lower bound retains the actual all-good mass; it is not a proof that this mass stays uniformly large. The identities and activity budgets are the external inputs; the displayed pressure inequalities are direct elementary consequences. Thus on the native model it is not necessary to rederive all the underlying activity normalization merely to obtain this squeeze.

The native calendar has $\delta_m=\widehat\beta_m^{-11/10}$ and
$\omega_m=\exp[-\exp((\log\log\widehat\beta_m)^2/5)]$.
For any fixed $P>0$, $\widehat\beta_m^P\omega_m\to0$: writing $s=\log\log\widehat\beta_m$, the ratio $\exp(s^2/5)/\log\widehat\beta_m=\exp(s^2/5-s)$ tends to infinity. This is an excellent terminal activity error for polynomial-logarithmic scale factors. It is not the fixed-physical-threshold $e^{-\kappa\widehat\beta_m}$ birth weight used in our own real-source induction. Import the native controlled representation as a whole where applicable; do not simply insert its weaker forced rate into our sublinear PW amplification estimate.

## Same-bare physical thermal trace target

For spatial period $L$ and temporal period $T$, the discrete Wilson transfer operator, with the appropriate normalized one-link central convolution, positive magnetic multiplier and physical gauge projection, supplies the finite-cutoff trace. See the calibrated Wilson-kernel comparison in [Temporal transfer](temporal_transfer.md). In the pure isotropic Wilson discretization, the normalized single-link convolution has positive Fourier eigenvalues by character expansion, and the spatial magnetic multiplier splits symmetrically across time slices. On identical spatial lattice and bare parameters, cyclic integration of these kernels with normalized temporal gauge projectors yields
$$
 Z_{a}(T)=J_a^{\,|E_s|T/a_t}\operatorname{Tr}_{\mathrm{phys}}K_a^{T/a_t},
$$
where $J_a$ is the deterministic temporal one-link normalization, $a_t$ the temporal spacing, $E_s$ the spatial link set and $K_a$ the normalized positive sampled transfer on the physical Hilbert space. The temporal link Haar integrations are precisely the gauge projectors; gauge invariance ensures they commute with the spatial transfer. Normalize the transfer by its largest eigenvalue and define its ground-relative Hamiltonian by $H'_a=-a_t^{-1}\log(K_a/\|K_a\|)$ on its positive spectral subspace. At finite spacing positive character coefficients and the compact kernel give the discrete spectrum. For the same microscopic transfer and doubled time,
$$
 R_a(T)=2\log Z_a(T)-\log Z_a(2T)
       =2\log\operatorname{Tr}e^{-TH'_a}-\log\operatorname{Tr}e^{-2TH'_a}.
$$
Deterministic link normalization and vacuum shift both cancel exactly. This is the same-bare trace interface. The actual continuous-time Hamiltonian comparison is already available in the sufficiently anisotropic regime of Temporal transfer, but isotropic-to-that-regime uniformity under spatial refinement is a separate theorem. One can first aim at the transfer-defined continuum Hamiltonian and then prove the identification, rather than silently equate the two regulators.

There are two concrete compatibility gaps in the native verified result:

1. Cubic period geometry versus fixed spatial box with variable thermal period. Its side length is the same in all four axes. Both rectangular aspect-ratio control and common-cover cancellation of the extensive scalar $vV$ must be established for identical spatial lattice and time periods $T,2T$.
2. Same actual bare inverse coupling. The [native shooting construction](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/Shoot/Race.lean) chooses a successful trail for each cutoff and period. The trajectory theorem controls the running band and common reference at its terminal scale, not equality of microscopic bare couplings across different periods. This does not prove that the actual witnesses differ; it does mean the required same-bare equality must be extracted or separately established. A bare mismatch cannot be paid merely from normalized correlation convergence: for a normalized Wilson energy on a cubic side $l$, $0\le W\le12l^4$, so direct log-partition Lipschitz gives only $12l^4|\Delta\beta|$.

The target is quantitative bounds on $R_a(T)$ for actual identical bare regulators, with convergence or suitable matching uniform upper/lower bounds at fixed physical scales and leading small-$T$ coefficient, then the continuum heat-trace and coherent memory transfer already derived in our [spectral analysis](spectral_transfer.md). The pressure squeeze above suggests using the verified native activity representation instead of rebuilding its full Euclidean normalization, but we have not justified the rectangular/same-bare extension, the all-good reference mass, the physical-time regulator identification, or the scalar difference limit. Those are specific open interfaces for the digitization programme. The coupled case also needs the actual native Wilson fermion normalization and calibrated critical mass interface. No claim is made that the November proofs resolve these additional targets.

Adam Betka directed the research. OpenAI ChatGPT (Grace; exact model identifier unavailable) developed the analytical arguments.
