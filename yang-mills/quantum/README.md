# Quantum rigidity and flexibility

[Quantum rigidity in 4D $SU(N)$ Yang–Mills](../lean/MassGap/QuantumRigidity/) extends the vacuum–thermal rigidity–flexibility framework to all $SU(N)$ ($N \ge 2$, including $SU(4)$ vs. $U(1)$).

[Dynamical GTG](lean/Gromov/Quantum/GTG.lean) · [Proofs](lean/) · [Experiments](experiments/) · [Data](data/)

## Analytic SU(2) electric packets and Gram cutoff obstruction

[Formal proof](../lean/MassGap/QuantumRigidity/SU2ElectricPacket.lean)

This module uses the actual normalized SU(2) Haar measure from Wilson4D, quaternion multiplication, and the three genuine left-rotation vector fields. It is an independent non-Abelian local cutoff obstruction for real Haar wavefunctions, including entangled product-Haar plaquette states. It is not a formalization of the full unbounded Kogut–Susskind Hamiltonian, the SU(N) sufficient spectral-window cutoff, the continuum mass gap, or the statement that a physical vacuum attains a given deficit. No numerical certificate is used.

### Exact packet identities

Write $t(u)=u_0=\tfrac12\operatorname{Re}\operatorname{Tr}u$ and $I_n=\int(1+t)^n\,d\mu$. The real Haar integration-by-parts identity for each of the three left rotation fields $X_i$ follows by differentiating Haar invariance, via dominated differentiation. The fields satisfy $X_i t=-u_i$, $X_i u_i=t$. Applying integration by parts to $u_i(1+t)^n$ and summing the three axes gives, for $n\ge1$,

$$
(n+3) I_{n+1}=(2n+3)I_n,
$$

using $\sum_i u_i^2=1-t^2$; the $n=0$ case follows from the vanishing true Haar mean of $t$. Since $I_0=1$, every $I_n>0$. The actual normalized packet $\chi_m=(1+t)^m/\sqrt{I_{2m}}$ satisfies

$$
\int \chi_m^2=1,\qquad
\int t\chi_m^2=\frac{2m}{2m+3},\qquad
\int u_i\chi_m^2=0.
$$

The first two follow from the recurrence, the last from Haar inversion invariance. The module defines the Dirichlet form by actual derivatives $X_i$ and computes $\sum_i|X_i\chi_m|^2=m^2(1-t^2)(1+t)^{2m-2}/I_{2m}$ for $m\ge1$. Its exact integral is $3m^2/(4m+1)$, by the same recurrence. These identities are the local packet inputs used in the paper-level vacuum comparison, not a proof of that comparison by themselves.

For any real differentiable Haar-normalized state $f$ with continuous genuine left derivatives, set $\delta=\int(1-t)f^2$, $K=\sum_i\int|X_i f|^2$. Integration by parts applied to $u_if^2$ gives $3(1-\delta)=-2\sum_i\int u_i f X_i f$. The integrated square of $z u_i f+X_i f$ is nonnegative for every $z$; summing and using the discriminant inequality gives

$$
9(1-\delta)^2\le4\left(\int(1-t^2)f^2\right)K\le8\delta K.
$$

This proves the local magnetic/electric uncertainty relation, not a spectral lower bound for an unspecified Hamiltonian.

### A genuine Gram dimension obstruction

Let $W$ be a finite orthonormal family of continuous real functions in actual Haar $L^2(SU(2))$, of dimension $D$, whose span is stable under every left translation. These are intrinsic geometric hypotheses, not a pointwise-density or gap assumption. For $h=\sum_i c_i\phi_i$, orthonormality gives $\int h^2=\sum_i c_i^2$, while finite Cauchy–Schwarz bounds $h(u)^2\le(\sum_i c_i^2)\sum_i\phi_i(u)^2$. Translating the reproducing vector $\sum_i\phi_i(x)\phi_i$ to $y$ preserves its norm by Haar invariance; the previous inequality shows the evaluation diagonal at $x$ is no larger than that at $y$. Reverse the roles to obtain constancy, and integrate it to obtain the exact diagonal $D$. Thus every retained state obeys $h(u)^2\le D\int h^2$. The module also constructs the constant-mode frame explicitly.

The smooth normalized pole moment $p_m=I_m/2^m$ satisfies $2(m+3)p_{m+1}=(2m+3)p_m$. Since $(m+3)(2m+3)^2\le4(m+2)^3$, induction gives $(m+2)^3p_m^2\le8$. The pointwise Bernoulli inequality for $((1+t)/2)^m$ bounds this pole weight below by $1-m(1-t)/2$; the derived constant Gram diagonal bounds its retained-state expectation above by $Dp_m\int h^2$. Hence for **every** retained state (not necessarily normalized),

$$
(1-Dp_m)\int h^2\le\frac m2\int(1-t)h^2 .
$$

Haar translation invariance proves the same inequality with $t(au)$ for any staple $a\in SU(2)$. The actual four-link oriented plaquette $A u B^{-1} C^{-1}$ has normalized trace $t(B^{-1}C^{-1}Au)$ by cyclic trace. The theorem TranslationFrame.plaquette_product_deficit_bound integrates the fibre inequality over an arbitrary genuine measurable environment, with coefficients and the other three link variables depending on that environment; the only additional hypotheses are integrability of the actual squared wavefunction fibre mass and actual weighted deficit. There is no independence/finite-dimensional environmental assumption. Taking the actual iterated Haar-product wavefunction to have norm one and measured plaquette deficit $\delta\le1/m$ gives $Dp_m\ge1/2$ and

$$
\boxed{(m+2)^3\le32D^2}.
$$

This is an exact analytic lower bound on local Hilbert-space dimension, for every such retained real plaquette state, with no cutoff error or coercivity assumed. In particular a target plaquette deficit of order $g^2$ requires $D=\Omega(g^{-3})$. Applying this to a vacuum at weak coupling requires a separate true vacuum-deficit estimate; applying it to the standard full Peter–Weyl cutoff requires its standard translation-invariant frame and dimension identification. The present theorem does not prove a sufficient cutoff, Hamiltonian time-evolution estimates, or a full continuum limit.

Related primary literature: Fang–Tong, [arXiv:2611.26720](https://arxiv.org/abs/2611.26720), Section 5, proposes non-Abelian extensions of the improved Abelian digitization estimates. The packet and dimension obstruction here are local mathematical ingredients, not a claim that the full proposed research direction has been kernel-verified.

### Verification

On repository-pinned Lean 4.38.0 nightly (2026-12-13), the scoped Lake build of the new module completed successfully (5735 jobs). All 26 public theorem roots were audited, with only `propext`, `Classical.choice`, and `Quot.sound`. All 26 were present in the exported proof closure; the independent leanchecker-paranoid replay accepted it, and both con-leche and con-ron in verified mode accepted the 39,447-declaration root closure. This covers the actual analytic module above, not the separate paper-level SU(N) Hamiltonian or thermal rotor results.

## True selected-link SU(2) Hamiltonian form comparison

[Hamiltonian form](../lean/MassGap/QuantumRigidity/SU2HamiltonianForm.lean) · [Local plaquette commutator](../lean/MassGap/QuantumRigidity/SU2PlaquetteComm.lean) · [Integrated Haar path inequality](../lean/MassGap/QuantumRigidity/SU2HaarPath.lean) · [Strong-coupling consequences](../lean/MassGap/QuantumRigidity/SU2StrongFormConsequences.lean)

This develops the actual smooth finite-product Haar Hamiltonian quadratic form, not a surrogate matrix model. The selected link is an actual SU(2) variable $u$ and the remaining links are a finite product $x$ of SU(2) variables. Signed links, ordered four-link nonincident plaquettes, and ordered triples of signed links for incident staples define the original shifted Wilson magnetic terms. Every incident plaquette in which the chosen link occurs exactly once can be cyclically rewritten with normalized trace $t(A(x)u)$, where $t=\operatorname{Re}\operatorname{Tr}/2$; a negative occurrence is converted by inversion and reversing and flipping the other three orientations. Both cyclic identities and the inverse-staple identity are verified.

The real smooth form state has a continuous wavefunction and continuous genuine left-rotation derivatives at every link. These witnesses specify the form domain, not a conjectured inequality. Its mass is the product Haar integral of the squared wavefunction, its selected-link electric energy $K_e$ is the product integral of the sum of the three left derivative squares, and its full energy $\mathcal H$ is the actual sum of the kinetic and nonnegative shifted Wilson magnetic forms. The remaining-link, frozen-interaction, and full variational bottoms $E_R,E_F,E_0$ are defined independently as infima of their actual Rayleigh quotients over nonzero-mass form states. Nonemptiness, lower boundedness and every needed derivative witness are proved. No existence of a minimizing state is assumed for these results.

### Exact strong- and weak-coupling local comparison

Let $k$ count the incident plaquettes, $D=Jk$, and let $M_f=\|f\|^2$. The form results for every real smooth state are

$$
\begin{aligned}
\kappa K_e(f)
&\le \mathcal H(f)-E_0 M_f +D M_f,\\
\kappa K_e(f)
&\le \mathcal H(f)-E_0 M_f+
 \tfrac32\kappa\left(\sqrt{2D/\kappa}+1\right)M_f
 \quad(\kappa>0).
\end{aligned}
$$

The first is useful at strong coupling; the second has the desired weak-coupling scale $O(\sqrt{\kappa Jk}+\kappa)$. Both are uniform in the number of other links.

For the strong comparison, each nonincident rest form satisfies its Rayleigh lower bound $E_R\|\phi\|^2$. Integrate it over the selected link, dropping only the nonnegative incident magnetic terms. This gives $\mathcal H(f)\ge \kappa K_e(f)+E_RM_f$. Conversely, an arbitrary rest trial state tensored with the constant normalized Haar state on the chosen link has zero selected-link kinetic energy. Conditional on the complement, each incident trace averages to zero by Haar invariance. Its full energy is precisely the rest energy plus $D$ times the mass. Taking infima gives $E_0\le E_R+D$, proving the first comparison without a global perturbation norm.

For the weak comparison, retain **every incident magnetic interaction** in the frozen slice form. Its Rayleigh quotient has the independent joint infimum $E_F$, over the frozen group element and rest state. Integrating the frozen lower bound gives $\mathcal H(f)\ge\kappa K_e(f)+E_FM_f$. Start at arbitrary frozen $a$ and rest trial $\phi$, use the genuine translated positive packet $\chi_p(ua^{-1})\phi(x)$ from the electric-packet module, where $p=m+1\ge1$. Haar invariance gives its original mass and selected-link kinetic energy $3p^2/(4p+1)$ times mass. Its trace mean against every staple is exactly $\alpha_p t(Aa)$ with $\alpha_p=2p/(2p+3)$: expand the actual quaternion trace and use the exact radial packet mean and vanishing imaginary means. Thus the increase of each incident term is at most $J(1-\alpha_p)$ times the mass. The full trial has energy at most the frozen trial energy plus

$$
C_p M_\phi,\qquad
C_p=\kappa\frac{3p^2}{4p+1}+D\frac{3}{2p+3}.
$$

Taking infima gives $E_0\le E_F+C_p$. Choose the integer $p=\lceil\sqrt{2D/\kappa}\rceil+1$ and use $C_p\le3\kappa p/4+3D/(2p)$; this proves the displayed analytic bound. This is the actual finite-product variational comparison, not a formal assumption about a vacuum gap. For a normalized form state with energy at most $E_0+b$, the theorems directly give $\kappa K_e\le b+D$ or the corresponding weak cost.

Complex form states are represented by their genuine real and imaginary component functions and derivatives. Their mass is the actual complex Haar $L^2$ mass; kinetic and magnetic forms add on the two components. Adding the real estimates proves the complex estimates. Applying Rayleigh bounds separately and embedding a real state with zero imaginary component also proves equality of the independently defined real and complex variational bottoms.

### Local strong-coupling fluctuation and commutator

The non-sharp, entirely analytic SU(2) Haar Poincaré inequality in the genuine left-rotation derivatives is

$$
\int\left(f-\int f\right)^2\,d\mu\ \le\
3\pi^2\sum_{i=1}^{3}\int |X_if|^2\,d\mu .
$$

Every quaternion admits an exact Euler decomposition into three fixed-axis rotations with angles bounded by $\pi$. The fundamental theorem of calculus and interval Cauchy--Schwarz give a single rotation step's integrated squared difference bounded by the squared angle times the actual integrated derivative energy (use Haar invariance at each intermediate angle). For the three-step path use the squared triangle inequality. Integrating the resulting bound over both Haar variables, invariance identifies the averaged squared difference as twice the variance. The proof uses no spectral-gap assertion.

Apply this on each fibre of an entangled product-Haar form state. Write $A(x)=\int f(u,x)d\mu(u)$ for its actual constant-link projection and $F=\|f-A\|^2$. Then $F\le3\pi^2 K_e(f)$ and $\|A\|^2=M_f-F$. For a normalized near-minimizer with energy at most $E_0+b$, the strong comparison implies $\kappa F\le3\pi^2(b+Jk)$.

For an incident plaquette observable $O=t(A_p(x)u)$, conditional Haar mean is zero and squared mean exactly $1/4$. Thus the constant-link part has zero plaquette mean and squared plaquette expectation $\|A\|^2/4$. For any bounded real continuous observable $w$, $|w|\le1$, integrated Cauchy--Schwarz on the actual product Haar state gives
$$
\left|\int w f^2-\int w A^2\right|^2\le4 M_f F
$$
by factoring $(f-A)(f+A)$ and using $\|A\|^2\le M_f$. Applying this to $O$ and $O^2$ gives the normalized state's actual variance at least $1/8$ when $3\pi^2(b+Jk)\le\kappa/4096$. The infimum definition and exact scalar rescaling of the smooth form domain prove existence of a normalized state with energy $<E_0+J$ for every $J>0$; no eigenstate is assumed. The stated strong-coupling threshold with $b=J$ therefore certifies an actual nontrivial plaquette fluctuation in genuine near-minimizing form states uniformly in spatial volume.

The selected-link Laplace differential expression $K=-\sum_iX_i^2$ satisfies $K O=3O$ and $\sum_i|X_iO|^2=1-O^2$ for the round SU(2) normalization, with every staple fixed. For actual twice differentiable states the product rule gives the exact commutator

$$
K(Of)-O K f=3Of-2\sum_i(X_iO)(X_i f).
$$

The squared remainder after subtracting $3Of$ is pointwise bounded by $4\sum_i|X_i f|^2$ by finite Cauchy--Schwarz. This is the local commutator ingredient of the paper-level strong-coupling spectral concentration argument.

**Scope:** these are complete actual smooth-form comparison, Poincaré, near-minimizer fluctuation and local commutator theorems, not a proof of the existence of the self-adjoint Hamiltonian, the identification of the physical ground state or compact-resolvent spectral projection, the exact nonvacuum spectral band / factorial tail, or the SU(N) extension. The pure SU(N) paper-level argument for these spectral claims remains separate. Related: Fang–Tong [arXiv:2611.26720](https://arxiv.org/abs/2611.26720), Liang–Qian [arXiv:2611.14188](https://arxiv.org/abs/2611.14188) on the Abelian case. No continuum mass-gap claim.

### Verification

The four modules above passed the scoped Lake build on the repository-pinned Lean 4.38.0 nightly (2026-12-13), 5743 jobs. All 115 public theorem roots were audited with only `propext`, `Classical.choice`, and `Quot.sound` and confirmed in the exact export. Independent leanchecker-paranoid accepted this export; both con-leche and con-ron in verified mode accepted the 42,350-declaration root closure. These checks cover precisely the form and local fluctuation results above.

**Discrete models**

[Cone](lean/Gromov/Quantum/Cone.lean) · [Currents](lean/Gromov/Quantum/Currents.lean) · [Odd](lean/Gromov/Quantum/Odd.lean) · [Polarization](lean/Gromov/Quantum/Polarization.lean) · [Plaquettes](lean/Gromov/Quantum/Plaquettes.lean) · [Neutral purity](lean/Gromov/Quantum/NeutralPurity.lean)

**Response**

[Interactions](lean/Gromov/Quantum/Interactions.lean) · [Gaussian bridge](lean/Gromov/Quantum/GaussianBridge.lean) · [Local sweep](lean/Gromov/Quantum/LocalSweep.lean) · [Response comparison](lean/Gromov/Quantum/ResponseComparison.lean)

**Vacuum**

[Vacuum balance](lean/Gromov/Quantum/VacuumBalance.lean) · [Vacuum jet](lean/Gromov/Quantum/VacuumJet.lean) · [Softening](lean/Gromov/Quantum/Softening.lean)

**Lattice limits**

[Refinement](lean/Gromov/Quantum/Refinement.lean) · [Spatial average](lean/Gromov/Quantum/SpatialAverage.lean)

**Flux and temperature**

[Flux pair](lean/Gromov/Quantum/FluxPair.lean) · [Trace bands](lean/Gromov/Quantum/TraceBands.lean) · [Rapidity](lean/Gromov/Quantum/Rapidity.lean) · [Thermal](lean/Gromov/Quantum/Thermal.lean) · [Thermal response](lean/Gromov/Quantum/ThermalResponse.lean) · [Thermal scale](lean/Gromov/Quantum/ThermalScale.lean)
