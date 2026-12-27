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

## Vacuum-relative cost under spatial blocking

The [blocking estimate](../docs/vacuum_blocking.md) uses the actual Wilson transfer and its positive normalized vacuum. For $k$ disjoint ordered link pairs, $\beta\ge0$, and positive packet degree $m\ge16\beta^2 k^2$, the normalized one-step transfer loss is at least $1/(8e)$ times the squared variation remaining after fitting the vacuum inside each packet. The variation equals the full squared norm on states with vanishing vacuum-weighted packet averages.

One blocked corner misses a nonzero gauge-invariant excitation. Testing all six ordered turns per vertex detects every nonzero continuous vacuum-orthogonal state somewhere on the torus. No uniform lower bound on that detection or continuum mass gap has been established.

## Related models and methods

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

## SU(N) local Hamiltonian rigidity (N ≥ 2)

The local electric comparison is extended from the round SU(2)
normalization to the actual special-unitary matrix group for every N ≥ 2.
The six modules `SUNHaar`, `SUNLie`, `SUNCap`, `SUNHamiltonianForm`,
`SUNPacket`, and `SUNWeakForm` use the following definitions.

* `G = {U ∈ M_N(ℂ) : U U* = I, det U = 1}`, literally Mathlib's
  `Matrix.specialUnitaryGroup (Fin N) ℂ`.
* Haar probability is constructed on this compact matrix group, and left,
  right and inversion invariance are proved. The Wilson fundamental trace
  is `t(U) = Re tr(U)/N`.
* `su(N) = {X : X* = −X, tr X = 0}` is the actual real submodule with
  Frobenius inner product `Re tr(X*Y)`. The axes are a complete
  orthonormal basis supplied by finite-dimensional inner-product geometry,
  not a presumed list of generators or an assumed Casimir bound.
  The actual matrix exponential `exp(tX)` is proved to lie in G:
  skew-Hermitian diagonalization through the Hermitian spectral theorem
  proves `det exp(X) = exp(tr X)`, and exponential adjoint and addition
  identities give unitarity. The path has the actual matrix derivative
  `exp(tX) X`.
* A selected link u is separated from the finite product x of remaining
  links. The model stores oriented four-link rest plaquettes and the full
  three-link staples of the k incident plaquettes. Trace cyclicity and
  inversion justify either selected-link orientation. The selected link
  must occur once in each incident plaquette, as on a nondegenerate
  periodic cubic spatial lattice.

The real form domain consists of continuous waves with continuous
witnessed derivatives along these actual basis paths. Complex waves are
the exact real/imaginary splitting. Let M(f) be the squared L² norm,
K_e(f) the integrated sum of squared derivatives on link e, and E(f)
the actual positive-shifted Wilson magnetic Hamiltonian form, with
kinetic coefficient κ and magnetic coefficient J. The variational
bottom E₀ is an independently defined infimum over positive-mass waves.
No ground eigenstate or assumed coercivity appears in these definitions.

**Theorems.** For every such finite lattice model, every real or complex
state, and κ, J ≥ 0,

```text
κ K_e(f) ≤ E(f) − E₀ M(f) + J k M(f).
```

For every N ≥ 2 there is a constant C_N ≥ 0, independent of the number of
remaining links, plaquette geometry, and couplings, such that for κ > 0,
J ≥ 0,

```text
κ K_e(f) ≤ E(f) − E₀ M(f) + C_N √(κ(κ+Jk)) M(f).
```

With bounded incident count this is the desired square-root weak-coupling
local comparison. See `strong_form_relative`,
`complex_strong_form_relative`, `weak_form_relative_uniform`, and
`complex_weak_form_relative_uniform`. Real and complex Rayleigh bottoms
are proved equal, rather than identified by definition.

**Analytic proof.** Write E_rest for the bottom after deleting the incident
magnetic terms and selected electric derivative. Integrating the genuine
remaining-link slices gives E(f) ≥ κ K_e(f) + E_rest M(f).
The normalized constant Haar link trial has no electric cost. Each
incident trace has zero mean: left multiplication by a diagonal unitary
that negates two distinct rows preserves Haar and flips the selected
matrix entry; thus every fundamental-entry mean vanishes. The trial
therefore gives E₀ ≤ E_rest + Jk. Subtracting these independently defined
variational quantities proves the first inequality.

For the second inequality retain **every incident interaction** in the
frozen fiber. Let E_frozen be its bottom over all frozen selected-link
values and actual remaining-link waves. Slicing gives
E(f) ≥ κ K_e(f) + E_frozen M(f).

The packet argument does not require the Haar radial density, a chart
Jacobian, or a highest-weight spectral assumption. With R > 0 define

```text
p_R(U) = [max(0, 1 − ‖U−I‖_F²/R²)]².
```

The exact identity ‖U−I‖_F² = 2N(1−t(U)) shows this is a differentiable
trace packet with continuous derivative, including its compact-support
boundary. Haar mass of a radius-R Frobenius cap is at most D_N times that
of radius R/2: cover the fixed ambient unit ball by finitely many balls
of radius 1/4, rescale by R, and choose an actual group representative
in every occupied cell. Every occupied cell is then covered by a
translate of the radius-R/2 group cap, since left multiplication by a
unitary preserves Frobenius distance. Finite-dimensional compactness
supplies a fixed finite D_N, and the smaller open cap has strictly
positive Haar mass.

On the smaller cap p_R² ≥ 1/4; on the larger cap each orthonormal
direction has |X_i p_R| ≤ 4/R, using tr X_i = 0 and the Frobenius trace
Cauchy–Schwarz inequality; outside it the derivative vanishes.
Consequently the normalized actual packet obeys

```text
K(p_R)/M(p_R) ≤ 64 D_N dim(su(N))/R².
```

This proof does not need to prescribe the dimension numerically.

For a fixed staple s, use inversion invariance of the packet:

```text
t(sU) + t(sU⁻¹) − 2 t(s) = −Re tr(s(U−I)(U−I)*)/N.
```

Cyclic trace and Frobenius Cauchy–Schwarz bound its absolute value by
‖U−I‖_F²/N. Pairing U and U⁻¹ eliminates the first-order magnetic
disturbance, proving the normalized weighted deviation is at most
R²/(2N). Right translation centers this packet on any frozen link a;
multiplying by any actual remaining-link wave retains every staple,
and the relative variational cost is at most

```text
κ C'_N/R² + Jk R²/(2N).
```

Using R² = √(κ/(κ+Jk)) bounds the cost by
(C'_N+1) √(κ(κ+Jk)). Taking the infimum over frozen fibers and subtracting
gives the second inequality. All steps use exact analytic inequalities
and Haar invariance.

**Scope.** These theorems establish relative coercivity on the actual
finite-product SU(N) form core, not the self-adjoint spectral
identification, a positive spectral gap, a uniform physical mass as
lattice spacing tends to zero, or the full gauge-fixed/physical
Hilbert-space construction. The numerical value of D_N is neither
needed nor claimed optimal. This PR does not yet formally establish
the all-SU(N) strong-coupling spectral band, Haar Poincaré sharpness,
or entropy/representation-truncation theorems.

**Verification.** Scoped Lake build of `SUNWeakForm` and all five new
dependencies: 6,055 jobs on the pinned Lean 4.38.0 nightly (2026-12-13).
The exact export contains all 109 public theorem roots, with only
`propext`, `Classical.choice`, and `Quot.sound` as axiom records.
`leanchecker-paranoid` accepted the export; `con-leche --verified`
and `con-ron --verified` each accepted 43,705 declarations. Export
SHA-256: `64da7208ab8aeb5bf9494d1220d3060cd9801f766f23d50f8d62166705612b63`.

## SU(N) plaquette variance and the quadratic trace Poisson equation

This development builds on the actual SU(N) form in #36. The strong-coupling
nonzero plaquette variance now follows **without** a general Haar Poincaré
inequality, assumed spectral gap, gauge fixing, or a replacement of the
original axis-derivative form domain with a manifold-smooth core.

**Actual model and normalization.** `SUNDimension` proves that the real
dimension of the genuine traceless anti-Hermitian Lie submodule is N²−1:
the Hermitian/skew decomposition is a real-linear equivalence, multiplication
by i identifies its two summands, and the imaginary trace map on the
skew-Hermitian part is onto with kernel su(N). For the actual complete
Frobenius-orthonormal basis X_i, `SUNCasimir` proves the matrix identity

```text
Σ_i X_i² = −c_F I,       c_F = (N²−1)/N.
```

The sum of squares is basis-independent by Parseval. Conjugation by any
unitary is a real-linear isometry of su(N), so the sum commutes with every
unitary. Diagonal signs make its off-diagonal entries vanish, swaps equate
its diagonal entries, and the trace determines the scalar. This is the
Frobenius convention of #36, not the differently normalized round SU(2)
metric. `SUNCompleteness` proves the full matrix contractions by expanding
in that same actual orthonormal basis, then complex-linearly decomposing
each traceless matrix into its Hermitian/skew parts:

```text
Σ_i tr(X_i A) X_i = −A + tr(A) I/N,
Σ_i X_i A X_i     = −tr(A) I + A/N.
```

These are standard Casimir/Fierz identities, not asserted as novel
representation theory. They are proved from the original matrix-group
definitions here, with no imported generator normalization.

**Genuine Haar moments.** `SUNMoments` uses determinant-one paired phases,
row signs and signed row swaps, all actual members of SU(N). From the
unitary column norm and Haar invariance it derives E|U_ij|²=1/N and
E(Re U_ij)²=1/(2N). For N≥3 independently flipping two rows (one outside
a chosen distinct pair) kills cross diagonal real moments. For N=2 the
adjugate identity instead forces conjugate diagonal entries. Thus for
the normalized real fundamental trace O=t(U),

```text
E_Haar O = 0,
σ_N² := E_Haar O² = 1/4      (N=2),
                    1/(2N²) (N≥3).
```

The same identities hold for every frozen staple by Haar translation.

**Actual differential spectrum of the trace sector.** The modules
`SUNHaarIBP`, `SUNPlaquetteComm`, and `SUNQuadraticTrace` prove derivatives
along the original actual matrix-exponential basis flows. Differentiation
under Haar is justified by compactness, continuous witnessed derivatives
and translation invariance. Consequently the selected-link positive
Laplace differential expression K satisfies KO=c_F O and
Σ_i |X_i O|²≤1/N. For twice axis-differentiable waves the exact product
commutator is

```text
K(Of) − O Kf = c_F Of − 2 Σ_i (X_i O)(X_i f),
|K(Of) − O Kf − c_F Of|² ≤ (4/N) Σ_i |X_i f|².
```

For the actual holonomy V=u a, z=tr(V), w=tr(V²), the verified degree-two
identities are

```text
K(z²)    = α z² + 2 w,
K(w)     = α w + 2 z²,
K(|z|²)  = 2N (|z|² − 1),
α = 2 c_F − 2/N = 2N − 4/N.
```

Every identity is on the actual matrix trace functions, with first and
second derivatives witnessed, rather than a postulated operator table.

**Explicit local Poisson test and rigidity.** For N≥3, α>2. Define

```text
P(V) = 1/(2N²) [ |z|²/(2N)
                  + α Re(z²)/(α²−4) − 2 Re(w)/(α²−4) ].
```

For N=2 use instead P=|z|²/16, since the SU(2) trace is real. Directly
substituting the verified quadratic identities gives

```text
K P = O² − σ_N²
```

for all N≥2. The analogous mean Poisson solution is O/c_F. The actual
gradients of these explicitly constructed tests have a uniform bound B_N
on the compact group, independent of the frozen staple (right translation)
and every other lattice link. The real form wave has exactly the original
continuous witnessed axis derivatives. Integration by parts with
(X_i P) f² gives

```text
∫ (K P) f² = 2 ∫ Σ_i (X_i P) f (X_i f).
```

Young's inequality yields, for every t>0, the following bound on the actual
full finite-product state after integrating the remaining links (Fubini):

```text
|mean(O)|           ≤ t B_N M + K_e/t,
|moment(O²) − σ_N² M| ≤ t B_N M + K_e/t.
```

Here M is the state's squared L² norm and K_e the selected electric
Dirichlet form. Both inequalities extend to the actual complex form
through exact real/imaginary splitting; the weighted complex observable
is proved equal to the genuine integral against |ψ|².

Combining the strong local form comparison from #36, for a normalized
state with E≤E₀+b one has κK_e≤b+Jk. Let σ=σ_N² and choose
t=σ/(8(B_N+1)), ε=tσ/8. If b+Jk≤κε, both moment errors are at most σ/4.
As 0<σ≤1, the normalized plaquette variance is at least σ/2. All such
real and complex near-bottom states satisfy this inequality.
Normalized real near-bottom states actually exist by taking a witness
from the independently defined variational energy infimum and rescaling:
for J>0 and J+Jk≤κε this gives a genuine state with E<E₀+J and

```text
Var(plaquette) ≥ 1/8      (N=2),
                1/(4N²) (N≥3).
```

This volume-independent theorem is verified for the actual form and
observable, not merely a reformulation or a test of a small truncated
matrix. The explicit local Poisson solution removes the separate need for
a global Haar Poincaré estimate in proving this particular fluctuation
certificate. It does **not** yet construct the closed self-adjoint
Hamiltonian or certify an actual spectral band or its dynamics. Entropy,
optimal representation truncation, weak-coupling infrared control,
and continuum identification remain separate proof obligations.

**Verification.** Scoped Lake build of `SUNObservableRigidity` and the
eight new dependencies: 6,105 jobs, pinned Lean 4.38.0 nightly
(2026-12-13). The exact export contains all 117 public theorem roots,
with just `propext`, `Classical.choice`, and `Quot.sound` as axiom
records. Independent leanchecker-paranoid accepted the complete export;
con-leche and con-ron in verified mode each accepted 45,426 declarations.
Export SHA-256:
`a00af7c29138b8e6b54c7fd9b5e4c55d38aaf28b80572d1fdb1d20e2de55a8cf`.

## Analytical Wilson Gram control

[Local Taylor frame](../lean/MassGap/QuantumRigidity/WilsonLocalTaylor.lean) · [Wilson Gram frame](../lean/MassGap/QuantumRigidity/WilsonGramFrame.lean) · [Real Gram projection](../lean/MassGap/QuantumRigidity/RealGram.lean)

**Scope.** The following argument concerns the actual finite rectangular spatial SU(2) Wilson transfer operator, with vertex Haar gauge averaging and the same normalization as [TransferKernel](../lean/MassGap/VolumeGap/TransferKernel.lean). It gives an explicit physical frame that captures an entire prescribed energy band, without assuming any mass gap. The infinite-volume and continuum coercivity problems remain open.

Let $n$ be the number of spatial links. Write $K_\beta=M Q A_\beta Q M$, with spatial half-weight $M(U)=\exp(\beta S_{\rm spatial}(U)/2)$, vertex-Haar gauge projection $Q$, and the product temporal factor

$$k_\beta(u,v)=\exp(\beta\langle u,v\rangle),\qquad u,v\in S^3.$$

The usual constant shift in the Wilson action cancels from the normalized transfer. The reference vacuum eigenvalue $\kappa_\beta$ is the existing positive Wilson Perron eigenvalue, not an assumed mass scale.

For $\beta\ge0$, use the one-sided local polynomial

$$k_{\beta,d}(u,v)
=e^{-\beta}\sum_{j=0}^d
\frac{\beta^j(1+\langle u,v\rangle)^j}{j!},\qquad
\rho_d=\frac{(2\beta)^{d+1}}{(d+1)!}.$$

Taylor's remainder on $0\le x=\beta(1+\langle u,v\rangle)\le2\beta$ proves

$$0\le k_{\beta,d}\le k_\beta,\qquad
k_{\beta,d}\ge(1-\rho_d)k_\beta.$$

If $\rho_d\le1$, multiplying over links and applying the exact spatial weights and gauge Haar average gives

$$(1-\rho_d)^n K_\beta(U,V)
\le K_{\beta,d}(U,V)\le K_\beta(U,V).$$

In particular the absolute kernel error is bounded by $\epsilon_d K_\beta$, with

$$\epsilon_d=1-(1-\rho_d)^n\le n\rho_d.$$

For $d+1\ge4e\beta$, Stirling's bound gives $\rho_d\le2^{-(d+1)}$. Thus the local polynomial degree required for a specified small error grows linearly in the bare coupling parameter and only logarithmically in the spatial volume and inverse error.

**Exact finite frame.** Let $a(u)=(1,u_0,u_1,u_2,u_3)$. The identity
$1+\langle u,v\rangle=\sum_{\alpha=0}^4 a_\alpha(u)a_\alpha(v)$
expands each retained term into a sum of separable tensor-coordinate words. Multiplying over all links yields finite weighted words $\phi_w$, with the true spatial half-weight included exactly. Since the unprojected kernel is invariant under simultaneous vertex gauge action on the two slices, one Haar average equals the double Haar average. Therefore the exact approximate kernel is

$$K_{\beta,d}(U,V)=\sum_w c_w (Q\phi_w)(U)(Q\phi_w)(V),\qquad c_w\ge0.$$

The frame subspace $V_d=\operatorname{span}_{\mathbb R}\{Q\phi_w\}$ is physical and finite dimensional. The range of the corresponding operator $A_d$ lies in $V_d$, and no claim of linear independence is required.

**Analytical operator and Gram bound.** For any $f\in L^2$, the pointwise relative error implies

$$|(K_\beta-A_d)f|\le\epsilon_d K_\beta |f|.$$

Taking $L^2$ norms gives $\|K_\beta-A_d\|\le\epsilon_d\|K_\beta\|=\epsilon_d\kappa_\beta$. The equality uses the actual Wilson Perron eigenvalue and positive self-adjoint spectral decomposition. Let $P_d$ be the orthogonal projection onto $V_d$. Since $(I-P_d)A_d=0$,

$$\|(I-P_d)K_\beta h\|\le\epsilon_d\kappa_\beta \|h\|
\quad\text{for every }h.$$

For any finite combination $f=\sum_i z_i e_i$ of true orthonormal Wilson eigenvectors with $\lambda_i\ge\kappa_\beta e^{-b}>0$, set $h=\sum_i(z_i/\lambda_i)e_i$. Then $K_\beta h=f$ and $\|h\|\le e^b\|f\|/\kappa_\beta$. Orthogonal Pythagoras proves the all-state Gram retention inequality

$$(1-\epsilon_d^2 e^{2b})\|f\|^2
\le\|P_df\|^2\le\|f\|^2.$$

The threshold is a definition of a spectral band, not a spectral gap hypothesis. In particular the entire band embeds injectively into the independently constructed finite frame when $\epsilon_d e^b<1$. Compactness gives finitely many eigenvectors in any positive-threshold band. Nothing needs to be inferred from overlap with a fixed set of plaquette observables.

For the frame vectors $W_i=Q\phi_i$, the exact real Gram matrix $G_{ij}=\langle W_i,W_j\rangle$ and response $r_i(f)=\langle W_i,f\rangle$ reuse the generalized-inverse construction in [PackingGram](../lean/MassGap/QuantumRigidity/PackingGram.lean). The finite-dimensional linear-algebra theorem furnishes $B$ with $GBG=G$ even if $G$ is singular. The normal equations imply

$$P_df=\sum_i (Br(f))_i W_i,\qquad
\|P_df\|^2=\sum_i r_i(f)(Br(f))_i.$$

These are identities for the actual orthogonal projection and do not assume any lower bound on the physical spectrum.

**Physical applications.** This estimate separates state-space truncation from spectral inference in finite-volume lattice spectroscopy and independently calibrated lattice refinement. It provides gauge-invariant low-energy state and Gram error control without relying on trial-state overlap. It is not a proof of spectral coercivity uniform in spatial volume or of existence/identification of the continuum Yang–Mills theory. It is also not a result for the Kogut–Susskind continuous-time Hamiltonian without a separate identification.
**Lean statements.** The main results are `YMMassGap.WilsonLocalTaylor.kernel_sandwich`, `localKernel_expansion`, `localTransfer_error`, `localFrame_le_physSpace`, `local_physical_gram_retention`, `physical_gram_degree_bound` and `localGram_value`, together with `YMMassGap.WilsonGramFrame.exact_wilson_gram_innovation`. The scoped build passes on the repository's pinned Lean 4.38.0 nightly (2026-12-13); all 56 audited theorem roots use only `propext`, `Classical.choice`, and `Quot.sound`.
The export contains all 56 roots. Independent replay passed `leanchecker-paranoid`, `con-leche --verified`, and `con-ron --verified` (46,220 declarations in the verified root closure for the latter two). The exact scoped command is `lake build MassGap.QuantumRigidity.WilsonGramFrame MassGap.QuantumRigidity.WilsonLocalTaylor`.

### Gram traces and the Wilson gap

The [Gram trace extension](../docs/gram_trace.md) gives a finite matrix test equivalent to the strict thermal inequality at each SU(2) coupling and box size. It also treats squared kernels for compact groups. The physical decay result assumes a realized Wilson family and a bound on its excited trace at bounded physical time. The weak-coupling bound remains open.
