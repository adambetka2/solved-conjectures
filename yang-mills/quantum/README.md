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

## Vacuum-relative cost under spatial blocking

The [blocking estimate](../docs/vacuum_blocking.md) uses the actual Wilson transfer and its positive normalized vacuum. For $k$ disjoint ordered link pairs, $\beta\ge0$, and positive packet degree $m\ge16\beta^2 k^2$, the normalized one-step transfer loss is at least $1/(8e)$ times the squared variation remaining after fitting the vacuum inside each packet. The variation equals the full squared norm on states with vanishing vacuum-weighted packet averages.

One blocked corner misses a nonzero gauge-invariant excitation. Testing all six ordered turns per vertex detects every nonzero continuous vacuum-orthogonal state somewhere on the torus. No uniform lower bound on that detection or continuum mass gap has been established.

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
