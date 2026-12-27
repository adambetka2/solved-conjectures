# Quantum rigidity and flexibility

[Quantum rigidity in 4D $SU(N)$ Yang–Mills](../lean/MassGap/QuantumRigidity/) extends the vacuum–thermal rigidity–flexibility framework to all $SU(N)$ ($N \ge 2$, including $SU(4)$ vs. $U(1)$).

[Dynamical GTG](lean/Gromov/Quantum/GTG.lean) · [Proofs](lean/) · [Experiments](experiments/) · [Data](data/)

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
