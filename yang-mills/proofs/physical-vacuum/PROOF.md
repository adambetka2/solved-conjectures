# Physical vacuum of the periodic SU(N) Hamiltonian

Let $N\ge2$, $L>1$ be integers, and take $\kappa>0$, $J\ge0$. The vertices of the spatial lattice are $(\mathbb Z/L\mathbb Z)^3$, with one positive link $(x,i)$ for each vertex and coordinate direction. For $i< j$ the oriented square based at $x$ has edges $(x,i)$, $(x+e_i,j)$, $(x+e_j,i)^{-1}$ and $(x,j)^{-1}$. On the real Hilbert space $\mathcal H=L^2(SU(N)^E,dU)$ use normalized product Haar measure and the Frobenius-orthonormal basis $X_a$ of $\mathfrak{su}(N)$.

**Theorem.** The closed form of the finite periodic Wilson Hamiltonian

```math
q(f,f)=\kappa\sum_{e,a}\|D_{e,a}f\|_2^2
+J\int\sum_p\left(1-\frac{\mathop{\mathrm{Re}}\mathop{\mathrm{tr}}U_p}{N}\right)|f(U)|^2\,dU
```

has a self-adjoint operator $H$ with compact shifted resolvent. Its restriction $H_{\rm phys}$ to the closed subspace fixed by every vertex gauge transformation is self-adjoint, with compact shifted resolvent, and has a normalized nonnegative eigenfunction $\psi$ at the unrestricted variational bottom $E_0$. It satisfies

```math
\|\psi\|_2=1,\qquad \psi\ge0\ \text{a.e.},\qquad g\psi=\psi\quad(\forall g\in SU(N)^V),\qquad H_{\rm phys}\psi=E_0\psi.
```

The bottom is the original form infimum. Gauge invariance holds in real $L^2$ for each transformation. The operator domain is the actual range of the shifted resolvent. ([`periodicPhysicalVacuum`](../../lean/MassGap/QuantumRigidity/PeriodicLattice.lean), [`physicalHamiltonian_selfAdjoint`](../../lean/MassGap/QuantumRigidity/PhysicalHamiltonian.lean), [`groundEnergy_eq_fullBottom`](../../lean/MassGap/QuantumRigidity/GroundVacuum.lean))

## Proof

**1. Close the electric graph.** For continuous real waves use the actual derivatives of left multiplication by $\exp(tX_a)$, with continuous derivative witnesses. Their graph lies in $\mathcal H\oplus\bigoplus_{e,a}\mathcal H$. The core is an algebra. Coordinate cap functions separate points, so Stone–Weierstrass and continuous-function density give density in $\mathcal H$. Haar integration by parts on each link implies that if waves converge to zero while their derivative vectors converge, every limiting derivative is orthogonal to the dense core and hence zero. Thus projection $i$ from the closed graph $\mathcal G$ into $\mathcal H$ is injective, with dense range. ([`coreLp_dense`](../../lean/MassGap/QuantumRigidity/CoreDensity.lean), [`graphInclusion_injective`](../../lean/MassGap/QuantumRigidity/ClosedGraph.lean))

**2. Compactness.** Local unitary logarithms and Lie–Trotter products reduce small translations to the witnessed axis curves. Cauchy–Schwarz along the curves and Haar invariance bound translation in $L^2$ by the electric graph norm times a modulus tending to zero. On the finite product use normalized continuous nonnegative convolution kernels supported near the identity. Convolution approximates the identity uniformly on the graph unit ball in $L^2$. For a fixed kernel, continuity on the compact product gives uniform boundedness and equicontinuity of the convolutions of that ball, by the $L^1$ bound from Cauchy–Schwarz. Arzelà–Ascoli gives relative compactness. Uniform approximation then gives compactness of $i$. ([`cfgTranslate_local`](../../lean/MassGap/QuantumRigidity/ProductTranslation.lean), [`cfgGraphBall_totallyBounded`](../../lean/MassGap/QuantumRigidity/GraphCompactness.lean), [`graphInclusion_compact`](../../lean/MassGap/QuantumRigidity/ClosedGraph.lean))

**3. Construct the operator.** Write $V=J\sum_p(1-\mathop{\mathrm{Re}}\mathop{\mathrm{tr}}U_p/N)\ge0$ and $`Qf=\sqrt V\,if`$. The bilinear form

```math
B(f,h)=\kappa\langle f,h\rangle_{\mathcal G}+\langle Qf,Qh\rangle
```

is bounded and coercive on $\mathcal G$. By Lax–Milgram, $B(Sz,h)=\langle z,ih\rangle$ defines a bounded linear weak solver $S$. The operator $R=iS$ is compact, positive, symmetric, injective and has dense range. Put $H=R^{-1}-\kappa I$ on $\mathop{\mathrm{ran}}R$. Symmetry follows directly from symmetry of $R$. If $y$ is in the adjoint domain with adjoint value $w$, test against $Rz$ to obtain $R(w+\kappa y)=y$. This proves equality of the adjoint and original domains and actions. Substituting $Sz$ into the form identifies $H$ with the original Wilson form on the core and its closure. ([`inverseShift_selfAdjoint`](../../lean/MassGap/QuantumRigidity/FormResolvent.lean), [`fullClosedForm_core`](../../lean/MassGap/QuantumRigidity/WilsonHamiltonian.lean), [`fullClosedForm_resolvent`](../../lean/MassGap/QuantumRigidity/WilsonHamiltonian.lean))

**4. Ground energy and nonnegativity.** The compact positive resolvent has a normalized eigenvector at its positive norm $`\ell=\|R\|`$. The form lower bound $`B(f,f)\ge\ell^{-1}\|if\|^2`$ follows by expanding the nonnegative defect

```math
\kappa\|f-\ell^{-1}S(if)\|_{\mathcal G}^2
\le B(f,f)-\ell^{-1}\|if\|^2.
```

Equality holds at the ground eigenvector, and core density identifies the variational infimum $E_0=\ell^{-1}-\kappa$. On the core replace a wave $f$ by $\sqrt{f^2+\varepsilon^2}$. The chain rule gives a gradient contraction, and its mass and potential energy approach those of $|f|$. Applied to core approximants of a minimizing state, the defect estimate forces convergence in the closed graph after normalization. The resulting absolute-value wave is again a minimizer and satisfies the actual domain eigenvalue equation. ([`shiftedBilin_defect`](../../lean/MassGap/QuantumRigidity/GroundVacuum.lean), [`closedMinimizer_abs`](../../lean/MassGap/QuantumRigidity/PositiveVacuum.lean), [`closedMinimizer_eigen`](../../lean/MassGap/QuantumRigidity/PositiveVacuum.lean))

**5. Physical sector.** At link $e$ the gauge action is $U_e\mapsto g_{s(e)}U_e g_{t(e)}^{-1}$. Haar invariance makes the pullback an isometry, while the adjoint action is orthogonal for the Frobenius basis. The axis chain rule gives the transformed derivatives and preserves the electric form on the core and on the closed graph. Each oriented square product transforms by conjugation because its consecutive endpoints agree. Cyclicity of trace preserves $V$. Hence the weak solver and resolvent intertwine with the vertex gauge action. The fixed space is a closed subspace. Restriction of $R$ to it is compact, symmetric and injective. Its inverse shift is self-adjoint by step 3. Injectivity and intertwining show its domain is exactly the full operator domain intersected with this subspace, and its action is the restriction of $H$. ([`graphTransform_core`](../../lean/MassGap/QuantumRigidity/GaugeGraph.lean), [`fullPotential_gauge`](../../lean/MassGap/QuantumRigidity/PlaquetteGeometry.lean), [`gauge_resolvent`](../../lean/MassGap/QuantumRigidity/GaugeHamiltonian.lean), [`physicalDomain_iff`](../../lean/MassGap/QuantumRigidity/PhysicalHamiltonian.lean))

**6. Gauge-invariant minimizer.** The orthogonal projection of the constant wave $1$ onto the top eigenspace of $R$ is nonzero, since a normalized nonnegative ground eigenfunction from step 4 has strictly positive Haar integral. The constant wave is fixed by all gauges, and the eigenspace is invariant under their isometries and inverses. Uniqueness of orthogonal projection makes this projection gauge-invariant. Normalize it and take its absolute value as in step 4. Absolute value commutes with gauge pullback. This is a nonnegative gauge-invariant ground eigenvector, at the same unrestricted $E_0$. ([`groundProjection_nonzero`](../../lean/MassGap/QuantumRigidity/GaugeVacuum.lean), [`groundProjection_fixed`](../../lean/MassGap/QuantumRigidity/GaugeVacuum.lean), [`physical_nonnegative_vacuum`](../../lean/MassGap/QuantumRigidity/PhysicalVacuum.lean))

**7. Periodic identification.** The four edges of each square are distinct for $L>1$ and their orientations concatenate around the square. Reindex any selected link to index zero and partition squares according to whether they touch that link. Rotation or reversal of an oriented square puts a touching link in positive orientation, without changing its real trace. The resulting `LocalModel` potential is exactly the sum over all coordinate planes and vertices, without omission or duplication. This discharges the geometry premises of step 6 for the periodic lattice. ([`squareGeometry`](../../lean/MassGap/QuantumRigidity/LatticeModel.lean), [`periodicPotential_exact`](../../lean/MassGap/QuantumRigidity/PeriodicLattice.lean), [`periodicPhysicalVacuum`](../../lean/MassGap/QuantumRigidity/PeriodicLattice.lean))

## Scope

The Hamiltonian formulation is standard, originating with [Kogut–Susskind (1975)](https://doi.org/10.1103/PhysRevD.11.395) and the [general non-Abelian extension by Canning and Förster](https://doi.org/10.1016/0550-3213(75)90173-X). The result here supplies the operator and gauge-sector construction for the repository's existing real finite-lattice form. It proves neither uniqueness nor strict positivity of the vacuum, no estimate on the mass gap, no continuum or thermodynamic limit, and no complex real-time evolution.

## Verification

The [Lean files](https://github.com/adambetka2/solved-conjectures/tree/93b62a5fa5b3be09eb4e2bc51b88898043b5aee4/yang-mills/lean/MassGap/QuantumRigidity) build with the repository toolchain. The axiom audit covered 33 theorem roots, whose export passed `leanchecker-paranoid`. Only `propext`, `Classical.choice` and `Quot.sound` occur. A separate statement review checked the domain, gauge action, periodic potential, normalization and quantifiers.

Run the main checks from the repository root.

```sh
lake build +MassGap.QuantumRigidity.PeriodicLattice
lake env lean --stdin <<'LEAN'
import MassGap.QuantumRigidity.PeriodicLattice
open YMMassGap.SUNRigidity
#print axioms periodicPhysicalVacuum
#print axioms periodicPotential_exact
#print axioms physicalHamiltonian_selfAdjoint
#print axioms physicalResolvent_compact
#print axioms physicalDomain_iff
#print axioms fullClosedForm_core
#print axioms groundEnergy_eq_fullBottom
LEAN
```
