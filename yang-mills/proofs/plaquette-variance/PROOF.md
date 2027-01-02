# Plaquette variance at strong coupling

Use the [finite SU(N) form](../link-energy/PROOF.md) with $\kappa>0$ and $J\ge0$. Fix any of the $k$ plaquettes through the selected link. Its observable is $O=\mathop{\mathrm{Re}}\mathop{\mathrm{tr}}(U_p)/N$.

**Theorem.** For each $N\ge2$ there is an $\varepsilon_N>0$ independent of the volume. Every normalized real or complex form state with $E(f)\le E_0+b$ and $b+Jk\le\kappa\varepsilon_N$ satisfies
```math
\mathop{\mathrm{Var}}\nolimits_{|f|^2}(O)\ge
\begin{cases}
1/8 & N=2,\\
1/(4N^2) & N\ge3.
\end{cases}
```
([`strong_form_plaquette_variance`](../../lean/MassGap/QuantumRigidity/SUNPlaquetteVariance.lean#L287), [`complex_strong_form_plaquette_variance`](../../lean/MassGap/QuantumRigidity/SUNPlaquetteVariance.lean#L450))

## Proof

**1. Haar average.** Freeze the other links. Haar translation removes the staple. The first moment is zero. Each real diagonal entry has second moment $1/(2N)$ by row symmetry, phase invariance and the unit column norm. For $N\ge3$ changing the signs of one chosen row and a third row kills each cross term. For $N=2$ the diagonal entries are complex conjugates. Hence the Haar second moment $s$ is $1/4$ for $N=2$ and $1/(2N^2)$ otherwise. ([`trace_reSq_mean`](../../lean/MassGap/QuantumRigidity/SUNMoments.lean#L230))

**2. Solve the two Poisson equations.** Write $L=-\sum_iX_i^2$ for the selected-link Laplacian in the Frobenius basis, $c=N-1/N$, $z=\mathop{\mathrm{tr}}U_p$ and $w=\mathop{\mathrm{tr}}(U_p^2)$. The [basis contractions](../../lean/MassGap/QuantumRigidity/SUNCompleteness.lean) and the [product rule](../../lean/MassGap/QuantumRigidity/SUNQuadraticTrace.lean) give, with $\alpha=2N-4/N$,
```math
LO=cO,\qquad L(z^2)=\alpha z^2+2w,\qquad Lw=\alpha w+2z^2,\qquad
L|z|^2=2N(|z|^2-1).
```
Thus $L(O/c)=O$. For $N\ge3$ take
```math
P=\frac1{2N^2}\left(\frac{|z|^2}{2N}+
\frac{\alpha\mathop{\mathrm{Re}}(z^2)-2\mathop{\mathrm{Re}}w}{\alpha^2-4}\right).
```
For $N=2$ take $P=|z|^2/16$. In both cases $LP=O^2-s$. ([`secondPoisson_lap`](../../lean/MassGap/QuantumRigidity/SUNPlaquettePoisson.lean#L150))

**3. Compare moments.** For either test $Q=O/c$ or $Q=P$, compactness and right translation bound $\sum_i|X_iQ|^2$ by $B_N$ independently of the staple. [Haar integration by parts](../../lean/MassGap/QuantumRigidity/SUNHaarIntegration.lean) against $|f|^2$ and Young's inequality give, for every $t>0$,
```math
\left|\int (LQ)|f|^2\right|\le tB_N+K_e(f)/t.
```
The link bound gives $\kappa K_e(f)\le b+Jk$. Choose $t=s/(8(B_N+1))$ and $\varepsilon_N=ts/8$. Each moment differs from its Haar value by at most $s/4$. The variance is therefore at least $3s/4-(s/4)^2\ge s/2$. For $J>0$ and $J(k+1)\le\kappa\varepsilon_N$, take $b=J$. The Rayleigh infimum supplies a normalized real state with $E(f)< E_0+J$ and hence the same variance bound. (`exists_strong_form_plaquette_fluctuation`)

## Round SU(2) normalization

In the quaternion basis a sufficient condition for the same $1/8$ bound on a real state is $3\pi^2(b+Jk)\le\kappa/4096$. Three axis rotations and Cauchy–Schwarz give the [Haar Poincaré inequality](../../lean/MassGap/QuantumRigidity/SU2HaarPath.lean). If $A$ is the average of $f$ in the selected link, then $`F=\|f-A\|^2\le3\pi^2K_e(f)`$. Replacing $f^2$ by $A^2$ changes either moment by at most $2\sqrt F$. The moments against $A^2$ are $0$ and $(1-F)/4$, which give the bound. ([`strong_form_plaquette_variance`](../../lean/MassGap/QuantumRigidity/SU2PlaquetteVariance.lean#L258))

## Plaquette commutator

For a real wave with two continuous derivatives along each axis, the product rule and $LO=cO$ give
```math
L(Of)-O Lf-cOf=-2\sum_i(X_iO)(X_if).
```
By Cauchy–Schwarz the square of this remainder is at most $4\sum_i|X_iO|^2\sum_i|X_if|^2$. The first sum is at most $1/N$ in the [Frobenius basis](../../lean/MassGap/QuantumRigidity/SUNPlaquetteCommutator.lean#L179) and at most $1$ in the [round SU(2) basis](../../lean/MassGap/QuantumRigidity/SU2PlaquetteCommutator.lean#L177), where $c=3$.

## Limits

The estimate concerns the variance at one time. It gives no lower bound on the excitation energy.
