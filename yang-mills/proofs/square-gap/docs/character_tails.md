# Electric character tails

## Statement fixed 26 December 2026

Use the repository's [SU(2) characters](../../../lean/MassGap/Defs.lean), [Weyl coefficients](../../../lean/MassGap/Quantum/SU2Harmonic.lean), [Bessel integrals](../../../lean/MassGap/Lattice/MassGapTransfer.lean) and [Haar measure](../../../lean/MassGap/QuantumRigidity/WassersteinBessel.lean). Write $U_n$ for the Chebyshev polynomial of the second kind, $\rho_n(b)$ for the Wilson character coefficient divided by $(n+1)$ times the constant coefficient and $u(b)$ for the normalized mean. For $b>0$, $\rho_n(b)=I_{n+1}(b)/I_1(b)$. The [locked statements](../lean/SquareGap/Range/CharacterTest.lean) ask for the Haar identity and, for every $b\ge0$, the expansion

```math
\int U_m(g\cdot x)U_n(g\cdot y)\,dg
=\mathbf{1}_{m=n}\frac{U_m(x\cdot y)}{m+1},
\quad k_b(x,y)=\sum_{n\ge0}(n+1)\rho_n(b)U_n(x\cdot y),
```

and, whenever $0\le a\le b$, for

$$
0\le\rho_n(b)\le u(b)^n,\qquad
u(b)^n\rho_n(a)\le u(a)^n\rho_n(b).
$$

For every cutoff $N\ge0$ put $R_N(b)$ equal to the single-link kernel $k_b$ minus the terms with $n< N$. The last statement is positive semidefiniteness on every finite sample of

$$
u(a)^N R_N(b)-u(b)^N R_N(a).
$$

The single-link bounds are intermediate results for the [trial cost](magnetic_trial.md). The target remains a volume-uniform [physical gap](wilson_range.md). The proof uses an angular integration by parts on the Haar sphere and a comparison of successive Bessel ratios. It needs no enumeration of spin assignments.

## Derivation

Let $X=g\cdot x$, $Y=g\cdot y$, and $t=x\cdot y$. Differentiating along left multiplication by the three imaginary quaternion directions and summing gives
```math
E[F'(X)G(Y)(t-XY)+F(X)((1-Y^2)G'(Y)-3YG(Y))]=0.
```
This uses the [Haar integration by parts](../../../lean/MassGap/Compensation/Dilation.lean) and [Parseval identity for the three rotations](../../../lean/MassGap/RouteAssembly/SU2SchwingerDyson.lean). Write $J_{k,n}=E[X^k U_n(Y)]$. The polynomial recursion gives $`(1-y^2)U'_n(y)=(n+2)yU_n(y)-(n+1)U_{n+1}(y)`$. It follows that
```math
(k+3)J_{k,1}=2kt J_{k-1,0},\quad
(k+n+4)J_{k,n+2}=(n-k)J_{k,n}+2ktJ_{k-1,n+1}
```
for $k\ge1$. With $d_{k,n}=E[X^k U_n(X)]/(n+1)$, applying this at $t=1$ and using the recurrence for $XU_n(X)$ gives two identities by simultaneous induction,
```math
(k+n+3)d_{k,n+1}=k d_{k-1,n},\qquad
(k-n)d_{k,n}=k d_{k-1,n+1}.
```
Substitution gives $J_{k,n}=d_{k,n}U_n(t)$. Replace $X^k$ by $U_m(X)$ and apply [one-variable orthogonality](../../../lean/MassGap/Quantum/SU2Harmonic.lean) to obtain the projector. The expansion of each monomial is a telescoping sum. Its coefficients are nonnegative, so evaluation at $t=1$ bounds the double series by $\exp(b)$, justifying the exchange of sums.

Put $r_n=I_{n+2}/I_{n+1}$ on $(0,\infty)$ and $r_n(0)=0$. Write $\delta_n=r_n-r_{n+1}$. The Bessel identities give
```math
r_n'=1-r_n^2-\frac{2n+3}{b}r_n=r_n(1/b-\delta_n).
```
A maximum argument on finite intervals gives $\delta_n\ge0$, $b\delta_n\le1$ and $\delta_{n+1}\le\delta_n$. For the last step, $D=\delta_{n+1}-\delta_n$ satisfies
```math
D'=-(r_n+r_{n+1}+(2n+3)/b)D-(4/b-r_n+r_{n+2})\delta_{n+1}.
```
The second term is nonpositive by the bound on $b\delta_n$. Thus $r_n/r_0$ is increasing and $r_n\le r_0=u$. Multiplying over adjacent ratios yields the estimates for $\rho_n$.

Finally each character of the dot product is an integral of rank-one kernels by the projector formula. All remaining character coefficients of the difference in the last statement are nonnegative. Dominated convergence gives the positive quadratic form. The [product version](../lean/SquareGap/Range/CharacterKernel.lean) allows any continuous SU(2)-valued map and any continuous positive kernel on a compact second-countable space with a finite Borel measure. For $N=1$ it compares the normalized excesses.

The four endpoints are `Ball.char_projector`, `Ball.char_series`, `Ball.char_scale` and `Ball.tail_order`. Their axiom reports contain only propext, Classical.choice and Quot.sound. An independent comparison of these statements with the locked definitions confirmed their domains and quantifiers.
