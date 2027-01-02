# Normal-circle tests

The reference is the supplied research draft *The normal circle in scalar curvature surgery*, dated 29 December 2026. Its SHA-256 is `d0255f41400528a473f49d53e22398142e0448b68f0abd644640371c04a3fcbb`. The PDF stays outside the repository. Its statements below are background, except for the explicit Lean results linked here.

## Two integrations

The [`gln` cuspidality condition](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8626-L8648) requires vanishing along the unipotent directions themselves. The [cyclic projection argument](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AutomorphicForms/GeneralLinear/NumberFields/TraceFormula/LatticeComparison/CyclicSubspaceProjection.lean) suggests testing which linear functionals actually annihilate the span of translates. In this application the relevant functional integrates along a normal circle in a **single** sheet. [The arithmetic cover predicate](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L15347-L15351) has a different domain. No arithmetic theorem is used as a geometric input.

Write $L$ for a lift of a filled patch $\mathbb C\times\mathbb R^3$, with injective projection to the base. [`lift_tube` and `lift_returns`](../lean/FiniteGLR/NormalCircle.lean) give existence of lifts for surjective coverings and show that a loop in a filled patch returns to the same point in any lift. In particular its meridian has trivial deck holonomy.

For a finite deck group let $D_cf(x)=\sum_a f(a x)c(a)$ with $c$ valued in a real Banach space. On a connected Hausdorff sigma compact smooth five-dimensional covering space, [`normalAverage_deckSum`](../lean/FiniteGLR/NormalCircle.lean) constructs one smooth scalar function $f$ for any compact set of base parameters and bounded interval of radii. Simultaneously for all such coefficients, all sheets and the indicated parameters,
```math
  \frac1{2\pi}\int_0^{2\pi}D_cf\big(gL(re^{i\theta},y)\big)\,d\theta=c(g^{-1}).
```
Take a bump equal to one on the chosen compact patch and zero on its other deck translates. Therefore for fixed $r,y$, annihilation for **every** smooth input and on every sheet forces $c=0$. Even when $\sum_a c(a)=0$ so the sum over sheets vanishes everywhere, the displayed circle average can remain nonzero. This test does not exclude cancellation for a specially chosen input.

## Logarithmic interval

For $t=\log(s/r)$ and $L=\log(d/r)>0$, the leading normal energy on one angular mode of absolute frequency $k\ge0$, with inner value $x$ and penalty $a$, is
```math
  4\int_0^L (u'^2+k^2u^2)\,dt-a x^2 .
```
[`Collar.sharp_costs`](../lean/FiniteGLR/CollarEnergy.lean) proves that the following are attained minima for real $C^1$ profiles on the real line.

| Outer value | $k=0$ | $k>0$ |
|---|---|---|
| $u(L)=0$ | $(4/L-a)x^2$ | $(4k\coth(kL)-a)x^2$ |
| free | $-ax^2$ | $(4k\tanh(kL)-a)x^2$ |

Subtract the solution of $v''=k^2v$ with the given inner and natural or prescribed outer condition. The remainder is the nonnegative energy of $u-v$. For $x=1$ the outer-zero problem has a negative value for some length exactly when $4k<a$. At $a=2$ this includes $1/3$. Frequency $1/2$ gives a nonnegative outer-zero problem but a negative free minimum at every finite length. These are one-dimensional statements. They do not supply a flat bundle or a global test.

## Remaining implication

For the two-belt exterior $W_r$ let $P$ average boundary values in the angle at **each** point of each core. The draft's Lemma 1 gives a nonpositive test for
```math
 B(u)=\int_{W_r}(4|du|^2+R u^2)+2\int_{\partial W_r}H u^2 .
```
Theorem 6 shows that this sign occurs near a small tube even in a closed manifold of positive scalar curvature. In particular the $k=0$ outer-zero test above is negative for $L>2$. Theorem 7 counts a number of escaping negative directions of order $r^{-3}$. Theorem 8 supplies local negative tests on reverse fillings under its annulus assumption.

To complete the proposed counterexample via Corollary 10(2) one needs, for **every** positive-scalar-curvature metric $g$ on the specified threefold cover and corresponding averaged inverse metric $h$ on the base,
```math
 \liminf_{r\downarrow0}\ \inf_{\substack{0\ne u\in H^1(W_r)\\ P(u|_{\partial W_r})=0}}
 \frac{B_{W_r,h}(u)}{\|u\|_{L^2(W_r,h)}^2}\le0 .
```
The unrestricted sign gives no upper bound for this restricted infimum. The sign of this expression remains open here.

## Quasiperiodic normal fields

The [two-variable statement](../lean/FiniteGLR/TwistedStatement.lean) fixes the seam $u(t,2\pi)=zu(t,0)$ for every real $t$. The functions on $\mathbb R^2$ are complex, with continuous first partial derivatives and $C^1$ coordinate slices. There is no derivative matching condition at the seam. Put $`M=\int_0^{2\pi}|u(0,\theta)|^2\,d\theta=2\pi`$. The expression minimized is
```math
 4\int_0^L\int_0^{2\pi} (|u_t|^2+|u_\theta|^2)\,d\theta\,dt-aM.
```
This penalty applies to the whole trace. In Theorem 6 of the draft $a_r$ modifies only the mean. The two penalties agree at $a=2$ and on a pure mean at general $a$.

[`cylinder_costs`](../lean/FiniteGLR/PureMode.lean) gives exactly the entries of the preceding table times $2\pi$ with $x=1$ and $k=\mathop{\mathrm{dist}}(q,\mathbb Z)$ for $z=e^{2\pi iq}$. [`projected_costs`](../lean/FiniteGLR/PureMode.lean) gives the same formula with $k=1$ if $z=1$ and only the inner trace is required to have zero mean. For this projection, $a=2$ and Dirichlet outer condition, every value exceeds $4\pi$.

The proof takes [shifted Fourier coefficients](../lean/FiniteGLR/Angular.lean). Integration by parts at the seam gives the multiplier $i(q+m)$ for the angular derivative. The [radial estimate](../lean/FiniteGLR/Radial.lean) applies separately to the real and imaginary parts. For a missing frequency the inner trace coefficient is zero, so its contribution is nonnegative regardless of its values farther out. [`Section.normal_lower`](../lean/FiniteGLR/Cylinder.lean) sums the lower bounds over finite sets and uses Parseval to pass to the limit. [`achieves`](../lean/FiniteGLR/PureMode.lean) realizes equality with a pure wave.

[`twist_criterion`](../lean/FiniteGLR/PureMode.lean) states that for a unit complex number $z$, at $a=2$ there is a negative outer-zero value for some length precisely when $z\ne-1$. [`half_free_cylinder`](../lean/FiniteGLR/PureMode.lean) still gives a negative value at $z=-1$ with a free outer end for every finite positive length.

## Meridian characters

[`meridian_criterion`](../lean/FiniteGLR/Meridian.lean) treats the group $A=\mathbb Z^k\times(\mathbb Z/3)^d$ and the reduction map $f$ to $(\mathbb Z/3)^{k+d}$, with meridians $3e_i$ in the free factors. The paper motivates $k=2,d=3$. The algebraic theorem does not prove that these groups and this homomorphism are realized by the manifolds in the draft.

For any character $\chi:A\to S^1$, absence of the preceding local negative outer-zero tests at **all** meridians is equivalent to
```math
  \chi(x,y)=(-1)^{\sum_i x_i}\rho(f(x,y))
```
for some character $\rho$ of the filled group. Indeed $\chi(3e_i)$ must equal $-1$ for each $i$. Dividing by the displayed sign then makes the character trivial on the kernel of $f$. When $k>0$ these characters cannot extend across the disks. Every extending character permits a negative test at each meridian. [`odd_negative`](../lean/FiniteGLR/Meridian.lean) also gives the test for every phase of odd order.

The cylinder energy omits the derivatives along the three-dimensional core, scalar curvature, metric errors and the volume denominator in the Rayleigh quotient. A sign on this cylinder alone says nothing about the sign on the whole exterior.
