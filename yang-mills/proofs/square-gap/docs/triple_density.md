# Three link densities

## Statement fixed 26 December 2026

Keep [the Wilson range](wilson_range.md) and its four-link conditional law. For $r\ge0$, let $k_r(x,y)=\exp(r x\cdot y)/Z(r)$ on the sphere of unit quaternions with Haar probability. Here $Z$ is the single-link normalizer. Write $T_r$ for integration against $k_r$ and $u(r)=I_2(r)/I_1(r)$, with $u(0)=0$.

For $r,s,t\in[0,13/4]$ put $m=u(r)u(s)u(t)$ and take $D$ to be the integral kernel of $T_rT_sT_t$. The [two inequalities](../lean/SquareGap/Range/TripleTest.lean) are to hold pointwise on the full sphere, including $m=0$.
```math
D\le (1+3m^2/2)k_{4m},\qquad
T_bD\ge (1-m^2/4)T_b k_{4m}\quad(0\le b\le13/20).
```

These bounds address a loss in using successive conditional pair estimates for the projection of a single-link observable onto the other three links. The product of the other three links has a density of this form up to isometries. In a variance comparison the upper bound is needed before averaging and the lower bound only after averaging. The proposed argument uses the [character expansion](character_tails.md), estimates for the first four consecutive Bessel ratios, and geometric bounds on all remaining terms. These auxiliary statements by themselves do not give a new coupling interval for the gap.

## Projection statement

Let $S$ be the four-link log density $b\tau(U_0U_1U_2^{-1}U_3^{-1})+\sum_i h_i\cdot U_i$ with $0\le b\le13/20$ and $`\|h_i\|\le13/4`$. For each of its four indices $i$ let $`m_i=\prod_{j\ne i}u(\|h_j\|)`$. For every centered element $F$ of the closed single-link space at $i$, [the target](../lean/SquareGap/Range/AggregateTest.lean) is
```math
\|P_{-i}F\|^2\le
\left(1+\tfrac95 m_i^2\right)\frac{b^2}{4}\,
\mathop{\mathrm{cap}}\left((\|h_i\|-b)_+\right)\|F\|^2
```
where $P_{-i}$ projects onto the closed space of functions of the three other links under the Gibbs law. The local cap is $1/(1+\sqrt{9+k^2})$. The aim is to compare the numerator and denominator of the regression variance separately with the corresponding quantities for a two-spin model.

## Proof

Write $\rho_n$ for the single-link multiplier of $U_n$. In the [convolution formula](../lean/SquareGap/Range/SmoothedSeries.lean) every integration multiplies the coefficient of degree $n$ by the new $\rho_n$. Thus the three-link multipliers $z_n$ satisfy $z_1=m$. The [ratio estimates](../lean/SquareGap/Range/PinRatios.lean) give
```math
m\le 27/125,\quad
\tfrac8{27}m^2\le z_2\le\tfrac{12}{25}m^2,\quad
z_3\le\tfrac3{25}m^3,\quad z_4\le\tfrac9{500}m^4 .
```
The [remainder](../lean/SquareGap/Range/SeriesRemainder.lean) starting with degree four has absolute value at most $m^4/2$. For $x$ the scalar product of the arguments the [upper estimate](../lean/SquareGap/Range/TripleEnvelope.lean) reduces to
```math
1+4mx+(21x^2/4-7/8)m^2+2m^3|x|+m^4/2
\le (1-7m^2/10)e^{4mx}.
```
The [exponential bound](../lean/SquareGap/Range/CubicExponential.lean) uses a cubic lower Taylor polynomial, split by the sign of $x$, and $(1-2m^2)Z(4m)\le1$.

After one more integration the [lower estimate](../lean/SquareGap/Range/TripleAverage.lean) compares just degrees zero through two. The reference exceeds the three-link expression there by at most $m^2/6$. Each remaining series has absolute value at most $m^2/60$. Their combined error is at most $m^2/5$ and the averaged reference is at least $4/5$.

For a fixed link put $x=U_i$ and $y=\mathrm{staple}_i(U)$. Under the independent pin laws, $x$ has density $k_a(u,x)$ where $`a=\|h_i\|`$ and $u$ is a direction of $h_i$. [Haar invariance](../lean/SquareGap/Range/StapleLaw.lean) successively removes the three other directions, giving $y$ density $D(y,c)$ where $c$ is the staple of those directions. A direction can be chosen arbitrarily when its field vanishes.

In the actual law and in the reference law the unnormalized integrals are
```math
J_K(F)=\int k_a(u,x)k_b(y,x)K(y,c)F(x,y)\,dx\,dy
\qquad (K=D\text{ or }K=k_{4m}).
```
For an observable $f(x)$ the regression $g(y)$ is the same under both laws. The reference is a [two-link section](../lean/SquareGap/Range/ReferencePins.lean) of a square with the other two spins fixed to the identity. Its maximal correlation squared is at most $q^2=b^2\mathop{\mathrm{cap}}((a-b)_+)/4$. Applying this to $f$ and $g$ gives
```math
J_{k_{4m}}((g-z)^2)\le q^2 J_{k_{4m}}(f^2)
```
with $z$ the reference mean of $g$. [Compare](../lean/SquareGap/Range/LawComparison.lean) the left side in the $y$ variable and the right side after integrating in $y$. The cost is at most
```math
\frac{1+3m^2/2}{1-m^2/4}\le 1+9m^2/5.
```
The true-law normalization cancels. Orthogonality to every continuous function of the other three spins [identifies the projection](../lean/SquareGap/Range/StapleProjection.lean) with $g(y)$. The inequality with the actual variance on the left is closed, so it extends to the [completed space](../lean/SquareGap/Range/AggregateProjection.lean).

Lean checked `Ball.triple_upper`, `Ball.triple_lower` and `Ball.aggregate_bound` with only propext, Classical.choice and Quot.sound. A separate reader compared the three statement types and definitions with the fixed statements above.
