# Averaging the square error

## Statement fixed 26 December 2026

Keep [the Wilson physical range](wilson_range.md) and its endpoints $3/2$ and $11/5$. For a further lower estimate within that target, the [Lean statements](../lean/SquareGap/Range/AngularTest.lean) prescribe the following.

For the SU(2) probability density proportional to $\exp(V\cdot u)$ with $|V|\le73/20$ and any unit quaternion $w$, prove
```math
E_V U_4(u\cdot w)\le 5/24.
```
Here $U_4(t)=16t^4-12t^2+1$. For the [single square](../PROOF.md) with $0\le b\le13/20$ and four external fields of length at most $13/4$, integrate out link $k$ of field length $r$. Fix a third link arbitrarily. For each of the two remaining links $i$ take $s_i\ge0$ either zero or at most its field length minus $\theta=2br\psi'(r^2+b^2)$. Prove that the correlation of every pair of continuous real single-link observables is bounded by
```math
\theta\sqrt{c(s_0)c(s_1)}+\frac34 H,\qquad
H=(br)^2(2\kappa(r^2+b^2)+\kappa((r-b)^2))/3
```
with $c(s)=1/(1+\sqrt{9+s^2})$, $\kappa$ the [upper curvature bound](../lean/SquareGap/Range/Curvature.lean), $\psi(s)=\log Z(\sqrt s)$, and $Z$ the normalized Haar integral of the single-link exponential. At $b=r=0$ the coupling $\theta$ is zero. Finally prove the same full lattice gap statement through $631/1000$.

## Calculation

[The tilted character identity](../lean/SquareGap/Range/CharacterField.lean) gives $E_V U_n(u\cdot w)=\rho_n(|V|)U_n(x\cdot w)$ if $V=|V|x$. For $|V|=0$ any $x$ works. Write $a_n(t)=I_{n+2}(t)/I_{n+1}(t)$ for $t>0$ and $a_n(0)=0$. These functions are increasing and
```math
a_n(t)(2(n+2)+t a_{n+1}(t))=t.
```
Using this three times, with $a_{n+3}\ge0$, gives an upper bound for $a_n$. The product of these bounds for $n=0,\ldots,3$ at $73/20$ is at most $1/24$. Since $|U_4|\le5$ on $[-1,1]$, this gives the first claim.

Set $s=r^2+b^2$, $s_+=(r+b)^2$, $z=\tau(U_\square)$ in the square with the integrated link replaced by its field direction. The tangent approximation to $\psi(s+2br z)$ has deficit $d$. In the Taylor integral the weights are $2(1-u)$, with mean $1/3$. A [supporting line](../lean/SquareGap/Range/TangentBounds.lean) for the lower curvature at $(2s+s_+)/3$ gives
```math
2(br)^2\underline\kappa((2s+s_+)/3)z^2\le d\le 2H z^2.
```
Here $\underline\kappa$ is the lower curvature function. [Monotonicity and 65 rational intervals](../lean/SquareGap/Range/CurvatureGrid.lean) give $2lH z^2\le d$, with $l=77/100$ for $b\le13/20$ or $l=21/25$ for $b\le2/5$. The upper limits for $H$ are $1/100$ and $1/250$, respectively. For the residual $D=3H/4-d$, [completion of a square](../lean/SquareGap/Range/QuarticError.lean) gives
```math
(e^D-1)^2\le(101/100)^2D^2\le(101H/100)^2
 \left(\frac5{16}+\frac9{16}\frac{1-l}{1+l}+\frac14 U_4(z)\right).
```
The endpoint $d=2H z^2$ yields the constant and the character. The other endpoint costs at most the middle term, by $3z^2-4(1+l)z^4\le9/(16(1+l))$. The field for each of the two links under the linear approximation has length at most $13/4+2/5=73/20$. Thus conditioning on either link gives $E[(e^D-1)^2\mid U_i]\le n^2$ for $n=67H/100$ and $n=13H/20$, respectively.

For every function $F$ of just one link and any $G$, the [weighted comparison](../lean/SquareGap/Range/ConditionalTilt.lean) is
```math
|E[(e^D-1)F G]|^2\le n^2 E[F^2]E[G^2].
```
Applying this with $G=F$, $G=1$ and $G$ a function of the other link bounds the normalization, means and mixed term. A reference correlation bound $r_0$ becomes $(r_0+n+n^2)/(1-n)$. Since $r_0\le\theta/4$ this gives the [costs](../lean/SquareGap/Range/MarginalError.lean) $3H/4$ and $7H/10$.

For a second integration the old discrepancy from replacing the first link by its direction also matters. If $q=L(t^2)$ is the [second moment lower bound](wilson_range.md) at the enlarged field $t$, its cost is at most $H(1-3q)-(77H/100)(1-154H/100)q\le H(1-15q/4)$. Add the $7/10$ cost of the new Taylor remainder. The [pair estimate](../lean/SquareGap/Range/ReducedPairs.lean) uses the log-oscillation comparison for the first discrepancy and the conditional estimate for the second.

## Checks

The endpoints are `Ball.source`, `Direction.pair_error` and `Direction.range_bound`. Lean reports only propext, Classical.choice and Quot.sound. The independent statement check confirmed the quantifiers and noted that `Linked` uses continuous real observables. The transfer gap itself is on the physical Hilbert space.
