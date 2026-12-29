# Overlap of projections

This is a route to the [locked Wilson range](wilson_range.md) using the assumptions of [the four-link decomposition](../lean/SquareGap/PairCorrelation.lean). The calculation uses sixteen intervals for the result at $5/8$. The target $11/5$ and intermediate goal $3/2$ are unchanged.

Let $P_{-i}$ be the projection to the other three links and $P_{ij}$ the projection to the two links left on deleting $i,j$. Let $A$ bound the conditional correlations between pairs when both other links are pinned, $B$ when one link is pinned. For $y$ orthogonal to each single link set $z_i=P_{-i}y$. Put $`S_i(x)=\sum_{j\ne i}\|P_{ij}x\|^2`$. The [projection estimate](../lean/SquareGap/Range/ProjectionOverlap.lean) gives this bound for $u_i$ in the range of $P_{-i}$, $0\le w_i\le1$,
```math
\sum_i w_i\big(\|z_i\|^2+2\langle u_i,y\rangle\big)
\le \lambda\|y\|^2+\sum_i w_i
  \left(\frac W D\|u_i\|^2+\frac{\lambda C}{D r}S_i(u_i)\right),
```
where $W=1+3A$, $C=1-A$, $D=\lambda-W$, $r=D-C(1+2B)>0$. Use the bound on $P_{ij}z_i$ before completing the square with $u_i$. This distinguishes the part seen by a pair from the remainder.

For the transfer problem the single-link component is $f_i$ and $`u_i=P_{-i}f_i-\sum_{j\ne i}P_{\{j\}}f_i`$. Take $\lambda=\sum w_i-g$. The [projection costs](../lean/SquareGap/Range/LinkResidual.lean) and [energy inequality](../lean/SquareGap/Range/EnergyBudget.lean) then give a [weighted gap](../lean/SquareGap/Range/ProjectionGap.lean) $g$.


## Proof of the projection estimate

Write $T_i=\sum_{j\ne i}P_{ij}$ and $L=1+2B$. Conditional pair correlation bounds the squared norm of $\sum_i w_i v_i$, for $v_i$ in the range of $P_{-i}$, by
```math
\sum_i w_i(W\|v_i\|^2+C S_i(v_i)).
```
Indeed, the two ranges for $i$ and $j$ intersect on the common pair. Each cross term is bounded on its complement with coefficient $A$. For $v_i=z_i+u_i$, apply the estimate to $`\|\lambda y-\sum_i w_i v_i\|^2\ge0`$. The pair component requires a separate estimate. With the index $i$ dropped, let $s=S_i(z)$, $t=S_i(u)$ and $j=\langle T_i z,u\rangle$. Then $j^2\le st$ and $`\|T_i z\|^2\le Ls`$. The latter uses $B$ and the vanishing projections of $y$ on single links. Thus
```math
(Ds-Wj)^2\le Ls\|Dz-Wu\|^2.
```
Write $R=Dr$. The identity
```math
r(Ds-Wj)^2+CL\lambda^2j^2-LRC(s+j)^2
= D\big(rs-(W+CL)j\big)^2
```
gives
```math
RC(s+2j+t)\le r\|Dz-Wu\|^2+\lambda^2 Ct .
```
For $s=0$ use $j=0$ directly. Substitution and cancellation prove the displayed projection estimate. The improvement is the denominator $D$ in the first coefficient. Only the part projected onto a pair needs the smaller denominator $r$.

## Change of weight

For a two-link potential $S$ with maximal correlation at most $0\le r<1$ and a second potential $T$ with $|T-S-c|\le e$, [Angle.tilt](../lean/SquareGap/Range/CorrelationAngle.lean) gives maximal correlation at most $r+e$. This is an application of the angle comparison for equivalent inner products to the variance forms on functions modulo constants. Compare the variances of the sum and the difference of two rescaled single-link observables. The quotient of normalization constants cancels. Indeed, writing $V_S,V_T$ for the variances, for every rescaling $x,y$ of the two single-link observables one has

$$
(1-r)V_S(x+y)\le(1+r)V_S(x-y).
$$

Minimizing over a constant proves $e^{-e} V_S(f)\le Z V_T(f)\le e^e V_S(f)$ for $Z=E_S \exp(T-S-c)$. For $e<1$, use $(1-e)\exp e\le(1+e)\exp(-e)$ to obtain

$$
(1-r)(1-e)V_T(x+y)\le(1+r)(1+e)V_T(x-y).
$$

Expanding and optimizing the two scales gives the claim, with the case $e\ge1$ following from Cauchy–Schwarz. This applies to both integrations.
