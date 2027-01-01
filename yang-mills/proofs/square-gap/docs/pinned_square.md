# Two pinned links

## Statement fixed 26 December 2026

The original [square argument](../PROOF.md) reduces the transfer gap to an inequality over all fields on four links. Is its price condition compatible with the [requested Wilson range](wilson_range.md)? To avoid the explicit upper bound on the coupling in [Prices](../lean/SquareGap/FrozenTime.lean), test only the necessary local inequality.

Take $b=87/100$, $r=5b$, $h_0=h_3=0$, $h_1=h_2=r(1,0,0,0)$. Use the actual four-link measure with log density $b\tau(U_0 U_1 U_2^{-1} U_3^{-1})+\sum_i h_i\cdot U_i$. Write $Q_i$ for the orthogonal projection subtracting conditional expectation on link $i$. With $l_0=l_3=113/800$ and $l_1=l_2=1/4$, [Pin.Obstruction](../lean/SquareGap/Range/PinnedSquare.lean) asks to refute
```math
\forall f\in C(SU(2)^4,\mathbb R),\qquad
\Big\|\sum_i Q_i f\Big\|^2\ge\sum_i(1-l_i)\|Q_i f\|^2 .
```
[Pin.PriceObstruction](../lean/SquareGap/Range/PinnedSquare.lean) asks to rule out any choice of the four price coefficients at every $\beta\ge b$. The two time costs at zero field force the free spatial price below $(1-b/2)/4=113/800$ under the ratio and total constraints. The spatial price at full field is below $1/4$. Thus the local failure would also rule out any proof through this particular budget. This question concerns the method alone. The transfer theorem is a different statement.

The proposed test uses the vector-valued link sum and the vector obtained by replacing either link by the product of the other three. A sum of scalar inequalities, one for each quaternion coordinate, suffices. First pass to a variance bound by duality.

## Duality and the test

Set $H=\sum Q_i$. If the proposed bound holds and $a_i=1-l_i>0$, then for each continuous $F$ of mean zero
```math
\|F\|^2\le\sum_i \frac{\|Q_i F\|^2}{a_i}.
```
Indeed, completing squares gives $`\|F\|^2-\sum_i\|Q_i F\|^2/a_i\le\|F-HG\|^2`$ for all $G$. On replacing $G$ by $G+(F-HG)/5$, the squared residual drops by at least a fifth of the heat bath energy of the residual. The [existing ergodicity bound](../../plaquette-gap/lean/PlaquetteGap.lean) then rules out a strictly positive lower bound. [LossDuality](../lean/SquareGap/Range/LossDuality.lean) proves this argument for any finite link set.

Write $X=U_0$, $A=U_1$, $B=U_2$, $Y=U_3$, $D=AB^{-1}$ and $m=m(b)$, $h=m(r)$ for the axial means under one-link tilts. For a quaternion word $p$ in $A,B$ set $V_p=Xp+Yp^{-1}$ in $\mathbb R^4$. The scalar tests are the coordinates of $F=V_1+t V_D$. Both summands have mean zero. The [conditional means](../lean/SquareGap/Range/PinnedMean.lean) of $X,Y$ are $mYD^{-1},mXD$ respectively. Integrating out $X$ leaves $A,B$ independently tilted with axial mean $h$.

The [summed inner products](../lean/SquareGap/Range/PinnedProducts.lean) give
```math
\begin{aligned}
N&=1+mh^2=\tfrac12\|V_p\|^2,\quad p\in\{1,D,A,B^{-1}\},\\
J&=m+h^2=\tfrac12\langle V_1,V_D\rangle,\\
K&=h(1+m)=\tfrac12\langle V_D,V_A\rangle=\tfrac12\langle V_D,V_{B^{-1}}\rangle .
\end{aligned}
```
The two free energies are each $(1-m^2)(1+t^2+2th^2)$. For the other two, predict $V_D$ by $cV_A$ when updating $B$ and by $cV_{B^{-1}}$ when updating $A$. This [bounds each energy](../lean/SquareGap/Range/ProbeEnergy.lean) by $2t^2((1+c^2)N-2cK)$. The necessary inequality becomes
```math
(1+t^2)N+2tJ\le
\frac{(1-m^2)(1+t^2+2th^2)}{1-113/800}+
\frac{2t^2((1+c^2)N-2cK)}{1-1/4}.
```
At $t=7/50$ and $c=3/4$ this is contradicted by $m\ge21/100$, $h\ge17/25$, both from [Riccati comparison](../lean/SquareGap/Range/MeanBounds.lean). The [conclusions](../lean/SquareGap/Range/PriceBarrier.lean) are `Pin.obstruction` and `Pin.price_obstruction`. They give a limit on the local criterion even if its numerical estimates are replaced by exact ones.
