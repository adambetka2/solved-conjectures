# Prism counts and the square dimension

Keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) on every finite simple graph with Mathlib parameters $99,14,1,2$. Use the rational [square space](../PROOF.md#current-bounds) of dimension $m$. Let $P$ count **unordered** pairs of disjoint triangles joined by three edges. The [crossing count](literature_status.md#what-a-prism-bound-can-prove) is $4158-3P$. Zhang's [reported bound](https://github.com/mxym/math/blob/dbeb57e1a76de9fb370fa9bbc326389211f6bef1/research/conway-99/progress/2026-12-20-crossing-bound-1641/README.md) is $P\le839$. The Lean results below use no external bound.

## The interval

Write $A(t)=t+\mathbf 1_{t\equiv2\pmod4}$. For any such graph, [`prism_profile`](../lean/Conway99/PrismProfile.lean) gives $290\le m\le716$ and $0\le P\le B(m)$.

| $m$ | Scalar ceiling $B(m)$ |
| --- | ---: |
| 290 | 571 |
| 291 | 693 |
| 292 | 695 |
| 293 | 699 |
| 294 through 343 | $693+3A(m-292)$ |
| 344 through 714 | 849 |
| 715 | 819 |
| 716 | 451 |

For graphs the last two rows improve to **810 at $`m=715`$ and 450 at** $`m=716`$ by [`upper_prisms` and `endpoint_prisms`](../lean/Conway99/EndpointRigidity.lean). Equivalently, $P\ge451$ implies $m\le715$ and $P\ge811$ implies $m\le714$. These [additional graph constraints](endpoint_rigidity.md) lie outside the [scalar system](#exact-scope-of-the-converse) whose projection is tabulated here.

For instance $B(340)=837$, $B(341)=840$ and $B(342)=B(343)=846$. The inequality beats 839 when $m\le340$ or $m\ge715$. The middle includes the entire proposed target $450\le m\le550$.

[`prism_inverse`](../lean/Conway99/PrismProjection.lean) gives the inverse for the scalar system. Its upper endpoint is 716 for $P\le451$, 715 for $452\le P\le819$ and 714 for $820\le P\le849$. The lower endpoint is

$$
L(P)=
\begin{cases}
290 & 0\le P\le571,\\
291 & 572\le P\le693,\\
292 & 694\le P\le695,\\
293 & 696\le P\le699,\\
292+t-\mathbf 1_{t\equiv3\pmod4} & 700\le P\le849,
\end{cases}
\qquad t=\left\lceil(P-693)/3\right\rceil .
$$

## The shared counts

Let $g$ count induced grids, $u$ count uncovered squares, $p$ be the period dimension and $k$ the edge kernel dimension. All four are integers. The [grid trade](../lean/Conway99/GridTrade.lean), [balance](../lean/Conway99/PrismBounds.lean), [six prisms per grid](../lean/Conway99/PeriodReach.lean), [period identity](../lean/Conway99/BalancedPeriods.lean) and [residue restriction](../lean/Conway99/GridResidue.lean) give

$$
\begin{aligned}
m+k&=298+p,&g&\le A(p),&6g&\le P,\\
3P&\le2079+9g\le3P+u,&27P+36g+u&\le24948,\\
1956P+16u&\le1641420+396g.
\end{aligned}
$$

The same ordered coincidence count $C$ enters both weighted estimates through [`bend_coincidences`](../lean/Conway99/BentReturns.lean). The prism return mass is $24P$ and the bent mass is $4C$. The [grid cost](../lean/Conway99/CoincidencePrisms.lean), [meeting bound](../lean/Conway99/LinkCount.lean) and [uncovered-square identity](../lean/Conway99/PrismProfile.lean) give

$$
0\le C\le\min\{24(693+3g-P),\ 5544-4P,\ 4u\}.
$$

In particular, at equality $P=693+3g$ the coincidences vanish. [`prism_edge`](../lean/Conway99/PrismProfile.lean) gives

$$
\begin{aligned}
k\ge8 &\Longrightarrow 9P\le5144+19g,\\
k\ge7 &\Longrightarrow 32P\le22177+65g,\quad P\le824 .
\end{aligned}
$$

At $m=290$, $k\le8$ and $p\ge0$ force $k=8$ and $p=g=0$. Hence $9P\le5144$. For $P\ge825$, $k\le6$ forces $p\le m-292$. Using $P\le693+3g$ and $g\le A(p)$ gives the rising part of the bound there. The two edge inequalities control the remaining cases with $k=7,8$. At the other end, [`PrismData.upper`](../lean/Conway99/PrismProfile.lean) uses weights $(7247/50000,1123/50000,3249/125000)$ in the mixed estimate to force $P<820$ for $m\ge715$.

## Exact scope of the converse

[`PrismData` and `PrismWeights`](../lean/Conway99/PrismProfile.lean) specify the entire scalar system. Besides the integer counts $m,P,k,p,g,u,C$ above it uses three nonnegative rationals, cube mass $K$, diagonal gap $D$ and folded fourth trace $F$. It requires

$$
K+2C+12P\le49896,\qquad K+24P+16u\le66528+C,\qquad
F\le693000+56P+\tfrac{10}{3}C .
$$

It includes [`second_test`](../lean/Conway99/EdgeEight.lean) and the inequalities [`weighted_ceiling`](../lean/Conway99/TipCeiling.lean) and [`weighted_bent_test`](../lean/Conway99/EdgeEight.lean) for **all** rational weights in their stated domains. One tuple must work simultaneously. [`prism_data`](../lean/Conway99/PrismProfile.lean) supplies the tuple for a graph.

[`prism_projection` and `prism_inverse`](../lean/Conway99/PrismProjection.lean) prove that the entire system admits a tuple **if and only if** $(m,P)$ lies in the displayed region. [`PrismSupport`](../lean/Conway99/PrismSupport.lean) verifies the weighted inequalities by completing squares, then uses their affine dependence on the counts at each fixed weight. The construction interpolates on intervals and supplies integer counts separately.

* [`crossing_window`](../lean/Conway99/PrismProjection.lean) gives exactly $341\le m\le714$ for each of $P=838,839,840$.
* [`prism_rectangle`](../lean/Conway99/PrismProjection.lean) shows that the compatible counts are exactly $0,\ldots,849$ if and only if $344\le m\le714$. Zero prisms also pass at every other $m$ in the interval.

One witness for the whole interval $344\le m\le714$ at $P=849$ is
```math
k=6,\quad p=m-292,\quad g=52,\quad u=C=D=0,\quad K=39708,\quad F=740544 .
```
At $m=344$ it has $p=g$. Increasing $m$ only increases $p$ and uses the slack in the mixed estimate up to the [`PrismSupport.cap`](../lean/Conway99/PrismSupport.lean) bound of 714.

These are witnesses for inequalities. The definition omits graph realizability and extra conditions such as the full [operator residual](mixed_test.md#tests-on-subspaces). Even imposing $P\le839$ externally leaves $P=839$ throughout the crossing window.

## A rank to control

The [grid witnesses](../lean/Conway99/BalancedWitnesses.lean) act on the symmetric matrices perpendicular to `signs G ⊔ mixed G`. Let $r$ be the rank of these measurements. Inside their common kernel in that space, let $q$ count the dimensions perpendicular to the basic tests. Orthogonality uses $\mathop{\mathrm{tr}}(XY)$ over $\mathbb Q$. These are [`gridRank` and the dimension of `gridRemainder`](../lean/Conway99/PrismRemainder.lean). [`grid_decomposition`](../lean/Conway99/PrismRemainder.lean) is a dimension identity.

$$
m+k=298+p=298+q+r,\qquad r\le g\le r+1 .
$$

[`prism_grid_ranks`](../lean/Conway99/PrismRemainder.lean) gives $6r\le P\le696+3r$ and $8P+15r\le7623$. Equivalently [`prism_remainder`](../lean/Conway99/PrismRemainder.lean) gives a two-sided estimate using $m,k,q$.

$$
6(m+k-q)-1788\le P\le
\min\left\{3(m+k-q)-198,\ \frac{12093-15(m+k-q)}8\right\}.
$$

[`crossing_rank`](../lean/Conway99/PrismRemainder.lean) shows that $P\ge839$ needs $49\le g\le60$, $48\le r\le60$ and $346+q\le m+k\le358+q$. In particular $m\ge450$ then needs $q\ge92+k$. [`prism_improvement`](../lean/Conway99/PrismRemainder.lean) gives $P\le838$ if $r\le47$, $r\ge61$, or both $m\ge450$ and $q\le91+k$. Each alternative needs a further argument. Bounding the part of the common kernel outside the basic tests would address this directly. A global upper bound of 838 would still leave the [existence question](literature_status.md#what-a-prism-bound-can-prove) open.
