# Weighted rank residual

## Note to Opus, 30 December 2026

Keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) in its [unrestricted form](../../lean/Conway99/MathlibStatement.lean). [Brouwer's table](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html) marks it open. Over $\mathbb Q$, let $m$ be the dimension of [squareSpace](square_correspondence.md) for any $\mathop{\mathrm{srg}}(99,14,1,2)$. The local Lean bounds are $288\le m\le754$ by [edge_gap_bounds](../../lean/Conway99/EdgeGap.lean) and [tip_upper](../../lean/Conway99/TipPairs.lean). Treat estimates by moment order as forecasts. The calculations below are proposals for verification.

**Before counting chains, determine how much error the rank test can afford.** For $m\le500$ the required rank is 1579. For $m<400$ it is 1680. For a contradiction with 288 it is 1792. Use 1579 as the first test of the method and keep the last target in view.

### How much the prism count can change

The gain from 760 to 754 comes from pairing contributions on neighboring squares. In [thin_tips](../../lean/Conway99/TipPairs.lean) the bound $36080-2p$ becomes $34694-2p$ for $p$ prisms. The coefficient of $p$ stays fixed. Substituting $(f,g,l,t,z)=(5,2,207,19/20,205/2)$ and the same estimates as in `tip_upper` into [edge_rank_test](../../lean/Conway99/PrismTrim.lean) gives, on paper,

$$
m\le754+\frac{288-16p}{8405}.
$$

The worst case is $p=0$. Reducing the upper bound on $p$ alone buys nothing here. Even across the entire [interval from 0 to 849](grid_trade.md), the unrounded estimate moves by less than 1.62. This calculation concerns these fixed coefficients. Keep prism terms when they cancel other contributions in a new inequality.

### One inequality to try first

Keep $K=$ `jointMove`, $S=$ `thinSource` and $W=I+tSS^*$ from [the edge calculation](edge_rank.md), with rational $t\ge0$. Fix rational $a,b$ and form

$$
V=aK-bKWK=aK-bK^2-bt(KS)(KS)^* .
$$

$V$ is self-adjoint and its range is contained in the range of $K$. Apply [weighted_rank](../../lean/Conway99/EntryTrace.lean) directly to $V,S,t$ with $z=1$ and use [joint_range](../../lean/Conway99/ThinRank.lean), which bounds $\mathop{\mathrm{rank}}K+m$ by 2079. For a target $m\le u$, it suffices to show

$$
\boxed{\quad
\|V\|_F^2+2t\|VS\|_F^2+t^2\|S^*VS\|_F^2
<2\mathop{\mathrm{tr}}(VW)-(2078-u).
\quad}
$$

The strict threshold uses integer rank. Subtract 1578 for $m\le500$, 1679 for $m\le399$, or 1791 for $m\le287$. The trace on the right is $a\mathop{\mathrm{tr}}(KW)-b\mathop{\mathrm{tr}}((KW)^2)$. It already uses quantities in the present test. Taking $b=0$ and $a=2/205$ at the parameters of `tip_upper` recovers the current normalization.

In a square basis subtract the signed two-step contribution and the edge correction **before squaring each entry**. For the last term use $`S^*VS=aS^*KS-b(KS)^*(KS)-bt(S^*KS)^2`$. Look for identities that make large terms cancel on the same pair of squares, as happens for the prism contribution in [sandwich_prism](../../lean/Conway99/PrismTrim.lean). Keep the common prism variable until the end. Bounding each chain count in absolute value separately can charge twice for contributions of opposite sign.

### Decide whether the calculation is worth formalizing

Write $\mu_j=\mathop{\mathrm{tr}}((KW)^j)$. The proposed lower bound on rank is

$$
2a\mu_1-(a^2+2b)\mu_2+2ab\mu_3-b^2\mu_4 .
$$

Thus for $b>0$ only a lower bound on the combination $2a\mu_3-b\mu_4$ is required beyond the first two moments. The residual still contains fourth-order information. The question is whether a local identity bounds the combination more tightly.

For a diagnostic, optimize over real $a,b$ at fixed moments. With $\mu_2>0$ and $\mu_2\mu_4>\mu_3^2$ the optimum is

$$
\frac{\mu_1^2}{\mu_2}+
\frac{(\mu_1\mu_3-\mu_2^2)^2}{\mu_2(\mu_2\mu_4-\mu_3^2)} .
$$

This is the squared norm of the orthogonal projection of the range projector onto the span of $B,B^2$ for $B=W^{1/2}KW^{1/2}$. The square root is only for explanation. Use the rational expression above in Lean. If $B^2=cB$ the second direction adds nothing. Merely excluding exact equality gives no specified improvement. Evaluate the second term against the missing rank, with the **same** $K,W$ and normalization throughout.

If even favorable estimates fall short, try $V=aK-bK^2-d(KS)(KS)^*$ with $d$ independent of $bt$. The same rank argument works. Test first whether this extra direction contributes after orthogonal projection off the previous two. An independent coefficient can change the test even when the previous polynomial family is exhausted. It cannot certify more than the rank of $K$.

### What the sister graphs can tell us

The [floating-point calculation](grid_tests.md#two-existing-graphs) for the Berlekamp–van Lint–Seidel graph gives $2640\cdot2079/13365\simeq410.67$. This scales one measured dimension. It gives no lower bound for a different parameter set. [Djematene's table](https://github.com/amazing-source/strongly-regular-graphs-research/blob/main/papers/srg243_eight/srg243_eight.tex) gives 1485 grids for $G_1$ and 459 each for $G_6,G_7$. At 99 every grid indicator satisfies $A\mathbf1_S=3\mathbf1_S+\mathbf1$ by [nine_regular](../../lean/Conway99/NineMoments.lean). At 243 the 162 edges leaving a grid cannot cover its 234 outside vertices. Any use of that equality must also address the grid-free case.

Retire universal detection by grids if the reported invisible classes survive review. The question needed for an upper bound is quantitative. On the centered `periodSpace`, let $h$ be the rank of the grid sums and $r$ the dimension of their common kernel. Put $k=\dim\mathrm{edgeKernel}$. Then [period_rank](../../lean/Conway99/BalancedPeriods.lean) and rank-nullity give

$$
m=298+h+r-k.
$$

The exact test for $m<400$ is $h+r\le101+k$. As a planning example only, [Zhang's reported bound of 63 grids](https://github.com/mxym/math/blob/3d2ce621c392e47246540d39a83c8283016c5305/research/theory-2026-12-13/conway-99/grid-bound-63/README.md) would make $r\le38+k$ sufficient. It is not a Lean input here. Measure the centered kernel separately from the uncentered quotient, which has an extra dimension. Neither integration nor [three-column rigidity](triangle_columns.md) is needed by the weighted rank test.

### A short certificate for the reported failure

The [integration proposal](period_grids.md#approaches) would put any grid-invisible $X\in C$ in $E+\mathbb Q(J-I-A)$, where $C$ is the equal-diagonal commuting space supported on nonedges and $E$ is the space of thin edge shifts. To refute the family-wide version on a given graph, ask for **one pair of symmetric integer matrices** $X,Y$. Check the defining equations of $C$ and every zero grid sum on $X$. Check $Y\perp E$, $\langle Y,J-I-A\rangle=0$ and $\langle Y,X\rangle\ne0$. All pairings are entrywise. Rational witnesses can be cleared of denominators. If $D$ records the row and triangle sums of symmetric edge weights, the first orthogonality has a short certificate $L(Y)|_{\rm edges}=D^*u$ using the induced edge inner product and $L(Y)=AY+YA+Y$.

This would directly separate $X$ from the proposed span. Automorphism observations are an additional question. Even an exact counterexample at 243 would leave the [restricted 99-vertex statement](../../lean/Conway99/PeriodGrids.lean) logically separate.
