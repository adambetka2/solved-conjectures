# Limits of the square rank test

30 December 2026. For the [current square dimension](../PROOF.md), the ring estimate can improve the integer ceiling from 723 by at most eight through better counts and weights alone. Even a wider family of estimates described below stops at 450 or higher. These are limits on deductions from a scalar inequality. Neither is a lower bound on the dimension of a graph.

## The question

How large can the left side of [full_rank_test](../lean/Conway99/EdgeCeiling.lean) be relative to $z^2$ over all rational choices of its weights? Write it as $S$ after the [opposite](../lean/Conway99/StarLayers.lean) and [layer](../lean/Conway99/PositiveLayer.lean) trace substitutions. In [RankBarrier](../lean/Conway99/RankBarrier.lean), `rankScore` replaces $tf$ by $u$. Its $p$ is the positive layer coefficient. Write $P$ for prisms and $M$ for coincidences. The [prism cap](../lean/Conway99/GridTrade.lean) and [met_total](../lean/Conway99/CoincidenceDensity.lean) put these in $[0,849]$ and $[0,6237]$ respectively.

For $z\ne0$, the test gives $m\le\lfloor2079-S/z^2\rfloor$. For $z=0$ the two limits below give $S\le0$, so that case cannot produce a contradiction either.

## Ring estimate

In [gap_ceiling](../lean/Conway99/RunTotal.lean), [moment_capped](../lean/Conway99/CapCeiling.lean) and [joint_corner](../lean/Conway99/CubeCeiling.lean) use upper estimates $D\ge228690+3P$ and $J\ge-12474$. These inequalities describe the estimates substituted into the formula. They make no assertion about lower bounds for the underlying traces. Keep the [thin](../lean/Conway99/StarTotal.lean) and [hub](../lean/Conway99/HubCeiling.lean) estimates
```math
 C=31584-116P/99+101M/594,\qquad L=46984-76P/297-4M/81.
```

* `ring_limit` gives $S\le1364z^2$ for all rational $f,g\ge0$ and arbitrary rational $l,p,u,z$. Decreasing $D,J$ to their stated minima can only increase the score. The result is affine in the counts. Complete squares at each endpoint of both intervals and interpolate. The four identities cover a rectangle of real counts by algebra, with the formal theorem stated over the rationals.
* `ring_threshold` gives $S>1363z^2$ at the relaxed point $P=M=0$ with those minima and $(f,g,l,p,u,z)=(493,274,19564,-1739,515,10000)$. Thus 715 is sharp as the best possible integer ceiling at a favorable point of this relaxation. Whether such a point can occur is a separate question.

## Allowing better edge estimates

Keep $J\ge-12474$ and allow $D\ge222453+3P$, the base in [moment_walks](../lean/Conway99/CubeMoment.lean) with the nonnegative cube term removed. Allow any $C\ge0$ and $364L\ge H^2$ where $H=3976-4P/99$. The latter condition is the trace Cauchy inequality for the compressed operator supported on the [364 thin directions](../lean/Conway99/BalancedMargins.lean) when $L$ bounds its squared norm. These conditions are explicit hypotheses in Lean.

For $f,g,u\ge0$, the terms in $u$ contribute at most $364z^2$ since
```math
364(364z^2-2zuH+u^2L)=(364z-uH)^2+u^2(364L-H^2)
```
and $-2ufC\le0$. Completing squares in the remaining four weights at $P=0,849$ gives at most $1265z^2$. Thus `core_limit` gives $S\le1629z^2$, leaving a ceiling of at least 450.

## Consequences for closure

Write $p_{\rm per}$ for the [period dimension](../lean/Conway99/BalancedPeriods.lean). Since $m=298+p_{\rm per}-k$, even $k=0$ gives only 298 from period nonnegativity. To contradict the best conceivable ceiling in the ring test requires $p_{\rm per}-k\ge418$. For the wider test one needs at least 153. These are necessary thresholds for the lower bound strategy, with no assertion of sufficiency for the actual counts. A different trace identity, an additional operator or a proof that the count constraints themselves are inconsistent falls outside these limits.

## Sharp lower bound

For a natural cap $K\le9$, [KernelBarrier](../lean/Conway99/KernelBarrier.lean) defines `dimensionData` by
```math
\begin{aligned}
0\le\kappa\le k\le K,\quad &0\le p_0\le p\le434,\\
m+k=298+p,\quad &b+2k=67+p+p_0+\kappa,\\
m\le723,\quad &b\le848+\kappa .
\end{aligned}
```
All dimensions are natural numbers. For $K=9$, `graph_dimension_data` derives these conditions for every graph in the problem from the [period identities](../lean/Conway99/BalancedPeriods.lean), [silent bound](../lean/Conway99/BoundaryRank.lean), [balanced ceiling](../lean/Conway99/DistantRank.lean), [edge bound](../lean/Conway99/EdgeNine.lean) and [ring estimates](../lean/Conway99/RunTotal.lean).

The identity gives $m\ge298-K$. Conversely, for **every** $\kappa\le k\le K$, `kernel_endpoint` takes
```math
p=p_0=0,\qquad m=298-k,\qquad b=67+\kappa-2k.
```
These dimensions satisfy the displayed conditions. They also satisfy `passesScores`, which imposes the rank inequality for every rational input in either domain above simultaneously. Indeed `scores_through_450` proves this for every $m\le450$ since $2079-m\ge1629$. This deliberately tests the numbers against even unrelated count choices. A graph only needs to pass the tests justified by its own counts.

Taking $k=K$ proves sharpness. For every natural $N$, `kernel_floor_iff` says the combined scalar constraints imply $N\le m$ for every tuple if and only if $N\le298-K$. Thus the lower bound is exactly 289 at the current cap and exactly 298 even at cap zero. This argument supplies no graph realizing the tuple. The [stopping rule](../PROOF.md) concerns these deductions alone.

## Verification

The seven theorem statements passed separate blind reviews against their sources. Their axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`. The joint export passed kernel replay. Run from the repository root.

```sh
lake build Conway99.KernelBarrier
set -o pipefail
lake env leanexport Conway99.KernelBarrier -- \
  Conway99.Correspondence.graph_dimension_data Conway99.Correspondence.scores_through_450 \
  Conway99.Correspondence.kernel_endpoint Conway99.Correspondence.kernel_floor_iff \
  Conway99.Correspondence.ring_limit Conway99.Correspondence.ring_threshold \
  Conway99.Correspondence.core_limit | lake env leanchecker-paranoid --from-export /dev/stdin
```
