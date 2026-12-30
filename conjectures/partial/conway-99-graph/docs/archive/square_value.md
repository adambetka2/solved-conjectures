# Value of the square dimension

## Question on 29 December 2026

Keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) and the [locked statement](../../lean/Conway99/MathlibStatement.lean) unchanged. For every finite simple graph with Mathlib parameters $99,14,1,2$ the [known interval](diagonal_moves.md) was $287\le m\le885$ for $m=\dim_{\mathbb Q}\mathrm{squareSpace}(G)$. The request was an upper bound near 300. **It was not proved.** This note records what such a bound would have to contain.

Use $k=\dim\mathrm{edgeKernel}$, $p=\dim\mathrm{periodSpace}$, $s=\dim\mathrm{silent}$, $b=\dim\mathrm{balancedSpace}$ and $g$ for the number of induced three-by-three grids, as in [grid tests](grid_tests.md).

## Consequences of the exact identity

[`period_rank`](../../lean/Conway99/BalancedPeriods.lean) is the equality $m=298+p-k$, and [`turned_kernel`](../../lean/Conway99/TurnedRank.lean) gives $k\le11$. The statements below are in [SquareValue](../../lean/Conway99/SquareValue.lean).

| Statement | Content |
| --- | --- |
| `square_contradiction_iff` | $m\le286$ if and only if $p+12\le k$ |
| `square_without_periods` | If $p=0$ then $287\le m\le298$. |
| `square_exact` | If $p=k=0$ then $m=298$ and $b=67+s$. |
| `square_above_periods` | If $m\ge299$ then $p\ge1$. |
| `square_grid_rigid` | If $p\le g$ then $m\le298+g$. |
| `square_three_hundred` | If $m\le300$ then $g\le14$. |

The values $p=k=s=0$ give $m=298$ and $b=67$. These lie inside the proved intervals, [now](edge_rank.md) $288\le m\le790$, and $45+s\le b\le859$. The lower bound for $m$ cannot pass 298 without a proof that $p>0$. A sharp upper bound in the case $p=0$ stops at $298-k$. The two dimension counts therefore need an additional relation between $p$ and $k$ before they can exclude a graph.

The target of 300 includes the statement $g\le14$. The [prism inequalities](../../lean/Conway99/PrismBounds.lean) give $24P+45g\le22869$ for $P$ prisms. A grid contains six prisms and a prism lies in at most one grid, so $g\le121$. The last step is not in Lean.

## Second moment

The upper bound $\operatorname{tr}Z^2\le232848+3P$ is `prism_moment_bound` in [ExactMoment](../../lean/Conway99/ExactMoment.lean). The exact formula below, including the cube term, is on paper only. For the operator $Z$ of [diagonal moves](diagonal_moves.md) and a square $q=xuyv$ with impulse $d$,
$$
 \tfrac14\|Zd\|^2=108+\tfrac12(\varepsilon_q+c_q-h_q).
$$
Here $\varepsilon_q$ and $c_q$ count the prisms and cubes having $q$ as a face. The term $h_q$ counts pairs of disjoint triangles joined by exactly two edges whose unmatched vertices are opposite corners of $q$. Summing with $N_2=4158-3P$ from part 21 of [PROOF.md](../../PROOF.md) gives
$$
 \operatorname{tr}Z^2=222453+3(P+K),
$$
where $K$ is the number of cubes. The estimate of [DoubleRank](../../lean/Conway99/DoubleRank.lean) becomes
$$
 361\,m\le305088+3(P+K).
$$
With $P\le852$ and $K\le3118$ this would give $m\le878$. The cube bound is in [Zhang's note](https://github.com/mxym/math/blob/3d2ce621c392e47246540d39a83c8283016c5305/research/conway-99/progress/2026-12-27-cube-prism/README.md), from at most three cubes on each ordered nonedge. Even $P=K=0$ leaves $m\le845$ in this estimate. The general form $c^2/2+3c+(\varepsilon_q+c_q-h_q)/2$ with $c$ two less than the degree agrees with direct evaluation at every square through one vertex in the two existing graphs. Both have $h_q=0$, so that term was not tested.

## Higher moments

For the projection $\Pi$ onto the mixed space, $m$ is the multiplicity of the eigenvalue 1 of $P\Pi P$. A random pair of subspaces with the dimensions left after removing the known tests has the same forced intersection, about 298. In that model the best bounds from exact moments are as follows.

| Moments | 2 | 4 | 6 | 8 | 12 | 16 | 20 | 24 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Bound | 834 | 576 | 469 | 411 | 354 | 328 | 315 | 308 |

The remaining eigenvalues of the model reach 0.995. This is why low moments separate them poorly from 1. The table is a floating-point experiment. It is not a theorem about a graph with these parameters.

## What could stop near 300

A classification of the period space would do it. The [converse in the grid note](grid_tests.md#what-remains) reads $p\le g$ for a graph with trivial automorphism group. It would give $m\le298+g$, hence $m\le298$ without grids. No proof is known. It would not decide existence, by `square_without_periods`.

## Verification

Run `lake env lean conjectures/partial/conway-99-graph/lean/Conway99/SquareValue.lean` from the repository root. The six statements compiled with only `propext`, `Classical.choice` and `Quot.sound`. They are arithmetic consequences of earlier statements and had no separate statement review. Their joint export with [the edge rank statements](edge_rank.md#verification) passed the independent kernel. The module is built through the `Conway99.+` glob and is not yet listed in [Conway99.lean](../../lean/Conway99.lean) or [Audit.lean](../../lean/Conway99/Audit.lean), which other work was editing.

```sh
cd conjectures/partial/conway-99-graph/experiments
uv run --no-project --with numpy --with scipy python moment_ceiling.py
```
