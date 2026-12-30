# Splitting the periods

## Target on 30 December 2026

Keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) and the [locked statement](../../lean/Conway99/MathlibStatement.lean) unchanged. For every graph with Mathlib parameters $99,14,1,2$ let $p$ be the dimension of the [period space](balanced_periods.md) and $g$ the number of induced three-by-three grids. The request was a proof of $p\le g$, which would lower the ceiling on the dimension $m=298+p-k$ of the [square space](square_correspondence.md).

**It was not proved.** The result here splits $p$ into two parts and bounds one of them. It replaces the target by a weaker statement about the other part, and by a statement on columns that is supported by the known graphs. No unconditional improvement of the [known ceiling](edge_rank.md) follows yet.

## Quiet periods

Let $C$ be the space of symmetric rational matrices supported on distinct nonadjacent pairs, equal on the two diagonals of every square and commuting with $A$. Call $X\in C$ quiet if $AX$ vanishes on every edge. Write $q$ for the dimension of the quiet matrices.

**Theorem.** Every quiet matrix is a period, and
$$
p\le230+q,\qquad m+k\le528+q .
$$

*Proof.* For $X\in C$ the product $AX$ is symmetric. Its diagonal is zero because $X$ vanishes on edges. Let $f$ be its values on edges. From $A^2=12I-A+2J$ the sum of $f$ over the edges at a vertex is twice the row sum of $X$.

Let $B$ be a symmetric edge weight and $L(B)=AB+BA+B$. Since $X$ commutes with $A$ and vanishes on edges, $\operatorname{tr}(XL(B))=2\operatorname{tr}(fB)$. A period has zero row sums and is orthogonal to $L(B)$ for every thin $B$, meaning zero sums at vertices and on triangles. Hence $f$ has zero vertex sums and is orthogonal to the thin weights. The symmetric edge weights with zero vertex sums have dimension $693-99=594$, since $A+14I$ is invertible. The thin weights have dimension 364. So $f$ lies in a space of dimension $594-364=230$. The periods with $f=0$ are the quiet matrices.

Conversely let $X$ be quiet. The row sums of $X$ vanish by the formula for vertex sums. So $X$ is orthogonal to $J-I-A$ and to all $L(B)$ with $B$ thin, which are the conditions for a period. The second inequality is [`period_rank`](../../lean/Conway99/BalancedPeriods.lean). $\square$

If $q\le g$ then $m\le528+g$. With the 63 grids that [Zhang reports](https://github.com/mxym/math/blob/3d2ce621c392e47246540d39a83c8283016c5305/research/theory-2026-12-13/conway-99/grid-bound-63/README.md) as the maximum this would be 591. That report was not checked here.

## Evidence

The eight graphs with 243 vertices are those of the [observation budget](observation_budget.md). The analogue of 230 there is 890. These are floating-point ranks outside Lean.

| Graph | Grids | $p$ | Rank of edge values | Quiet $q$ | $n$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| G1 | 1485 | 1484 | 780 | 704 | 121 |
| G2 | 405 | 378 | 333 | 45 | not computed |
| G3 | 621 | 424 | 349 | 75 | 1 |
| G4 | 837 | 613 | 454 | 159 | not computed |
| G5 | 675 | 380 | 260 | 120 | 1 |
| G6 | 459 | 148 | 143 | 5 | 0 |
| G7 | 459 | 94 | 88 | 6 | 0 |
| G8 | 513 | 171 | 158 | 13 | 0 |

* Quiet periods are few in the graphs with little symmetry. In G6, G7 and G8 the grid sums detect all of them. In G3, G4 and G5 they miss 1, 8 and 21 dimensions.
* The number $n$ is the first term of the identity $p=n+t$ in [spectral relations](spectral_relations.md). It counts forms on the eigenspace of the least eigenvalue that are equal on squares, beyond the invariant one.

**The original target has weaker support than it seemed.** At 99 vertices $g\le p+1$, so $p\le g$ says that grids account for all of $C$ apart from edge shifts. The matching statement at 243 vertices is that $p+1$ equals the rank of the grid sums. It fails in all seven graphs other than G1. The inequality $p\le g$ holds there because grids are plentiful. Grids, automorphisms and the regular 81-vertex sets of the [switches](period_sources.md#one-switch-behind-seven-graphs) together still leave 6 dimensions in G6 and 1 in G7.

## Quiet periods and symmetry

The aim since 30 December is $m\le550$. By [`quiet_ceiling`](../../lean/Conway99/QuietPeriods.lean) it follows from $q\le22$ in every graph with parameters $99,14,1,2$. **That hypothesis is not proved.**

The translation group used in the construction of each graph acts on both spaces. The table gives the dimensions of the parts fixed by it.

| Graph | Translations | $p$ | fixed | $q$ | fixed |
| --- | ---: | ---: | ---: | ---: | ---: |
| G7 | 27 | 94 | 26 | 6 | 6 |
| G6 | 27 | 148 | 30 | 5 | 5 |
| G8 | 27 | 171 | 39 | 13 | 13 |
| G3 | 27 | 424 | 60 | 75 | 27 |
| G5 | 81 | 380 | 50 | 120 | 30 |
| G4 | 81 | 613 | 59 | 159 | 39 |
| G1 | 243 | 1484 | 54 | 704 | 44 |

G2 was tried and did not finish within 150 seconds.

In the three graphs with the fewest quiet periods all of them are fixed by the translations. This suggests that quiet periods come from symmetry and that $q=0$ for a graph without automorphisms. It is an observation on seven graphs, not an argument. The four graphs with more symmetry or more grids, G3, G5, G4 and G1, have many quiet periods that are not fixed.

Quiet periods are not combinations of grids. The matrix of a single grid does not commute with $A$ when some outside vertex is adjacent to it. In G7 the combinations of grids with sum zero over the grids through every triangle have dimension 21, while $q=6$.

## Columns determine periods

The [column method](column_cycles.md) asked whether a square-space matrix with a zero column is a rotation. The [observation budget](observation_budget.md) shows that this cannot hold. The same question for periods has a different answer.

For a vertex set $S$ let $u_S$ be the dimension of the periods whose columns at all vertices of $S$ vanish. A column of a period has 84 possible entries with sum zero. Hence
$$
p\le83|S|+u_S .
$$
If a single column determines every period then $m\le381$. If the columns in $S$ determine them then $m+k\le298+83|S|$.

Few columns are needed in the seven graphs tested. G2 was not run. The third column of the table gives the dimension of the periods that vanish on one column, over all 243 vertices. The last column gives the dimensions left after each of several columns chosen from random candidates.

| Graph | $p$ | Unseen by one column | Left after chosen columns |
| --- | ---: | --- | --- |
| G7 | 94 | 0 at every vertex | 0 |
| G6 | 148 | 0 at 216 vertices, 9 at 27 | 0 |
| G8 | 171 | 0 at 216 vertices, 13 at 27 | 0 |
| G3 | 424 | 205 or 206 | 205, 0 |
| G5 | 380 | 164 | 164, 0 |
| G4 | 613 | 394 | 394, 177, 0 |
| G1 | 1484 | 1265 at the vertices tested | 1265, 1048, 833, 620, 409, 200, 0 |

A column has at most 219 dimensions there. The number of columns needed is the least that this capacity allows in each of them. At the vertices tested, no nonzero quiet matrix in G3, G6, G7 and G8 vanishes on a whole column.

The margin is modest. In G7 every period has at least 3.8 percent of the average column mass on each column tested.

Later tests showed that $p$ random squares determine every period in G3 to G8, so columns see periods no better than arbitrary entries. See [the dual ceiling](dual_ceiling.md#reading-periods).

This gives a target for the 99-vertex graphs that no known dimension count contradicts: **some column determines every period**. It would give $m\le381$. Any set of at most five determining columns would improve 741. The word period matters. For every vertex the larger space $C$ contains many nonzero matrices with zero column there, coming from the shifts $L(B)$, and only the matrices orthogonal to those shifts are meant. A graph with at least 85 grids would also violate the one-column statement, since $g\le p+1$. In G1 seven are needed, so the local rules alone do not imply it and a proof must use the parameters 99 and 14.

## Attempts

| Attempt | Result |
| --- | --- |
| Rigidity of the forms on the eigenspace of $-4$ | Holds in G6 to G8 and fails in G1, G3 and G5. The least nonzero eigenvalue of the test in G6 and G7 is about 0.018 of the mean, so low moments cannot prove it. |
| Regular sets as a further source of periods | They explain 1 dimension in G7, none in G6. |
| Linear conditions cutting 230 further | None found. The triangle sums of $f$ determine $f$, and their span shows no common relation in seven graphs. |
| Forcing $AXA+AX=0$ on edges in the trace test | This identity holds on $C$. With exact elimination the second-moment bound on $p$ falls from 4698 to 2796 in G7 and is 2810 in G1. |
| The same with constant weights on three families of edge weights | 3490 in G7. The traces involve chains of up to four squares. |
| Trace test for quiet periods | At 243 vertices the bound in G7 is 2881 of 13365 with $f$ eliminated exactly, and 2068 after also removing the identity above. The true value is 6. |
| Projecting each column onto its 70-dimensional space | The projections have entries depending only on local relations, and the matrix of second moments nearly agrees for G1 and G7. After eliminating $f$ the test coincides with the previous one. |

The exact elimination depends little on the graph. Scaling its spread by the ratio of dimensions predicts a ceiling near 560 at 99 vertices. This is a forecast, not a bound. A proof would need the traces of chains with up to four squares.

## Next step

Show that few columns determine every period, or bound $q$. A quiet matrix has every column in a space of dimension 70 on the 84 vertices not adjacent to the given one, and both of its spectral parts vanish on edges and the diagonal. The two inequalities of the theorem are equivalent, so they give no new bound on $m$ until $q$ is bounded. A bound $q\le212$ would improve the ceiling of 741 found at the time of writing. Even $q=0$ would leave $m\le528-k$.

## Verification

Run `lake build +Conway99.DualColumns` from the repository root. The statements `unseen_bound`, `column_ceiling` and `one_column_ceiling` are in [DualColumns](../../lean/Conway99/DualColumns.lean). The statements `quiet_iff`, `quiet_periods_le`, `period_split`, `quiet_square_bound`, `quiet_grid_bound` and `balanced_edges_rank` are in [QuietPeriods](../../lean/Conway99/QuietPeriods.lean). They use only `propext`, `Classical.choice` and `Quot.sound`, and the export of each file passed `leanchecker-paranoid --from-export`. A reader who had not seen the proofs translated the statements of the second file and found that they match the theorem. Another reader did the same for the first file, found no result in the library that contradicts the one-column hypothesis, and had seen parts of the proofs and this note while searching for one. The description of quiet matrices in words combines `quiet_iff` with [`dual_iff`](../../lean/Conway99/BalancedDual.lean). The statement `quiet_grid_bound` is conditional on $q\le g$.

```sh
cd conjectures/partial/conway-99-graph/experiments
uv run --no-project --with numpy --with scipy python period_split.py 7 quiet
uv run --no-project --with numpy --with scipy python period_split.py 7 symmetry
uv run --no-project --with numpy --with scipy python period_split.py 7 columns
uv run --no-project --with numpy --with scipy python period_split.py 7 forms
```

An [earlier note](period_grids.md#approaches) states $p\le230+\dim K$ on paper with the same $K$. No search of prior work outside the repository was made, so priority is unchecked.
