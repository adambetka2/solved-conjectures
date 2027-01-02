# A ceiling from the dual side

## Question on 30 December 2026

Keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) and the [locked statement](../../lean/Conway99/MathlibStatement.lean) unchanged. For every graph with Mathlib parameters $99,14,1,2$ let $m$ be the dimension of the [square space](square_correspondence.md), $k$ that of the edge kernel and $p$ that of the [period space](balanced_periods.md). The goal was to use [columns of periods](period_split.md#columns-determine-periods) to reach $m\le381$.

**That goal was not reached, and no new bound on $`m`$ is proved in this note.** It records why reading columns cannot give an upper bound on $p$ without further input, and a trace test on the dual space whose forecast is lower than the ceiling of 741 [known at the time](edge_rank.md). The bound has since been lowered to [723](ring_patterns.md) by the test on the square space itself. All numbers below are computed outside Lean.

## Reading periods

In the graphs G3 to G8 with 243 vertices, reading as many random squares as there are dimensions determines every period. Any reading sees at most its own number of entries, so no set of entries does better. Columns behave in the same way. Among the chosen sets of the [column table](period_split.md#columns-determine-periods) the number of columns needed is $\lceil p/219\rceil$ in all seven graphs, where 219 is the capacity of a column.

| Graph | G7 | G6 | G8 | G5 | G3 | G4 | G1 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $p$ | 94 | 148 | 171 | 380 | 424 | 613 | 1484 |
| Columns needed | 1 | 1 | 1 | 2 | 2 | 3 | 7 |

So the one-column statement at 99 vertices behaves like the inequality $p\le83$. The reduction [`one_column_ceiling`](../../lean/Conway99/DualColumns.lean) is correct, but the known graphs give no sign that columns are easier to control than $p$ itself.

Periods that vanish on some columns do so on structured sets. In G3, G4 and G5 a period vanishing at both ends of an edge vanishes on its triangle. This fails in G1. Common zero sets found there include a triangle, a prism, a grid, two disjoint grids and a set of 81 vertices.

## The flat value

In the rook graph and in G1 every two triangles at a vertex span a grid, and $p+1$ equals one ninth of the number of squares. In the other seven graphs $p+1$ is smaller. The same expression at 99 vertices is $2079/9=231$, so it would read $p\le230$ and $m\le528-k$. This is an observation on nine graphs. If it were proved by rules valid in all degrees it could not be improved by them, since G1 attains it. A bound near 381 must use the parameters 99 and 14.

## The test

Let $\mathcal S$ be the 2079-dimensional space of symmetric matrices supported on nonadjacent pairs and equal on the two diagonals of every square, and $\Pi$ its orthogonal projection. Let $C\subset\mathcal S$ be the matrices commuting with $A$ and $C_0$ those with zero row sums. Then $\dim C_0=m+66$ by [`dual_square_identity`](../../lean/Conway99/BalancedMargins.lean) and [`centered_dual_rank`](../../lean/Conway99/BalancedPeriods.lean). For any self-adjoint operator $R\neq0$ on $\mathcal S$ that vanishes on $C_0$,
```math
m\le2013-\frac{(\mathop{\mathrm{tr}}R)^2}{\mathop{\mathrm{tr}}R^2}.
```
Use
```math
R=U+\sum_\lambda w_\lambda\,\mathrm{row}_\lambda+w_1M^*\Theta M+w_2M^*\Theta'M .
```
Here $U(X)=\Pi(12X-\tfrac12(AX+XA)-AXA)$. The form of $\mathrm{row}_\lambda$ is the squared norm of the projection of $X\mathbf1$ to the eigenspace of $\lambda$. The map $M$ takes $X$ to the values of $AXA+\tfrac12(AX+XA)$ on edges. The projections $\Theta$ and $\Theta'$ go to the thin edge weights, of dimension 364, and to the weights spanned by triangles and vertex stars and orthogonal to the stars, of dimension 230.

Every term vanishes on $C_0$. The rows do so by definition. For $X\in C_0$ the identity $A^2=12I-A+2J$ gives $AXA=12X-AX$. Hence $U(X)=0$, and $AXA+AX=12X$ is zero on edges.

All traces involve at most two factors $\Pi$. Those known exactly are, for prisms $P$ and cubes $K$,

| Quantity at 99 vertices | Value |
| --- | --- |
| $\mathop{\mathrm{tr}}U$ | $20790$ |
| $\mathop{\mathrm{tr}}U^2$ | $2079\cdot214$ plus a small multiple of $P$ and $3K$ |
| $`\mathop{\mathrm{tr}}\,\mathrm{row}_{14},\ \mathrm{row}_3,\ \mathrm{row}_{-4}`$ | $84,\ 1566,\ 429$ |
| eigenvalues of the rows | $84,\ 29,\ 9.75$ |

At 243 vertices the corresponding formulas agree with the measured pairings of $U$ with the rows to within 0.5 percent in G1, G5 and G7. The terms with $\Theta$ and $\Theta'$ were calibrated on those graphs.

## Forecast

| Operators used | Bound on $p$ in G7 | Bound on $p$ in G1 | Forecast for $m$ at 99 |
| --- | ---: | ---: | ---: |
| $U$ and rows | 3588 | 3678 | 755 to 785 |
| and thin edges | 3429 | 3475 | 715 to 741 |
| and triangles | 3286 | 3221 | 670 to 692 |

The ranges run from no prisms and cubes to 849 prisms and 3118 cubes, with the calibration of G7. A similar test on the square space, with its own second-order operators, gives 3668 in G7. The forecast is not a theorem. It suggests that a proof along these lines could improve 741, since the terms vary little between the most and the least structured graphs.

Weights that are polynomials in the operator joining opposite edges improve the bound in G7 only from 3286 to 3272. The remaining loss comes from the coupling of $U$ between the edge directions and their complement. Removing it exactly gives 2796 in G7 and needs chains of up to four squares.

## What a proof needs

1. The trace of $U^2$, from the [square count](square_value.md#second-moment) with the sign of the exchanged diagonal reversed.
2. The pairings of $U$ with the rows. Their structure dependence is one sum over opposite edges of the values of an eigenvector at the third vertices.
3. The trace and the squared norm of $`\Theta M\Pi M^*\Theta`$. On thin weights $`M\Pi M^*`$ is a multiple of $144-(H-1)^2+\Theta A\sigma A\Theta$, where $\sigma$ exchanges diagonals.
4. The same for $\Theta'$, and the pairings of $U$ with both.

The third and fourth items carry the risk. The unweighted rows alone do not beat 741.

## A source for triangle weights

Let $B$ be a symmetric edge weight that is constant on every triangle and has zero row sums. Such weights form a space of dimension 132 at 99 vertices. Let $S(B)$ be the matrix whose value on a nonedge is the sum of $B$ over the four sides of its square. It lies in $\mathcal S$, and the off-diagonal part of $AB+BA$ away from edges is $S(B)$. From $A^2=12I-A+2J$ one gets
```math
U(S(B))=3\,\Pi\big(ABA+\tfrac12(AB+BA)\big),\qquad \langle S(B),U S(B)\rangle=99\|B\|^2-9\langle B,ABA\rangle .
```
So $S$ can be used in [`weighted_rank`](../../lean/Conway99/EntryTrace.lean) on the dual side as thin weights are used on the square side. For thin $B$ the same source gives $U(S(B))=0$, so it does not help there. These identities are derived on paper and are not in Lean.

Both tests with their own source, computed numerically:

| Bound on $m$ | G7 | G1 |
| --- | ---: | ---: |
| square side, rows | 5080.6 | 5204.2 |
| square side, thin source of dimension 1540 | 4860.7 | 4978.5 |
| dual side, rows | 4744.7 | 4834.7 |
| dual side, triangle source of dimension 648 | 4533.3 | 4638.6 |

At 243 vertices the dual side is better. At 99 vertices the thin weights make up a larger share, 364 of 2079 against 1540 of 13365, and the triangle weights still only 132. A rough count with two cubes at every pair of opposite corners and no prisms gives about 730 to 735 on the dual side, against 716 for the [test in use](ring_patterns.md). **So this source alone would not lower the bound at 99.** It would need a source for thin weights on the dual side, and none is known.

## The mixed side

The same test can be run on the space $E\otimes F+F\otimes E$ of dimension 2376, with separate weights on the even part, the thin edges and the other edge weights. For thin $B$ the matrix $[A,W_B]=S(B)+B$ of the [thin source](edge_rank.md#edge-weights) lies in this space and has no even part. Letting its weight grow while the weight of thin edges tends to zero counts all 364 thin directions in full. This argument is on paper.

| Bound on $m$, computed numerically | G7 | G1 |
| --- | ---: | ---: |
| thin directions free, equal weights | 4437.9 | 4525.0 |
| best weights on the blocks | 4427.4 | 4489.5 |

At 99 vertices equal weights give 716.7 without prisms or coincidences and 725.2 at the worst point of the [ring inequalities](ring_patterns.md), so this does not improve 723. Correcting the even part by the edge values on the four sides or the values at the four corners of each square changes the bound in G7 by at most 3, against about 475 for exact elimination of the edges.

**Consequence for a bound near 550.** It would follow from $q\le22$ for the [quiet periods](period_split.md). The quiet matrices are the kernel of 2079 conditions on a space of about 891 dimensions. If the spectrum were that of random conditions, a test with two moments would allow about 268 of them, and eight moments would be needed to reach 22. This is a heuristic estimate. It suggests that a bound near 550 needs a structural argument.

## Reproduction

```sh
cd conway-99/experiments
uv run --no-project --with numpy --with scipy python dual_ceiling.py 7
uv run --no-project --with numpy --with scipy python period_split.py 7 shapes
uv run --no-project --with numpy --with scipy python edge_sources.py 7
```

No search of prior work was made, so priority is unchecked.
