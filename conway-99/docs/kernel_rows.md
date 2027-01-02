# Zero rows of an edge weight

## Question on 30 December 2026

Keep the [locked statement](../lean/Conway99/MathlibStatement.lean). The bound $m\ge298-k$ becomes $m\ge298$ if the edge kernel is zero. The [bound](dense_sets.md) $`k\le8`$ averages over all weights, so it cannot exclude a single one. What can be said about one nonzero weight without averages or traces?

**The interval $`290\le m\le723`$ does not change.** The result below restricts a single weight. It does not show $k=0$ and it does not lower $k\le8$.

A weight is a symmetric rational matrix $X$ supported on edges and the diagonal with $AX+XA+X=0$. Its diagonal is zero and its sums over vertex stars, triangles and squares vanish. Put $d_x=\sum_yX_{xy}^2$ and $S=\sum_xd_x$.

## Statements in Lean

All are in [KernelRows](../lean/Conway99/KernelRows.lean) and assume `G.IsSRGWith 99 14 1 2`.

| Theorem | Content |
| --- | --- |
| `empty_neighbors` | If the rows of $X$ at the vertices of $Z$ vanish, then $2\sum_{x\in Z}\sum_{y\sim x}d_y\le S$. |
| `load_square` | $72\sum_xd_x^2\le S^2$ |
| `eight_rows` | If the rows of $X$ at eight vertices vanish, then $X=0$. |
| `weight_vertices` | A nonzero weight has at least 92 nonzero rows. |
| `grid_rows` | If $X$ vanishes inside a grid $S$ and $X\mathbf1_S=0$, then $X=0$. |

The third and fourth statements are the same result in two forms, and the last one follows from the third. So the values on the edges at **any** eight vertices determine a weight. The earlier bound for `weight_vertices` was 60, by `kernel_support` in [KernelLoad](../lean/Conway99/KernelLoad.lean).

## Proof

**Zero rows push weight away.** The twelve edges opposite to $e$ have weights with sum $-11w_e$. Expanding the squares gives
```math
\sum_e\ \sum_{f\text{ opposite to }e}(w_e+w_f)^2=2\sum_ew_e^2 .
```
Take an edge $e=ab$ with $w_e\ne0$ and a neighbor $z\in Z$ of $a$ or $b$. The third vertex of the triangle on $ab$ is not in $Z$, since otherwise the triangle sum gives $w_e=0$. So $z$ lies on an edge opposite to $e$, and that edge has weight zero. Different $z$ give different edges, since an opposite edge with both ends in $Z$ would give $w_e=0$ by the square sum. Let $n(a)$ be the number of neighbors of $a$ in $Z$. Then $e$ has at least $n(a)+n(b)$ opposite edges of weight zero. Each contributes $w_e^2$ to the inner sum at $e$ and again to the inner sum at the zero edge. Hence
```math
2\sum_{e=ab}(n(a)+n(b))\,w_e^2\le2\sum_ew_e^2,
```
which is $\sum_an(a)d_a\le\tfrac12S$. This is the first statement.

**Loads are not concentrated.** By [`kernel_load`](../lean/Conway99/KernelLoad.lean) $11d_x\le(Ad)_x$, so $11\sum d_x^2\le d^tAd$. The matrix $3I-A+J/9$ is positive semidefinite, so $d^tAd\le3\sum d_x^2+S^2/9$. Subtracting gives the second statement.

**Eight rows.** Let $|Z|=8$, let $\zeta$ be its indicator and $y=A\zeta+\tfrac12\zeta$. Then $\sum y_x=116$ and $\sum y_x^2=226$ by $A^2+A=12I+2J$. The first statement says $\sum d_xy_x\le\tfrac12S$. With $c=\tfrac{125}{6633}$,
```math
0\le\sum_x\Big(d_x-cS+\tfrac{S}{134}\,y_x\Big)^2\le-\frac{1447}{1185096}\,S^2 .
```
So $S=0$. $\square$

With seven rows the best constant of this kind is positive, about $0.0003$. Summing only over the vertices outside $Z$ also excludes seven zero rows if those vertices span at most three edges. That refinement was found in review and is on paper only.

**Grids.** Every vertex $v$ outside a grid has exactly one neighbor $s$ in it, so $`(X\mathbf1_S)_v=X_{vs}`$. The hypotheses of `grid_rows` thus make nine rows vanish.

## Sharpness of the first statement

The proof uses only one triangle on each edge and two common neighbors for each pair at distance two, so on paper the first statement holds in every valency. A numerical calculation estimated the largest value of $\sum_{x\in Z}\sum_{y\sim x}d_y/S$ in the two known graphs of this kind with a nonzero edge kernel. These are floating-point values outside Lean.

| Graph | $k$ | One zero row | Two zero rows | Three zero rows |
| --- | ---: | ---: | ---: | ---: |
| Rook graph | 4 | **0.5** | no weight | no weight |
| Dodecahedron, distance two | 6 | 0.25 | **0.5** | no weight |

The factor $\tfrac12$ is attained in both, so it cannot be improved by the local rules.

## What remains

* **Exclude a single weight.** It is open whether a nonzero weight exists for any graph with these parameters. If none does, the statements are empty. They do not contradict a weight whose rows are all nonzero. A weight with values $0,1,-1$ and constant degrees passes every test here. The [counts for such weights](archive/flag_moves.md#three-values-with-constant-degree) leave two degrees open.
* **Consequence for 320.** If $k=0$ then $m\ge320$ for every graph with at least 22 grids, by [`grid_residue`](few_grids.md#how-far-each-case-is-from-320). For at least 30 grids $m\ge320$ is [proved](dense_sets.md) with $k\le8$. For 29 grids it would follow from $k\le7$.
* **Below 22 grids** no bound on $k$ gives 320. Independent periods are needed there, and none is known to be forced.

## Weights with three values

This section is on paper and has not been reviewed. Let $X$ have entries $0,1,-1$. For an edge $e$ with $w_e\ne0$ the twelve opposite weights sum to $-11w_e$, so exactly one of them is zero and the other eleven equal $-w_e$.

Suppose further that the nonzero edges are the edges between a vertex set $S$ and its complement. An edge opposite to a cut edge has weight zero exactly when $S$ divides the four vertices of the square into three and one. Hence

* every cut edge lies in exactly one square divided three to one, and the number of such squares is half the number of cut edges,
* the signs are forced up to a factor on each class of cut edges linked by opposite moves, by the two cut edges of such a square and by the two cut edges of a triangle. In each of these three cases the two signs differ.

So excluding these weights becomes a question about vertex sets with that property. The cut has at most 445 edges because $A+4I\ge0$, so at most 222 of the 2079 squares are divided three to one. The spectral conditions and counts tried here do not exclude such a set. If all vertices have the same number of cut edges there is none, by [`signed_cut`](../lean/Conway99/SignedDegrees.lean).

With $r_x$ the number of entries $1$ in row $x$, $t_x$ the number of triangles at $x$ whose two edges at $x$ are both nonzero, and $q_x$ and $z_x$ the numbers of squares with weights $1,-1,0,0$ in which $x$ lies on both or on neither of the nonzero edges, one also has
```math
\sum_{y\sim x}r_y=15r_x-2t_x-q_x+z_x .
```
This follows from the identity for $(A-11I)d$ in [spectral relations](archive/spectral_relations.md#weights-in-the-edge-kernel-spread-out). The corresponding equation holds for all 30 weights of this kind in the rook graph and all 138 in the dodecahedron graph found with small coefficients.

## Verification

```sh
lake build +Conway99.KernelRows
```

The build succeeded on 30 December 2026. The five statements use only `propext`, `Classical.choice` and `Quot.sound`, and their joint export passed `leanchecker-paranoid --from-export`. A reader who had not seen the proofs translated them and found no mismatch. In Lean a grid is a set of nine vertices with four neighbors each inside the set, which the reader showed to be equivalent to an induced rook graph here. The reader reproduced the table with separate code and proved the first statement by hand for every valency under the local rules. The table does not test two zero rows that are adjacent or share a neighbor, since no weight survives there. The module is built through the `Conway99.+` glob and is not listed in [Conway99.lean](../lean/Conway99.lean) or [Audit.lean](../lean/Conway99/Audit.lean). No search of prior work was made, so priority is unchecked.
