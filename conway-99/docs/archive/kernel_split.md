# Where the two bounds on the square space meet

## Question on 30 December 2026

Keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) and the [locked statement](../../lean/Conway99/MathlibStatement.lean) unchanged. For every graph with Mathlib parameters $99,14,1,2$ let $m$ be the dimension of the [square space](square_correspondence.md), $k$ that of the edge kernel and $p$ that of the [period space](balanced_periods.md). The known interval is $289\le m\le723$, by [`square_lower_nine`](../../lean/Conway99/EdgeNine.lean) and [`gap_ceiling`](../../lean/Conway99/RunTotal.lean). Can the two bounds be made to meet, and what would follow?

**The interval is not improved here.** This note proves a condition under which the bounds meet at $298$, stated over $\mathbb F_2$ without traces. The condition is open.

## Meeting is not a contradiction

By [`period_rank`](../../lean/Conway99/BalancedPeriods.lean) $m=298+p-k$, with $p\ge0$ and $k\le9$.

* The lower bound can rise to $298$ by proving $k=0$. Going further needs periods that exist in every graph.
* The upper bound can fall to $298-k$ by proving $p=0$. It cannot go lower while $p\ge0$.
* So if both bounds become sharp they agree with each other and with the existence of the graph. A contradiction needs $p<k-9$, and $p\ge0$ with $k\le9$ already forbids that.
* The value where they meet depends on the graph. A graph with $g$ grids has $p\ge g-1$ by [`grid_period`](../../lean/Conway99/GridPeriods.lean), hence $m\ge297+g-k$. A single value such as $298$ for every graph would first need a proof that there is at most one grid.

A bound on $m$ alone therefore cannot settle existence. Another fact about the graph is needed, one that does not follow from the linear equations for $m$.

## The two terms separated

Use the [surface complex](surface_cohomology.md) over $\mathbb F_2$, whose faces are the triangles and the 4-cycles. For an edge function $g$ let $\delta g$ be its sum around each face. Let $h^1$ and $h^2$ be the dimensions defined in that note. In $h^2$ a face function $Y$ counts as closed when $AY+YA=0$ modulo 2.

For a vertex function $f$ let $\varphi_f$ be the face function whose value is the sum of $f$ over the vertices of the face. Put
```math
 \Lambda=\{f:\ \varphi_f=\delta g\ \text{for some edge function } g\},\qquad \ell=\dim_{\mathbb F_2}\Lambda .
```
The constant function $1$ lies in $\Lambda$, with $g=1$. So $\ell\ge1$.

**Theorem.** For every graph with parameters $99,14,1,2$,
```math
 k+1\le\ell+h^1,\qquad p+46\le h^2+\ell .
```

These are [`kernel_lift` and `period_surfaces`](../../lean/Conway99/KernelLift.lean).

*Proof of the first inequality.* The edge kernel is defined by $AX+XA+X=0$ for symmetric $X$ supported on edges and the diagonal. Its elements have zero diagonal and sum zero around every face, by `edge_diagonal`, `edge_triangle` and `shift_square` in [EdgeKernel](../../lean/Conway99/EdgeKernel.lean). Only this direction is used. The converse also holds, on paper. Adding the 84 square equations at each vertex and using the triangles gives $As=-13s$ for the vector $s$ of vertex sums. Since $-13$ is not an eigenvalue of $A$, $s=0$, which is the diagonal equation. Take a basis of its integral weights that stays independent modulo 2. It is enough to bound the dimension of the space $W$ of reductions modulo 2 of integral edge weights whose face sums are divisible by $4$.

Every element of $W$ has zero face sums modulo 2. Modulo cuts these account for at most $h^1$ dimensions. Suppose $x$ is such an integral weight and its reduction is the cut $f_i+f_j$. Lift $f$ to integers $`t_i\in\{0,1\}`$. Then $x_{ij}-t_i-t_j$ is even, so
```math
 x_{ij}=t_i+t_j-2y_{ij}
```
with $y$ integral and symmetric. Around a face each vertex lies on two sides. The face sum of $x$ is $2\sum t-2\sum y$, with $t$ summed over the vertices of the face and $y$ over its sides. It is divisible by $4$, so $\sum y\equiv\sum t$ modulo 2. This says $\varphi_f=\delta y$, hence $f\in\Lambda$.

Two functions give the same cut exactly when they differ by a constant, because the graph is connected. The cuts in $W$ thus have dimension at most $\ell-1$, and $\dim W\le\ell-1+h^1$. $\square$

*Proof of the second.* Let $m_2$ be the dimension of the square space modulo 2. Then $m\le m_2$ and $m_2+h^1=253+h^2$ by [`parity_dimension`](../../lean/Conway99/PrimeReduction.lean) and [`surface_identity`](../../lean/Conway99/SurfaceIdentity.lean). With the first inequality,
```math
 p=m+k-298\le(253+h^2-h^1)+(\ell+h^1-1)-298=h^2+\ell-46 .\qquad\square
```

The quantity $h^1$ cancels. The two error terms of $m=298+p-k$ are now bounded separately, each by a dimension over $\mathbb F_2$.

## When the bounds meet

| Statement in [KernelLift](../../lean/Conway99/KernelLift.lean) | Hypotheses besides the parameters | Conclusion |
| --- | --- | --- |
| `lifted_square_lower` | $\ell+h^1\le1$ | $m=298+p$ and $m\ge297+g$ |
| `bounds_meet` | $\ell+h^1\le1$ and $h^2\le45$ | $m=298$ |

**Both are conditional.** Neither hypothesis has been proved for graphs with 99 vertices. Since $\ell\ge1$, the first hypothesis says that $\Lambda$ contains only constants and $h^1=0$. Under it $h^2\ge45+p$ by `period_surfaces`, so the second hypothesis asks for the least possible value. By `lifted_square_lower` it can hold only if there is at most one grid.

## What an element of $\Lambda$ looks like

Identify $f$ with the set $S$ where $f=1$.

* Every vertex has an even number of neighbours in $S$. This is `lifted_even`.
* $S$ meets the six vertices of every prism in an even number of vertices. This is `lifted_prism`.
* On paper, $S\in\Lambda$ if and only if the following holds for every closed surface, that is, every set $c$ of faces covering each edge an even number of times. The set of vertices lying in an odd number of faces of $c$ meets $S$ in an even number of vertices. This is linear duality for $\delta$.

*Proof of the first point.* Let $F$ be the diagonal matrix of $f$, $N_{ij}=f_i+f_j$ and $r=Af$. As a matrix $\varphi_f=AFA+N+\mathop{\mathrm{diag}}(r)$. Since $\varphi_f=\delta g$ and $A^2=A$ modulo 2, the operator $D(X)=AX+XA$ kills it. Here $D(AFA)=0$ and $D(N)_{ij}=r_i+r_j$, while $D(\mathop{\mathrm{diag}}r)$ vanishes off the edges. So $r_i=r_j$ for nonadjacent $i,j$. Two adjacent vertices have a common nonneighbour, so $r$ is constant. Then $r=Af=A^2f=Ar=14r=0$. $\square$

The even sets form a space of dimension $45$, and $44$ after removing constants. The surfaces $z_{uv}$ of [surface moves](surface_moves.md) give only the conditions of the first point. **To prove $`k=0`$, and so $`m\ge298`$, it is enough to show $`h^1=0`$ and to find closed surfaces whose vertex parities add $`44`$ independent conditions.** Each prism supplies at most one. These surfaces are finite objects and no spectral estimate is involved.

## Test on known graphs

[kernel_split.py](https://github.com/adambetka2/solved-conjectures/blob/fcdbcdca1660c17cc9eb6f1bb534a7588c537b8b/conjectures/partial/conway-99-graph/experiments/kernel_split.py) computes $k$ in floating point and $\ell$, $h^1$ over $\mathbb F_2$. The argument for the first inequality uses only that the graph is connected and that the edge kernel is given by face sums. It therefore applies to other graphs following the same local rules.

| Graph | $k$ | $\ell-1+h^1$ |
| --- | ---: | ---: |
| Rook graph | 4 | 4 |
| Dodecahedron, distance two | 6 | 6 |
| The previous graph times a triangle | 0 | 0 |
| Three triangles, product | 0 | 0 |
| G1 to G8, 243 vertices | 0 | 0 |

The first inequality is an equality in all twelve. For the second, the constant at 243 vertices is $p\le h^2-133+(\ell-1)$. With the values of [surface cohomology](surface_cohomology.md#known-graphs) and [the observation budget](observation_budget.md#test-on-eight-graphs-with-243-vertices) this reads as follows.

| Graph | G1 | G2 | G3 | G4 | G5 | G6 | G7 | G8 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $p$ | 1484 | 378 | 424 | 613 | 380 | 148 | 94 | 171 |
| Bound | 1484 | 429 | 444 | 659 | 432 | 154 | 96 | 174 |

In the rook graph both sides are $0$. These are computations outside Lean. They also show that the second hypothesis of `bounds_meet` has no counterpart in the 243-vertex graphs, where $p$ is never $0$.

## A route that closes

For $X$ in the edge kernel let $V$ be its entrywise square and $d=V\mathbf1$. Let $K$ have entries $X_{xy}^2$ on edges, $(X_{xu}+X_{uy})^2$ on nonedges and $2d_x$ on the diagonal. The matrix $K-X^2$ is equal on the two diagonals of every square, so it looks like a period made from a kernel weight. That would have given $p>0$ whenever $k>0$. But $K-X^2=\tfrac12(AV+VA+V)$, which is a shift of an edge weight and is zero in the period space. This is on paper, with a numerical check on the rook graph and the dodecahedron graph.

## What remains

1. Show $h^1=0$. A nonzero class gives a connected double cover on 198 vertices with the same local rules.
2. Show that no even set other than $\emptyset$ and $V$ lies in $\Lambda$. The rook graph and the dodecahedron graph have such sets, so a proof must use the valency 14 or the 99 vertices.
3. Bound $h^2$. Since $m\le253+h^2-h^1$, any bound $h^2\le469$ would improve 723.

None of these would decide existence.

## Verification

```sh
lake build +Conway99.KernelLift
cd conway-99/experiments
export OMP_NUM_THREADS=2
printf '%s\n' D DT TTT 0 1 2 3 4 5 6 7 8 |
  xargs -P 4 -n 1 uv run --no-project --with numpy --with scipy python -B kernel_split.py
```

The six theorems use only `propext`, `Classical.choice` and `Quot.sound`. Their exports passed `leanchecker-paranoid --from-export`. A reader who had not seen the proofs translated the six statements and the definitions they use and found no mismatch. That reader checked in Lean that $\ell+h^1\le1$ holds exactly when $\Lambda$ contains only constants and $h^1=0$, supplied the converse used above, and stressed that `bounds_meet` is conditional although its name does not say so. The module is built through the `Conway99.+` glob and is not yet listed in [Conway99.lean](../../lean/Conway99.lean) or [Audit.lean](../../lean/Conway99/Audit.lean), which other work was editing. No search of prior work was made for these statements, so priority is unchecked.
