# Edge balance

## Target on 30 December 2026

Keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) and the [locked statement](../../lean/Conway99/MathlibStatement.lean), including asymmetric graphs. The question is still listed open in [Brouwer's table](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html). Seek $301\le m\le400$ for the [rational square dimension](spectral_relations.md). The equation $m=298+p-k$ gives a reason to study a single nonzero edge weight even when the period count $p$ is small. A proof of $k=0$ would leave $p\ge3$ to obtain.

For every finite graph with Mathlib parameters $99,14,1,2$ and every rational $X$ in `edgeKernel`, test the following identity for **every** odd function $f:\mathbb Q\to\mathbb Q$ and every vertex $x$.
```math
\sum_{y\sim x}\sum_{z\sim y} f(X_{xy}+X_{yz})+\sum_{y\sim x}f(X_{xy})
=\sum_{y\sim x}f(2 X_{xy}).
```
A two-step walk to a nonneighbor can be exchanged for the walk on the other side of a square. A walk to a neighbor can be exchanged for the edge itself. A return has weight twice that on its edge. Take powers to compare moments at different vertices. Use signed level sets to test the largest edge weights.

## Moment equations

Use $d_x=\sum_{y\sim x}X_{xy}^2$, $u_x=\sum_{y\sim x}X_{xy}^3$, and $X^{\circ n}$ for an entrywise power. An edge-kernel weight is symmetric and vanishes on the diagonal and off the edges. Its sums on stars, triangles and squares vanish. The diagonal condition is a consequence of the kernel equations.

* [edge_balance](../../lean/Conway99/EdgeBalance.lean) gives the identity above. `star_path_balance` gives the cancellation for each pair of endpoints. `edge_balance_total` sums over all vertices and groups by the middle vertex.
* [third_balance and third_eliminate](../../lean/Conway99/StarCubes.lean) give
```math
(A+7I)u=-3Xd,\qquad 10u=-X(A+7I)d .
```
For the first equation expand the cube in the path sum. For the second use $\sum_x u_x=0$, $A^2+A=12I+2J$ and $AX+XA=-X$.
* [cubic_total, fifth_total and fifth_eliminate](../../lean/Conway99/StarCubes.lean) give
```math
\sum_x u_x=0,\qquad
3\sum_x\sum_{y\sim x}X_{xy}^5=20d^tu=-13d^tXd .
```
The sum on the left counts each edge twice. In the elimination, $2d^t X A d=-d^t Xd$.
* [triple_balance](../../lean/Conway99/EdgeProducts.lean) gives $\sum_x\sum_{y\sim x}X_{xy}Y_{xy}Z_{xy}=0$ for any three edge-kernel weights. The three may coincide. This follows by polarization.
* [cubic_matrix](../../lean/Conway99/EdgeProducts.lean) gives
```math
 L(X^{\circ 3})+3(X^{\circ 2}X+XX^{\circ 2})=8\mathop{\mathrm{diag}}(u).
```
Here $L(Y)=AY+YA+Y$. The two paths between distinct nonneighbors cancel in the cubic identity. The paths returning to their starting vertex give the diagonal term.

## Three values

When $`X_{xy}\in\{0,1,-1\}`$, let $P,N$ be adjacency of the edges of weights $1,-1$, respectively, so that $P=(X^{\circ2}+X)/2$ and $N=(X^{\circ2}-X)/2$. The [product equations](../../lean/Conway99/EdgeProducts.lean) give
```math
 X^{\circ2}X+XX^{\circ2}=0,\qquad P^2=N^2,\qquad Xd=0 .
```
These are `signed_anticommute`, `signed_pair` and `signed_load`. They use $X^{\circ3}=X$. The cardinality statement `signed_neighbors` gives equal counts of common neighbors in the two graphs for every pair, including equal vertices.

This does not show that the nonzero degrees of $P$ are constant. Here is a counting error to avoid in that direction. At $x$ let $r_x$ be its degree in $P$ and $T_x$ the number of triangles with both edges at $x$ nonzero. There are $2r_x-2T_x$ two-step walks starting at $x$ on two nonzero edges whose endpoints are adjacent. Each goes through the vertex at which the two nonzero edges of its triangle meet. The count $2T_x$ instead puts $x$ in the middle. An argument for even $r_x$ from equating those counts fails. Also, no reduction of general rational weights to three values has been established.

## Verification

Run `lake build +Conway99.EdgeProducts`. All 28 lemmas and theorems in the three modules compiled with only `propext`, `Classical.choice` and `Quot.sound`. A joint `leanexport` replay using `leanchecker-paranoid --from-export` succeeded. A reviewer who did not see the proofs checked the twelve main statements against the graph hypothesis and the definitions. These results leave the bounds on $k$ and $m$ unchanged.
