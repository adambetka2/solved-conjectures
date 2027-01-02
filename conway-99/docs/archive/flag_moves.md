# Moves on flags

## Question on 30 December 2026

Keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) and the [locked statement](../../lean/Conway99/MathlibStatement.lean) unchanged. The question is whether the edge kernel of a graph with Mathlib parameters $99,14,1,2$ is zero. This would give $m\ge298$ for the [square space](spectral_relations.md). The proved bound is $k\le9$.

**It was not proved.** The [trace tests](spectral_relations.md#at-most-nine-dimensions) average over all weights and cannot exclude a single one. This note records two approaches to a single weight. Only the two theorems under [three values](#three-values-with-constant-degree) are in Lean.

Throughout, $d$ is the valency, every edge is in one triangle, and every pair at distance two has two common neighbours. These are the local rules. An edge weight is thin if its sums on vertex stars and on triangles vanish, and $h$ sums over the $d-2$ opposite edges. A weight in the edge kernel satisfies $hw=-(d-3)w$.

## Sparse weights

**Paper statement, not checked independently.** Let $G$ be finite, connected and $d$-regular with $d\ge4$, and suppose it follows the local rules. If the edge kernel contains a nonzero weight with values $0,1,-1$ and at most one edge of each sign at every vertex, then $G$ is the $3\times3$ rook graph or $d=6$. So there is no such weight for $d=14$.

*Outline.* The nonzero edges form alternating cycles. Vertices where the two signed edges lie in a triangle alternate with vertices where they do not. Each signed edge has exactly one opposite edge of weight zero, and this fixes the squares along a cycle. Following them forces cycles of 4 or 5 of each kind. In the first case the cycle lies in a grid. In the second it closes on ten vertices. Edges between two such blocks then create a second triangle on some edge or a third common neighbour, unless $d$ is 4 or 6.

The steps were tested on 41 such weights, 18 in the rook graph and 23 in the graph on 20 vertices below. These weights were the model behind the [estimate of about seven dimensions](spectral_relations.md#at-most-nine-dimensions) for averages. Since they do not exist, that estimate is probably too large. Weights with two or more edges of each sign at a vertex are not covered.

## Three values with constant degree

The two theorems of [SignedDegrees](../../lean/Conway99/SignedDegrees.lean) assume `G.IsSRGWith 99 14 1 2` and a weight $X$ in the edge kernel with all entries $0$, $1$ or $-1$, such that every row has exactly $r$ entries equal to $1$.

| Statement | Content |
| --- | --- |
| `signed_degrees` | $r$ is $0$, $2$ or $4$. |
| `signed_cut` | If the edges of nonzero weight are exactly the edges between a vertex set and its complement, then $X=0$. |

*Proof.* The entries equal to $1$ are the adjacency matrix of a graph with 99 vertices and valency $r$, so $r$ is even. Rows have sum zero, so $X$ has $99r$ nonzero edges. A triangle carries at most two of them because its sum is zero, so $99r\le2\cdot231$ and $r\le4$. In the second statement the indicator of the set satisfies $Aa=2r\mathbf 1+(14-4r)a$. Hence $14-4r$ is $3$ or $-4$, which no integer $r$ allows.

This excludes $r=1$ at every vertex without the paper argument above. By the [parity dichotomy](#parity) a weight with $r=2$ or $r=4$ would give a connected double cover on 198 vertices.

These two cases pass every count that was tried, on paper. Each nonzero edge has eleven opposite edges of the other sign and one of weight zero. This fixes the number of squares with each pattern of weights around the square.

| $r$ | $`+\,+\,-\,-`$ | $`+\,-\,0\,0`$ | $`+\,0\,-\,0`$ | $`0\,0\,0\,0`$ |
| --- | --- | --- | --- | --- |
| 2 | 99 | 99 | 891 | 990 |
| 4 | 594 | 198 | 990 | 297 |

All are nonnegative integers with sum 2079, so these counts do not exclude a kernel weight. Rows with different numbers of ones and weights with more values are not covered.

## A conjectured bound

**Conjecture.** On thin weights $h\ge-\tfrac d2$ for $d\ge6$.

For $d=14$ this says $h\ge-7$, far from the value $-11$ needed by the edge kernel. It would give $k=0$ and $m\ge298$. In matrix form it reads $\mathop{\mathrm{tr}}(AXAX)\ge-(\tfrac d2+1)\mathop{\mathrm{tr}}X^2$ for the matrix $X$ of a thin weight.

| Graph | $d$ | Least $h$ on thin weights | $-d/2$ | Edge kernel |
| --- | --- | --- | --- | --- |
| Dodecahedron, distance two | 6 | $-3$ | $-3$ | $-3$ |
| Cayley graph on 42 vertices | 8 | $-3.67$ | $-4$ | $-5$ |
| The first times a triangle | 8 | $-4$ | $-4$ | $-5$ |
| The first times the rook graph | 10 | $-5$ | $-5$ | $-7$ |
| Eight graphs on 243 vertices | 22 | $-9.67$ to $-4.00$ | $-11$ | $-19$ |

Products with triangles attain the bound in every even valency from 6 on. If $w$ is in the edge kernel of the first graph and $g$ is a function with zero sum on every triangle of the second, then $w\otimes g$ is thin and $h$ acts on it by $-3$ minus half the valency of the second graph. So a proof from the local rules cannot give more than $-7$ for $d=14$. The rook graph itself has least value $-1$ and is not an example of equality.

No proof is known, and the evidence is a short list of graphs. The counts for three values above are compatible with $h=-11$, so they do not support the bound. For one triangle $T$ the opposite moves split the edges meeting $T$ in one vertex into cycles, and on one long cycle the signs can alternate freely. The bound must come from comparing different triangles at a vertex.

## Parity

Also on paper and unchecked, for 99 vertices. Let $w$ be an integral weight in the edge kernel with at least one odd value. The signs $(-1)^{w_e}$ have product one around every triangle and square. Either the odd edges are all the edges between a vertex set and its complement, and then $\sum_ew_e^2\ge240$ by [`kernel_spread`](../../lean/Conway99/KernelLoad.lean), or $G$ has a connected double cover on 198 vertices that follows the same local rules. Neither case has been excluded.

## A test for one weight

A flag is a vertex $x$ with an ordered pair of neighbours $a,b$ that are not adjacent. Let $s$ be the other common neighbour of $a,b$, and $a'$ the third vertex of the triangle on $xa$. Three involutions act on flags.
```math
\alpha(x;a,b)=(x;b,a),\qquad \beta(x;a,b)=(a;x,s),\qquad \gamma(x;a,b)=(x;a',b).
```
They satisfy $(\alpha\beta)^4=(\alpha\gamma)^4=1$, and $\beta\gamma$ has no fixed order. Let $E$ average over $b$ and $\Pi$ over all flags at $x$. Then $E$ commutes with $\beta$ and $\gamma$, $E\alpha\gamma\alpha=E$, and
```math
E\alpha E=\tfrac1{d-2}\,(d\,\Pi-1-\gamma)E .
```
These relations were confirmed on the full flag sets of three graphs.

An edge weight $w$ becomes a vector fixed by $\beta$ and $E$. Thin means $\Pi w=0$ and $w+\gamma w+\beta\gamma w=0$. The edge kernel adds $w+\alpha w+\beta\alpha w+\alpha\beta\alpha w=0$. So the edge kernel is nonzero only if this algebra has a positive functional with these properties. That can be tested with words of bounded length by semidefinite programming. The method treats one weight at a time.

[flag_hierarchy.py](https://github.com/adambetka2/solved-conjectures/blob/fcdbcdca1660c17cc9eb6f1bb534a7588c537b8b/conjectures/partial/conway-99-graph/experiments/flag_hierarchy.py) computes the least possible value of $\langle w,\alpha\beta\alpha w\rangle$ for a thin unit vector. The actual value is that of $h/(d-2)$.

| Word length | $d=4$ | $d=6$ | $d=8$ | $d=14$ |
| --- | --- | --- | --- | --- |
| 2 | $-0.875$ | $-0.969$ | $-0.986$ | $-0.997$ |
| 3, 4, 5 | $-0.500$ | $-0.750$ | $-0.833$ | $-0.917$ |
| Edge kernel, $-(d-3)/(d-2)$ | $-0.500$ | $-0.750$ | $-0.833$ | $-0.917$ |

From length 3 on the bound is exactly the value of the edge kernel. For $d=4$ and $d=6$ it is attained by real graphs. For $d=8$ and $d=14$ nothing changes up to length 6. With the edge kernel equations imposed the test stays feasible up to length 7, with margins that shrink at the same rate for $d=14$ as for $d=6$.

So these relations alone give no contradiction within reach.

**The number 99 does not help here.** The rule $A^2+A=12I+2J$ becomes $\Pi\beta\Pi\beta\Pi=\tfrac{12}{196}\Pi-\tfrac1{14}\Pi\beta\Pi$ on these vectors. Every term contains $\Pi$. Now require in addition that $\Pi$ kills every vector obtained from $w$ by the moves. The rule then holds trivially. The test stays feasible under this stronger requirement up to length 7 for $d=14$, with margins $.078,.061,.036,.017,.014$ at lengths 3 to 7. These agree with the margins without the requirement. So the rule gives no contradiction at these lengths. An earlier version of this note expected it to matter for longer words. That would need the requirement itself to become infeasible.

**Coincidences are missing.** The moves permute an actual finite set, and different words can lead to the same edge. The [relations behind $`k\le9`$](spectral_relations.md#at-most-nine-dimensions) come from such coincidences. The algebra does not see them. Products of weights on different edges are also absent, since the test is linear in $w$.

## Verification

Run `lake build +Conway99.SignedDegrees`. Both theorems use only `propext`, `Classical.choice` and `Quot.sound`, and their joint export passed `leanchecker-paranoid --from-export`. A reader who had not seen the proofs translated both statements and found no mismatch with the table above. That reader also remarked, by hand, that `signed_cut` does not need the values $0,1,-1$ when the number of nonzero entries in a row is constant and not 9. This was not formalized.

The tables come from the following commands. The second also runs the test with vertex averages set to zero. Its argument is the largest length. The values for the graphs on 243 vertices are in [the previous note](spectral_relations.md#the-edge-kernel).

```sh
cd conway-99/experiments
uv run --no-project --with numpy python wedge_relations.py
uv run --no-project --with numpy --with scipy --with cvxpy --with clarabel python flag_hierarchy.py 5
```

No search of prior work was made for these statements, so priority is unchecked.
