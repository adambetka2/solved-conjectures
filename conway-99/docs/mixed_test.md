# Mixed matrices with zero diagonal

## Question on 31 December 2026

Keep the [locked statement](../lean/Conway99/MathlibStatement.lean) unchanged and let $m$ be the dimension of the [square space](archive/square_correspondence.md) $M$ of a graph with parameters $99,14,1,2$. The ceiling was $m\le723$ from [`gap_ceiling`](../lean/Conway99/RunTotal.lean). That test ignores that every matrix in $M$ has zero diagonal. How much does this condition give, and what is the best bound a test with one intermediate square can reach?

**Proved in Lean for every such graph:** [`diagonal_ceiling`](../lean/Conway99/DiagonalCeiling.lean) gives $m\le719$ and [`tip_ceiling`](../lean/Conway99/TipCeiling.lean) gives $m\le716$. With $m=298+p-k$ and $k\le8$ the second gives $p\le426$.

These are averaging arguments. They count how often squares, triangles and vertices meet, and they use no structure of a single matrix. The last section says why this method does not reach 550.

## The space

Let $N$ be the space of symmetric rational $X$ with $AX+XA+X=0$ and zero diagonal. The equation alone leaves 2376 dimensions. The diagonal of such a matrix can be any vector with sum zero, so $\dim N=2376-98=2278$. The upper bound is [`zero_mixed_rank`](../lean/Conway99/ZeroDiagonal.lean).

$N$ contains $M$ and all commutators $[A,K]$ with $K$ skew, supported on edges and with zero row sums. Together they have dimension $m+364$. They are orthogonal to the 0/1 matrices of three kinds of marks:

* the two diagonals of a square,
* the three edges of a triangle,
* the edges of the seven triangles at a vertex, called a tip.

So the images of the marks in $N$ span a space of dimension at most $1914-m$. For vectors $n_i$ in that space with weights $c_i$ and every rational $z$
$$
2z\sum_i c_i|n_i|^2-z^2\sum_{i,j}c_ic_j\langle n_i,n_j\rangle^2\le1914-m .
$$

**First version.** The test behind 723 is the same inequality for the marks that are squares and thin edges, with one loss. At the weights $f=2$, $g=1$, $l=265/3$, $p=1/4$, $t=1$ its operator is $49(1-Q\Pi_NQ)$ for two explicit projections, so it has the eigenvalue 49 on a space of dimension at least 165. Counting these eigenvalues exactly instead of estimating them gives 719. All counts were already in Lean.

**Second version.** Squares, triangles and tips get the weights 1, $19/125$ and $3/100$. For marks $X$, $Y$ with row sums $x$, $y$ the product of the images is
$$
49\langle X,\Pi_NY\rangle=24\langle X,Y\rangle-2\langle X,AY\rangle-2\langle X,AYA\rangle-x\cdot y+\tfrac34x\cdot Ay-\tfrac1{18}\Big(\sum x\Big)\Big(\sum y\Big).
$$
It depends only on how the two marks are joined by edges. Every sum below is over ordered pairs of marks.

| File | Content |
| --- | --- |
| [MixedForm](../lean/Conway99/MixedForm.lean) | The form above and the three kinds of marks |
| [MixedTest](../lean/Conway99/MixedTest.lean) | `mixed_test`, the inequality for all weights |
| [SquarePairs](../lean/Conway99/SquarePairs.lean) | Two squares, with cubes, prisms and coincidences |
| [SquareFaces](../lean/Conway99/SquareFaces.lean), [SquareTips](../lean/Conway99/SquareTips.lean) | A square with a triangle, a square with a tip |
| [FaceTips](../lean/Conway99/FaceTips.lean) | Triangles and tips among themselves |
| [HexTriangles](../lean/Conway99/HexTriangles.lean) | Two bounds for the counts left over. One uses that two hexagons around triangles are never matched, by [`degree_budget`](../lean/Conway99/DegreeBudget.lean). |
| [TipCeiling](../lean/Conway99/TipCeiling.lean) | `cap_budget`, `cubes_capped` and the final arithmetic |

With $P$ prisms, $K$ cubes and $T$ coincidences the earlier counts give $4K+3P+2T\le12474$. The final value is $716.988$.

## What stops the method

One term is thrown away. For the square $q$ let $V$ be the part of the identity that the test does not reach and $D_q$ the commutator of $A$ with the image of $q$ under $V$. The exact form of the inequality subtracts a multiple of $\sum_q|D_q|^2$ from the bound.

* With the counts that are in Lean the best weights give 716.95. So 715 needs a new count or a part of the dropped term.
* On paper two further arguments give 715, each read by a separate referee. Neither is in Lean. They improve the bounds for cubes at a pair of vertices with two coincidences and use that the two diagonals of a square cannot always be joined equally often at a vertex.
* The number of cubes matters most. The present count allows about 2430. A proof of at most 1800 would give 714 and at most 1000 would give 708 with the same compiled inequality. In a random graph of this kind one expects about 170.
* If all counts had the values expected in a random graph of this kind the test would give about 684. This is an estimate and not a theorem.
* Other local weights do not help. In the graph G7 on 243 vertices the best couplings between squares, triangles and vertices that share a vertex, an edge or a triangle change the value by 0.7 on the scale of 2079 squares. Coupling opposite faces of cubes gains between 2 and 5 in G1, G4 and G7. These are computations outside Lean.
* In the known graphs with 243 vertices $|D_q|^2$ is close to one per ordered pair of nonadjacent vertices. A lower bound of one half for 99 vertices would give $m\le687$. The best proved lower bound is about forty times smaller than the measured value.

## Checks

```sh
lake build +Conway99.TipCeiling +Conway99.DiagonalCeiling
```

All theorems use only `propext`, `Classical.choice` and `Quot.sound`. For both ceilings a reader who had not seen the proof translated the statement back from the definitions. The reader also proved in Lean that the space equals the one written with Mathlib terms only. The export of each theorem was accepted by the paranoid kernel and by a second checker.

The traces were compared with explicit matrices on graphs with 243 vertices outside Lean before they were formalized. No search of prior work was made for the method. The bound concerns a space defined in this project.
