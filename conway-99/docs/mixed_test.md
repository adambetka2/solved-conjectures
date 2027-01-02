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
```math
2z\sum_i c_i|n_i|^2-z^2\sum_{i,j}c_ic_j\langle n_i,n_j\rangle^2\le1914-m .
```

**First version.** The test behind 723 is the same inequality for the marks that are squares and thin edges, with one loss. At the weights $f=2$, $g=1$, $l=265/3$, $p=1/4$, $t=1$ its operator is $49(1-Q\Pi_NQ)$ for two explicit projections, so it has the eigenvalue 49 on a space of dimension at least 165. Counting these eigenvalues exactly instead of estimating them gives 719. All counts were already in Lean.

**Second version.** The weights in `tip_ceiling` are $1/32$ per ordered circuit, $(19/125)/6$ per ordered triangle and $3/100$ per vertex. Each 0/1 square mark occurs eight times, for total weight $1/4$. For marks $X$, $Y$ with row sums $x$, $y$ the product of the images is
```math
49\langle X,\Pi_NY\rangle=24\langle X,Y\rangle-2\langle X,AY\rangle-2\langle X,AYA\rangle-x\cdot y+\tfrac34x\cdot Ay-\tfrac1{18}\Big(\sum x\Big)\Big(\sum y\Big).
```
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

## Conditions at 716

Use the ordered counts in [`weighted_ceiling`](../lean/Conway99/TipCeiling.lean). Write $P$ for the number of prisms, $C$ for the sum of [`met`](../lean/Conway99/CoincidenceDensity.lean) over the 16,632 ordered circuits and $K$ for `cubeMass`. Each circuit $xuyv$ contributes the number of [three-element sets in the neighborhood of](../lean/Conway99/CubeTriples.lean) $`x`$ in which each pair has a common neighbor adjacent to $y$. This $K$ uses multiplicities. In this convention `cube_budget` gives $K+2C+12P\le49896$. The earlier paper notation $4K_{\rm old}+3P+2T_{\rm old}\le12474$ used distinct cubes and coincidences. The numerical value with the original weights was about $716.988$.

For a vertex $t$ adjacent to none of the four corners, let $L_{xy}(t)$ count ordered adjacent pairs $j,k$ in the neighborhood of $t$ with $j$ adjacent to $x$ and $k$ adjacent to $y$. Sum $(L_{xy}(t)-L_{uv}(t))^2$ over these $t$ and all ordered circuits to get $D=$ `diagonalGap`. [`square_tips_gap`](../lean/Conway99/SquareTips.lean) retains $16D$ in the square–tip estimate.

[`joint_cube_bound` and `joint_endpoint`](../lean/Conway99/JointCeiling.lean) give
```math
2005(m-716)+\tfrac{14}{375}D<K-36856,
\qquad m=716\ \Longrightarrow\ P\le451,\quad K>36856,\quad D+75P<47272.
```
Thus any failed endpoint condition gives $m\le715$. The stronger hypotheses $K\le28800$ and $K\le16000$ give $m\le711$ and $m\le705$, respectively. At 716, `endpoint_trace` also gives $\mathop{\mathrm{tr}}(\mathrm{thinGap})\ge35620/9$ and `returnMass` at most 10824 via the [thin moment identities](../lean/Conway99/ThinMoments.lean).

## Higher traces

For each ordered circuit, ordered triangle and vertex take $n_i=$ `mixedLift` of the mark, with weights $1/32$, $(309/2000)/6$ and $29/1000$ respectively. Define $F(X)=\sum_i c_i\langle n_i,X\rangle n_i$, $z=2573/4900000$, $\Delta=z\mathop{\mathrm{tr}}(F^3)-\mathop{\mathrm{tr}}(F^2)$ and $T=\mathop{\mathrm{tr}}(F^4)$. Expanding the squared remainder in the [polynomial rank inequality](../lean/Conway99/CubicResidual.lean) gives [`frame_fit` and `mixed_gram_residual`](../lean/Conway99/MixedTest.lean). This adds $2r\Delta-r^2 T$ to the left side of the rank test for every rational $r$. [`tip_fourth_pos` and `residual_ceiling`](../lean/Conway99/MarkResidual.lean) give $T>0$ and, at $r=\Delta/T$,
```math
m+\frac{\Delta^2}{T}+\frac{D}{52500}+\frac{P}{570}<716+\frac{191}{200}.
```
Reaching $191/200$ with the three nonnegative terms would exclude 716. [`residual_target`](../lean/Conway99/MarkResidual.lean) gives $m\le550$ if $\Delta^2/T\ge166$. No uniform bound of either size is known here.

## Tests on subspaces

Set $H=N\cap(\texttt{extendedSquares}\cap\texttt{mixed})^\perp$ as in [`markSpace`](../lean/Conway99/MixedTest.lean). Let $\Pi$ be its orthogonal projection for the rational entry pairing. [`tip_credit`](../lean/Conway99/MarkResidual.lean) keeps the entire remainder. For every $r\in\mathbb Q$ the two terms
```math
2r\Delta-r^2 T+\|\Pi-zF+rF^2\|_{\mathrm{HS}}^2
```
can replace $\Delta^2/T$ in the strict bound above. At $r=0$, write $E(X)=X-zFX$. For any rational subspace $U\subseteq H$ and $q\in\mathbb Q$, [`mark_subspace`](../lean/Conway99/MarkResidual.lean) gives
```math
\big(\forall X\in U,\quad \|E(X)\|^2\ge q\|X\|^2\big)
\quad\Longrightarrow\quad
m+q\dim U+\frac{D}{52500}+\frac{P}{570}<716+\frac{191}{200}.
```
The matrix norm is Frobenius. The proof restricts the operator to $U$ before taking its squared Hilbert–Schmidt norm. On the span of one nonzero matrix, [`mark_endpoint`](../lean/Conway99/MarkResidual.lean) requires $`\|E(X)\|^2<(191/200)\|X\|^2`$ at 716. On a larger subspace, [`mark_target`](../lean/Conway99/MarkResidual.lean) gives $m\le550$ when the displayed hypothesis holds and $q\dim U\ge166$. Finding such a matrix or subspace that excludes an endpoint in every graph remains open.

## What stops the method

[`joint_barrier`](../lean/Conway99/JointBarrier.lean) uses $P=0$, $C=5200$, $K=38400$, $D=16632$, bent mass $20800$, folded fourth trace $703656$ and [Möbius mass](dense_sets.md#conditions-at-290) $205920$. These numbers satisfy the listed scalar constraints, including the two fourth-trace bounds. For every choice of rational weights, the mixed bound without higher traces exceeds 716 and the bent test permits $k=8$. The tuple is a witness for those estimates only. It establishes neither graph realizability nor compatibility with the higher traces.

There is also a separate unused term. For the square $q$ let $V$ be the part of the identity that the test does not reach and $D_q$ the commutator of $A$ with the image of $q$ under $V$. The exact form of the inequality subtracts a multiple of $\sum_q|D_q|^2$ from the bound.

* The previous numerical optimization gave about 716.95. The scalar witness above proves that weights alone cannot reach 715 with the specified estimates.
* On paper two further arguments give 715, each read by a separate referee. Neither is in Lean. They improve the bounds for cubes at a pair of vertices with two coincidences and use that the two diagonals of a square cannot always be joined equally often at a vertex.
* The older estimates of about 2430 cubes allowed and 170 expected use distinct cubes. To apply an outside bound one must relate its convention to the ordered mass $K$.
* If all counts had the values expected in a random graph of this kind the test would give about 684. This is an estimate and not a theorem.
* Other local weights do not help. In the graph G7 on 243 vertices the best couplings between squares, triangles and vertices that share a vertex, an edge or a triangle change the value by 0.7 on the scale of 2079 squares. Coupling opposite faces of cubes gains between 2 and 5 in G1, G4 and G7. These are computations outside Lean.
* In the known graphs with 243 vertices $|D_q|^2$ is close to one per ordered pair of nonadjacent vertices. A lower bound of one half for 99 vertices would give $m\le687$. The best proved lower bound is about forty times smaller than the measured value.

## Checks

```sh
lake build +Conway99.MarkResidual +Conway99.JointBarrier +Conway99.DiagonalCeiling
```

The [endpoint and trace checks](../PROOF.md#verification) cover the updated tests. For the two original ceilings, the following checks were recorded.

All theorems use only `propext`, `Classical.choice` and `Quot.sound`. For both ceilings a reader who had not seen the proof translated the statement back from the definitions. The reader also proved in Lean that the space equals the one written with Mathlib terms only. The export of each theorem was accepted by the paranoid kernel and by a second checker.

The traces were compared with explicit matrices on graphs with 243 vertices outside Lean before they were formalized. The original note reported no prior-work search for that method. See the [subsequent comparison](literature_status.md#diagonal-signs).
