# Rank of a primitive weight

## Target on 29 December 2026

Keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) and the [locked statement](../../lean/Conway99/TransportEnergy.lean) unchanged. [Brouwer's table](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html) lists the problem as open. For every finite graph with Mathlib parameters $99,14,1,2$ seek a contradiction between the [forced square dimension](edge_gap.md) and an independent restriction on the [primitive weights](square_correspondence.md).

Write $E,F$ for the rational adjacency eigenspaces of eigenvalues $3,-4$, of dimensions $54,44$. Fix arbitrary bases $e_j,f_i$. For a primitive matrix $Y$ let $B(Y)_{ij}=f_i^t Y e_j$. Take the complex span of these matrices, allowing arbitrary complex linear combinations. The proposed sufficient upper bound is that **each nonzero member of this span has rank at least 42**. This condition would give $m\le270$.

The method uses the dimension argument of [Cubitt, Montanaro and Winter, Proposition 6](https://arxiv.org/pdf/0706.0705#page=2). A space of $44$ by $54$ matrices over the complex numbers with all nonzero ranks greater than $r$ has dimension at most $(44-r)(54-r)$. The bound for $r=41$ is $39$. For $r=40$ it is $56$. Under existence, $m\ge288$ and the primitive dimension is $m-231\ge57$. Therefore the first task is to deduce the existence of a nonzero matrix of rank at most 40. The next is to use the graph equations to rule out those ranks. The dimension argument alone cannot give this exclusion. The graph need not have any nonidentity automorphism.

## Checked reduction

All statements are in `Conway99.Correspondence`. The graph statements use arbitrary triangle orderings and arbitrary rational bases of the two eigenspaces.

* [pencil_dimension](../../lean/Conway99/PencilDimension.lean) gives $\dim_{\mathbb C}\mathcal P=m-231$ for [this complex span](../../lean/Conway99/PrimitivePencil.lean). A zero block pairs every vector in $F$ to zero with every vector in $E$. Hence $P_F Y P_E=0$. On the square space $Y$ is the sum of this block and its transpose. Extension to complex scalars preserves the dimension, as applying any rational linear functional on $\mathbb C$ to a complex dependence gives a rational dependence.
* [rank_equations](../../lean/Conway99/RankSection.lean) works over any algebraically closed field. Let $S$ be a subspace of the $a$ by $b$ matrices, $r\le\min(a,b)$, and choose $t$ polynomials in the entries vanishing at zero. If the only matrix in $S$ of rank at most $r$ satisfying the equations is zero, then $\dim S\le(a-r)(b-r)+t$. The case $t=0$ gives the cited rank bound.
* [forced_rank and forced_equations](../../lean/Conway99/PrimitiveRank.lean) give, for every graph in the problem and every such family with $(44-r)(54-r)+t\le56$ and $r\le44$, a **nonzero** member of $\mathcal P$ of rank at most $r$ satisfying every equation. This includes rank at most 40 with no other conditions.
* [primitive_rank_test and exclusion_suffices](../../lean/Conway99/PrimitiveRank.lean) give $m\le270$ under the minimum rank 42 hypothesis and show that the universal hypothesis implies the locked nonexistence statement. The hypothesis is unproved. A minimum rank of 41 would also suffice by `forced_rank`.

| Rank at most | Maximum extra equations at $m\ge288$ | Maximum extra equations to target $m\le280$ |
| --- | ---: | ---: |
| 40 | 0 | Does not reach 280 |
| 41 | 17 | 10 |
| 42 | 32 | 25 |
| 43 | 45 | 38 |
| 44 | 56 | 49 |

The final column counts how many equations could be imposed if their common zero set on the indicated ranks were proved to be just zero. Its entries use $280-231=49$.

## Dimension argument

Split rows into $r$ and $a-r$ and use the polynomial chart $\binom{B}{AB}$, with $B$ of size $r$ by $b$ and $A$ of size $a-r$ by $r$. Its defining ideal here is the kernel of substitution, which is prime. All minors of order above $r$ vanish, so every point of the zero locus has rank at most $r$.

[RankChart](../../lean/Conway99/RankChart.lean) successively sets coordinates of $A$ to zero, then coordinates of $B$. Each step strictly enlarges the kernel. For the first group, choose $r$ pivot columns and multiply the lower rows on those columns by the adjugate of the corresponding block of $B$. This recovers each entry of $A$ times a nonzero polynomial. In the second group the top rows already give the entries of $B$. Thus [RankLocus](../../lean/Conway99/RankLocus.lean) gives relative height at least $(a-r)r+rb$ at the origin.

Use $ab-\dim S$ linear equations for $S$, then the given $t$ polynomials. If only zero remains, the Nullstellensatz identifies the radical with the origin ideal. [SectionHeight](../../lean/Conway99/SectionHeight.lean) applies Krull's height theorem in the quotient by the chart ideal. Comparing the two heights proves the bound.

## Limits and checks

[Johnston, Lovitz and Vijayaraghavan, Theorems 2 and 4](https://arxiv.org/pdf/2210.16389#page=3) give a hierarchy for certifying the absence of small Schmidt ranks. At the first level for excluding rank at most 40, the linear map on the 41st symmetric power would have to be injective. For a space of dimension 57 its domain has dimension $\binom{97}{41}$ and its target has dimension $\binom{44}{41}\binom{54}{41}$, which is smaller. This rules out that first level at the forced dimension. Genericity does not give a criterion for the particular pencils defined by the graph.

Run `lake build +Conway99.PrimitiveRank`. The eight declarations above, including `rank_avoidance` and `rank_forced`, use only `propext`, `Classical.choice` and `Quot.sound`. Their joint export passed `leanchecker-paranoid --from-export` and a fresh reader checked the statements against the two source questions without inspecting the proofs. No new unconditional upper bound on $m$ follows from the reduction.
