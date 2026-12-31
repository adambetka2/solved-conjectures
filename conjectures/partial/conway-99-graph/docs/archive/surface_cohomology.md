# Surface cohomology of squares

## Target on 30 December 2026

Keep the [locked statement](../../lean/Conway99/MathlibStatement.lean) and the [square space](square_correspondence.md) of dimension $m$ over $\mathbb Q$ for every graph with parameters $99,14,1,2$. The [parity reduction](square_parity.md) gives $m\le m_2$, where $m_2$ is the dimension of the square space modulo 2. This note computes $m_2$ exactly as a cohomology dimension of a small complex. The goal is a bound $m\le450$, which now reads $h^2\le197+h^1$.

**That bound is not proved.** The lowest ceiling in this repository is $m\le723$, by [`gap_ceiling`](../../lean/Conway99/RunTotal.lean), and nothing here lowers it. What is proved in Lean is the exact formula and the split of the classes into spheres and a remainder.

## The complex

Work over $\mathbb F_2$. Take the functions on vertices, on edges, on faces and on nonadjacent pairs. A face is a triangle or a 4-cycle. Every 4-cycle is induced, every edge lies in one triangle, and every nonadjacent pair is a diagonal of one 4-cycle. So a face function is a symmetric matrix $Y$ with zero diagonal which is constant on the edges of each triangle and equal on the two diagonals of each 4-cycle. There are $231+2079$ faces. The maps are

* $\delta^0f$, equal to $f_x+f_y$ on an edge $xy$,
* $\delta^1W=W+AW+WA$, the sum of $W$ around each face,
* $\delta^2Y=AY+YA$, which vanishes on edges and the diagonal.

Since $A^2=A$ modulo 2, the map $X\mapsto AX+XA$ is idempotent, so $\delta^2\delta^1=0$. At a nonadjacent pair $uv$ the value $\delta^2Y$ is the sum of $Y$ over the closed surface $z_{uv}$ made of 24 squares and four triangles. Let $h^1$ and $h^2$ be the dimensions of the cohomology of this complex at edges and at faces. Here $h^2$ includes the condition $\delta^2Y=0$, so it is not the cohomology of the faces alone.

## The formula

$$
 m\le m_2,\qquad m_2+h^1=253+h^2 .
$$

This is [`surface_identity`](../../lean/Conway99/SurfaceIdentity.lean), with the inequality for $m$ in [`square_surface_bound`](../../lean/Conway99/SurfaceClasses.lean). The constant is $693-98-342$. The edges give $693$ by `edge_dimension`, the cuts $98$ by `cut_dimension`, and $342=2421-2079$ comes from the commutant of $A$ and the exact count `even_dimension_exact`. With $288\le m$ from [`edge_gap_bounds`](../../lean/Conway99/EdgeGap.lean) one gets [`surface_classes`](../../lean/Conway99/SurfaceClasses.lean),
$$
 35+h^1\le h^2 .
$$
So every such graph has at least 35 independent classes. An [equivalent count](parity_defect.md) by homology was found on paper in a parallel note.

## Spheres

For a nonadjacent pair $uv$ join $a\in N(u)$ to $b\in N(v)$ when they are adjacent. On the 26 vertices of $N(u)\cup N(v)$ this graph has degree 2, and each cycle cuts a sphere out of $z_{uv}$. Every coboundary has sum zero over each sphere, not only over $z_{uv}$. This is [`sphere_closed`](../../lean/Conway99/SphereClasses.lean). Let $h_s$ be the dimension of the face functions with sum zero over all spheres, modulo coboundaries. Then
$$
 h^2\le h_s+n
$$
for any family of $n$ linear functionals which, on cocycles, control all spheres but one at each nonadjacent pair. This is [`sphere_generators`](../../lean/Conway99/SphereCount.lean). Taking all spheres but one at each pair gives `sphere_split` and
$$
 2m+2h^1\le506+2h_s+s,\qquad 70+2h^1\le2h_s+s,
$$
where $s$ sums, over ordered nonadjacent pairs, the number of cycles minus one. These are `sphere_bound` and `sphere_supply`. If no $z_{uv}$ splits then $h_s=h^2\ge35$.

The bound by $s$ is far from sharp, since one sphere can serve several pairs. A cube serves four. The version with a chosen family is the one to use.

## Known graphs

The same complex exists for every graph with one triangle on each edge and one 4-cycle on each nonadjacent pair. The constant 253 becomes 3 for the rook graph on 9 vertices and 1023 for the parameters $243,22,1,2$. [surface_cohomology.py](https://github.com/adambetka2/solved-conjectures/blob/fcdbcdca1660c17cc9eb6f1bb534a7588c537b8b/conjectures/partial/conway-99-graph/experiments/surface_cohomology.py) computes the dimensions for the rook graph R and the eight graphs of [Djematene](https://github.com/amazing-source/strongly-regular-graphs-research/blob/main/papers/srg243_eight/srg243_eight.tex). In all nine $h^1=0$ and the formula agrees with a separate computation of $m_2$.

| Graph | $h^2$ | $m_2$ | distinct spheres | $h_s$ | $h_{sp}$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| R | 1 | 4 | 9 | 1 | 0 |
| G7 | 229 | 1252 | 49248 | 1 | 0 |
| G6 | 287 | 1310 | 50949 | 1 | 0 |
| G8 | 307 | 1330 | 50814 | 1 | 0 |
| G2 | 562 | 1585 | 53460 | 2 | 0 |
| G5 | 565 | 1588 | 57591 | 7 | 1 |
| G3 | 577 | 1600 | 58212 | 2 | 0 |
| G4 | 792 | 1815 | 58644 | 15 | 0 |
| G1 | 1617 | 2640 | 53460 | 55 | 0 |

The column $h_{sp}$ also asks for sum zero over all triangular prisms. In these graphs nearly every class is seen by a sphere or a prism. In G7, the graph with the fewest classes, cubes alone see 225 of the 229. These are computations outside Lean, and nine graphs with large groups say little about a graph without symmetry.

## Where this stands

A bound by this route needs two statements about graphs with parameters $99,14,1,2$.

1. A bound for $h_s$ or $h_{sp}$. If no $z_{uv}$ splits this contains the whole question, so it cannot follow from counting spheres.
2. A bound for the rank of the sphere sums on cocycles. Counting spheres is not enough. The [limit used for cubes](square_value.md#second-moment) is in the thousands, while the rank has to be at most about 197.

When $h^1=0$ the bound $h^2\le197$ requires 1518 independent surfaces $z_{uv}$. Clearing faces vertex by vertex, as in [surface_moves.md](surface_moves.md), has been carried out at the three vertices of a triangle and accounts for 196. Each further step needs nonadjacent pairs which avoid the closed neighborhoods of all earlier vertices, and these soon cover the graph. This is the step that fails.

## Grids, prisms and the rational form

The rational form uses the [period space](balanced_periods.md) of dimension $p$, with $m+k=298+p$ where $k$ is the dimension of the edge kernel. The [period target](period_grids.md) is $p\le g$ for graphs whose only automorphism is the identity, where $g$ is the number of induced $3\times3$ rook grids. The opposite estimate $g\le p+1$ is proved there. The note [period_sources.md](period_sources.md) lists the ranks of the grid sums in the known graphs. For a graph satisfying the target, $m\le298+g-k$. Here $g\le126$, since $27P+36g\le24948$ for the number $P$ of prisms by [`prism_grid_bound`](grid_trade.md#exact-range-of-the-three-inequalities), and $6g\le P$ because a grid contains six prisms and a prism lies in at most one grid. That would give $m\le424$. The target is open, and grid sums alone do not determine the periods in the seven graphs other than R and G1.

One more computation was made here. Reading a period only through its sums over the three squares of each prism determines it in G2, G3, G4, G6, G7 and G8. In G5 one dimension of the 380 is missed, so this is not a law for the whole family. There are far more prisms than periods in these graphs, so the six positive cases are weak evidence. G1 was not run.

## Checks

```sh
lake build +Conway99.SphereCount
cd conjectures/partial/conway-99-graph/experiments
uv run --no-project --with numpy --with scipy --with numba python -B surface_cohomology.py 0 1 2 3 4 5 6 7 8
```

The theorems use only `propext`, `Classical.choice` and `Quot.sound`, and `leanchecker-paranoid` accepted their exports. Two independent readers who had not seen the proofs translated the statements back and confirmed them. They also recomputed $h^1$, $h^2$, $h_s$ and $m_2$ from the definitions for R and G7.

No search of prior work was made for this note, so priority is unchecked.
