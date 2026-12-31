# Opposite corners

For [Problem 2](https://oeis.org/A248380/a248380.pdf) keep the
[locked statement](../../lean/Conway99/MathlibStatement.lean) with no
automorphism assumption. The parameter table and recent comparisons
are in the [literature record](../literature_status.md#before-starting-work).
The aim is $301\le m\le400$. By the dimension identity for
[commuting square weights](balanced_periods.md), an upper bound of
400 follows from 1612 independent equations among the 2079 weights.

Make a vertex of a pair of triangles meeting at a point $x$. Call it
a wedge. Join two wedges if they are opposite corners of a square.
The edge label is the other diagonal of that square. The goals are
to prove this is a simple 4-regular graph with one edge for each
nonedge of the original graph and to determine how many independent
commutator equations survive the four-term sums at its vertices.

The [Davis and Codex rank theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/conway-99-transport/RANK.md)
uses transport of edges of the original graph. The present graph
uses nonedges. A wedge centered at $x$ on $xaa',xbb'$ has four
incident labels $ab,ab',a'b,a'b'$. Over the binary field the
incidence map is the ordinary graph boundary. Over the rationals
one may take signs from the two triangle rotations. A nonzero
entry of $[A,X]$ invisible to all these readings would have to be
part of a circulation with the corresponding signs.

## The graph and two ranks

[WedgeGraph](../../lean/Conway99/WedgeGraph.lean) encodes the wedge above
$x$ facing $y$ by $x$ and its four neighbors consisting of the two common
neighbors of $x,y$ and their mates at $x$. The four form two edges in
$N(x)$. Write $R$ for this set. With $h_i=|R\cap N(i)|$ one has
$\sum_i h_i(h_i-1)=20$. The center contributes 12, its neighbors
contribute zero and every other vertex contributes zero or two.
The four contributors other than $x$ are exactly the vertices with the
same wedge above $x$. This gives 21 nodes at each $x$ and degree four.
`wedge_graph_count` gives 2079 vertices and 4158 edges.
`wedge_edge` and `wedge_unique_ends` identify a graph edge by its two
centers, which are nonadjacent in the original graph. Equivalently one
may use the opposite diagonal as the edge label.

At a wedge on $xaa',xbb'$ pair $ab$ with $a'b'$ and $ab'$ with
$a'b$. This partitions the edge labels into cycles. Following an ordered
label along one step preserves the assignment of the endpoints to the
two triangles. A circuit of labels can therefore return with the order
preserved or reversed.

Use $A$ for the original adjacency matrix. In
[WedgeGraphRank](../../lean/Conway99/WedgeGraphRank.lean) the input in
each case has dimension 2079. The measurements at all ordered corners
are $K_{a'b'}-cK_{ab}$.

| Input | $K$ | $c$ | Rank | Lost rank |
| --- | --- | ---: | --- | --- |
| Equal diagonal weights $X$ | $AX-XA$ | 1 | $r_D$ | $d_D$ |
| Opposite diagonal weights $Y$ | $AY+YA+Y$ | $-1$ | $r_S$ | $d_S$ |

All inputs are symmetric rational matrices vanishing on edges and the
diagonal. The lost rank counts the dimension in the image of the map to
$K$ annihilated by all measurements. By `wedge_ranks`,
$$
 m+r_D+d_D=2012,\qquad m+r_S+d_S=2079.
$$
`wedge_upper` gives $m\le400$ if $r_D\ge1612$ or $r_S\ge1679$.
`wedge_lower` gives $m\ge301$ if $r_D+d_D\le1711$ or $r_S+d_S\le1778$.

[WedgeGraphPaths](../../lean/Conway99/WedgeGraphPaths.lean) states the
correction explicitly. `AcrossWalk` permits repeated simultaneous mate
steps at common neighbors. By `wedge_loss_bound` it suffices to mark a set
$U$ of ordered labels such that from every ordered nonedge one can reach a
mark in either order, or return to the same unordered nonedge with a sign
incompatible with symmetry of $K$. Then the relevant loss is at most
$|U|$. In the skew case the incompatible return reverses the order. In
the symmetric case it has odd length. One mark on each cycle lacking
such a return suffices. `wedge_interval` gives $301\le m\le400$ when the
first marking condition holds, $1612\le r_D$ and $r_D+|U|\le1711$.

## Additional cancellation

By [WedgeGraphTest](../../lean/Conway99/WedgeGraphTest.lean),
`wedge_readings`, the zero measurements for the symmetric case are
equivalent to vanishing of the sum and the mixed difference of the four
entries at every wedge. For $r=Y\mathbf1$, `wedge_load_identity` gives
$$
 (AKA)_{xx}=2r_x+4(Ar)_x .
$$
Simultaneously switching the two labels in the neighborhood of $x$
negates each contributing entry of $K$, so the left side vanishes.
The matrix $2A+I$ is invertible since its square is $49I+8J$.
`wedge_signal` gives $r=0$, $AK=KA$ and $(AK)_{ij}=0$ at every edge.
These are additional restrictions on the loss. The two requested bounds
on the ranks are still open.

## Fixed examples

[The program](https://github.com/adambetka2/solved-conjectures/blob/fcdbcdca1660c17cc9eb6f1bb534a7588c537b8b/conjectures/partial/conway-99-graph/experiments/wedge_graph.py) uses the
[published 243-vertex examples](observation_budget.md#test-on-eight-graphs)
and the rook graph G0. This is diagnostic work outside Lean. Ranks at the
primes 1000003 and 65539 agreed. In every row both losses were zero.
For G2 this holds despite 540 order-preserving cycles of each of the
lengths 6, 8 and 16. The other cycles here reverse the order.

| Graph | Wedge components besides those of order 9 | Reversing cycles of lengths 3, 9, 27 | Kernel dimension before and after the readings, dual | Shift |
| --- | --- | --- | ---: | ---: |
| G0 | none | 6, 0, 0 | 1 | 4 |
| G1 | none | 8910, 0, 0 | 3025 | 2640 |
| G2 | 9720 | 2430, 360, 0 | 1919 | 1534 |
| G3 | 2 of 3888 | 3726, 864, 288 | 1965 | 1580 |
| G4 | 6 of 972 | 5022, 1296, 0 | 2154 | 1769 |
| G5 | 6 of 1215 | 4050, 1620, 0 | 1921 | 1536 |
| G6 | 4860, 4374 | 2754, 864, 396 | 1689 | 1304 |
| G7 | 4860, 4374 | 2754, 648, 468 | 1635 | 1250 |
| G8 | 2 of 4374 | 3078, 864, 360 | 1712 | 1327 |

For either input the five numbers printed by the main calculation are
the nullities using the mixed difference, the sum, the two single
differences with the other axis summed, the mixed difference and sum
together, and the original equations. For the dual use the third and
fifth, for the shift the fourth and fifth. The checks include all
translation characters. The wedge components can be smaller than the
components in [triangle slides](triangle_slides.md) because the latter
also identify the two diagonals.

## Triangle relations

For the order-reversing cycles of odd length and the order-preserving
cycles of even length, let $i$ index the steps in one traversal. Give
the triangle containing the first moving endpoint coefficient $(-1)^i$
and the other triangle the negative of that. Add the coefficients if a
triangle is repeated. The sum at every vertex is zero. At a center the
two signs cancel, at a moving endpoint successive signs cancel, and
the closing rule makes the last cancellation valid. Such a vector is
in the kernel of the vertex by triangle incidence matrix.

In the 243-vertex examples that incidence kernel has dimension 648.
The first two columns below give the ranks spanned by length-three
relations and by all the relations. Further columns measure their
pairing with the triangle values of $AX$ on
[closed periods](rational_surfaces.md). The last column is how much
rank is missed even when all cycles are used.

| Graph | Short | All | Available triangle rank | Short detects | All detect | Missed |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| G1 | 648 | 648 | 538 | 538 | 538 | 0 |
| G2 | 360 | 648 | 249 | 249 | 249 | 0 |
| G3 | 456 | 648 | 225 | 225 | 225 | 0 |
| G4 | 528 | 576 | 252 | 232 | 244 | 8 |
| G5 | 457 | 626 | 126 | 85 | 122 | 4 |
| G6 | 348 | 638 | 56 | 46 | 56 | 0 |
| G7 | 348 | 636 | 24 | 20 | 24 | 0 |
| G8 | 393 | 598 | 50 | 46 | 48 | 2 |

`--loads` prints the full period dimension, the closed period dimension,
the available rank, the ranks detected by short, long and all relations
respectively, and the rank on the full periods using triangle sums.
These relations alone leave the quiet periods untested.

```sh
cd conjectures/partial/conway-99-graph/experiments
for p in 1000003 65539; do
  for mode in "" --mixed --tracks; do
    uv run --no-project --with python-flint --with numpy --with scipy python -B wedge_graph.py --prime "$p" $mode 0 1 2 3 4 5 6 7 8
  done
  uv run --no-project --with python-flint --with numpy --with scipy python -B wedge_graph.py --prime "$p" --loads 1 2 3 4 5 6 7 8
done
```

## Verification

`lake build +Conway99.WedgeGraphPaths` built the four linked modules.
All 33 lemma and theorem axiom reports contained only `propext`,
`Classical.choice` and `Quot.sound`. A joint `leanexport` replayed
with `leanchecker-paranoid --from-export`. A proof-blind readback
matched the statements above. The interpretation by cycles and the
construction of a marking from one representative per exceptional
cycle are on paper. The formal bound assumes the stated reachability
condition on the chosen set of marks.
