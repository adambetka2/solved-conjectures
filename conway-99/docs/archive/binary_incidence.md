# Binary incidence and uncovered squares

The target remains [Conway's question 2](https://oeis.org/A248380/a248380.pdf) as in [Adjacency rigidity](adjacency_rigidity.md). Existence stays open here. Throughout, $G$ is a finite simple graph with `G.IsSRGWith 99 14 1 2`. Write $P$ for the number of unordered pairs of disjoint triangles joined by three edges, $U$ for the number of squares in no such prism, and $B$ for the number of ordered bare triples in [Prism moments](prism_moments.md).

In [BinaryIncidence.lean](../../lean/Conway99/BinaryIncidence.lean), `triangleMap` sends a binary label on each vertex to its sum on each triangle. Let $k$ be its nullity, $M=2^k$ and $r=99-k$ its rank. The results in `Conway99.Cells` include

* `uncovered_rank`, which gives $54(M-1)\le UM$,
* `rank_trade`, which gives $(156P+1296)M\le133056M+1296$,
* `full_rank`, which gives $r=99$ for $U<27$, and
* `rank_thresholds`, with the following implications.

| Lower bound on $P$ | Lower bound on $r$ |
| --- | --- |
| 849 | 99 |
| 847 | 98 |
| 846 | 97 |
| 845 | 95 |

These restrictions couple the square counts to the even sets studied by [Cinna Davis and OpenAI Codex](https://itsdavis.com/solved-conjectures/results/conway-99-transport/binary-incidence/four-words/). Their argument for an unconditional rank bound uses the real spectrum and character sums. Here we use their elementary weight restriction and the parity of labels in the cells around each vertex. No bound on the rank is assumed.

## A local obstruction

Take a kernel word $c$. On any triangle $xyz$, $c(y)+c(z)=c(x)$ over $\mathbb F_2$. The sum of $c$ over the neighbors of $x$ is $7c(x)=c(x)$ by their triangle pairing. Summing over $x$ and using regularity gives $\sum c=0$. Consequently the labels in the second neighborhood of $x$ sum to zero.

For $c(x)=1$, precisely seven of its neighbors are labelled one. If $s>0$ vertices are labelled one and $d(y)$ counts their neighbors at $y$, then over the vertices labelled zero,
```math
\sum d=7s,\qquad \sum d^2=2s(s-22).
```
Indeed $A^2=12I-A+2J$ gives the square sum over all vertices and the $s$ excluded terms are all $49$. Cauchy–Schwarz gives $(s-36)(121-2s)\ge0$. This is `TriangleParity.weight` in [TriangleParity.lean](../../lean/Conway99/TriangleParity.lean).

Use the seven axes and four-point cells $C_{ij}$ at $x$ from [Counting prisms by axes](axis_counts.md), now **without** the coverage assumption. On the seven axes draw an undirected edge $ij$ exactly when
```math
m_{ij}=c(x)+\sum_{y\in C_{ij}} c(y)=1.
```
The sum of these 21 bits equals $c(x)$. At each axis the incident sum is zero. In fact for each of its two signed parents $a$ the sum over its neighbors in the second neighborhood of $x$ equals $c(a)-c(x)-c(\bar a)=0$, where $\bar a$ is its mate. Combining the two signs gives the cell sum over that axis. Thus if $c(x)=1$ there is an edge, and each of its endpoints has at least one further incident edge. This gives at least three distinct edges by `Root.three_faults` in [ParityCycles.lean](../../lean/Conway99/ParityCycles.lean).

Two parallel flips in a cell force its bit to vanish. Indeed the labels on the endpoints of each flip sum to the label at its signed parent, and the two parents have sum $c(x)$. Therefore a cell whose bit is one misses at least one flip in each direction. Their intersection is an uncovered corner. Either there is a second uncovered corner or both opposite flips are present, giving a corner with two directions outside a grid. In the notation of [Square defects](square_defects.md) these contribute at least two to $r_x+s_x$ per such cell, with $r_x$ uncovered and $s_x$ doubly covered outside grids. The bound $s_x\le r_x$ then gives $r_x\ge3$. See [ParityCorners.lean](../../lean/Conway99/ParityCorners.lean).

## Summing

Let $T$ count vertices with $r_x+s_x\ge6$. Every kernel word vanishes outside these vertices by `TriangleParity.support`. In [ParitySupport.lean](../../lean/Conway99/ParitySupport.lean), `corner_count` and `corner_trade` give
```math
3T\le4U,\qquad 12T+8U+156P+B\le133056.
```
For the second inequality use $\sum r_x=4U$ and $\sum(r_x-s_x)=8316+36g-12P$, where $g$ counts grids. Combine $6T\le \sum(r_x+s_x)$ with $180P+24U+B\le149688+72g$ from `double_bound`. In particular $18T+156P\le133056$.

Each of the $M-1$ nonzero kernel words uses at least 36 vertices. At any vertex at most half the words have value one, since adding a word with value one there sends those words injectively to words with value zero there. This gives $72(M-1)\le TM$ by `binary_support`. Substitution yields the rank bounds above.

Build with `lake build +Conway99.BinaryIncidence` from the repository root. Inspect `#print axioms Conway99.Cells.rank_trade` and the other declarations in the same namespace.
