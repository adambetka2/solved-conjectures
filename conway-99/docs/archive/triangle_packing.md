# Two families of triangles

The target remains [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf), in the [locked formulation](../../lean/Conway99/MathlibStatement.lean). Assume a finite simple graph $G$ with parameters $(99,14,1,2)$. No symmetry is assumed.

## A packing bound

Take two vertex-disjoint families of triangles. Within each family no edge joins different triangles. Edges between the two families are unrestricted. If the families have $r$ and $s$ triangles, then
```math
r+s\le21.
```
This is [Conway99.Packing.triangle_packing](../../lean/Conway99/TrianglePacking.lean). In particular, two disjoint induced copies of $11K_3$ cannot occur.

The idea came from asking what happens to the [ternary line labels](https://github.com/amazing-source/strongly-regular-graphs-research/blob/main/papers/srg243_eight/srg243_eight.tex) considered by Djematene. If the labels sum to zero modulo three on every triangle, each triangle is monochromatic or contains all three labels. Suppose each vertex is in just one monochromatic triangle. Each vertex then has two neighbors of its own color and six of each other color. Counting edges between colors shows that all three classes have size 33. Any two of them would violate the packing bound. This application is a deduction on paper. No such labeling is assumed in the Lean theorem.

## Projection

Write $P=(3I-A+J/9)/7$ for the orthogonal projection onto the $-4$ eigenspace. The equations $A^2=12I-A+2J$ and $AJ=14J$ give $P^2=P$. Its trace is 44.

[Conway99.Packing.projection_bound](../../lean/Conway99/ProjectionBound.lean) applies to any two orthogonal rational subspaces $U,W$ of the vertex space such that on each subspace
```math
7\langle x,Px\rangle\ge 4\lVert x\rVert^2.
```
If $u\in U$, $w\in W$ and $P(u+w)=0$, then
```math
\frac87(\lVert u\rVert^2+\lVert w\rVert^2)
\le 2\big(\langle u,Pu\rangle+\langle w,Pw\rangle\big)
=\langle u-w,P(u-w)\rangle
\le\lVert u-w\rVert^2
=\lVert u\rVert^2+\lVert w\rVert^2.
```
Thus the map $(u,w)\mapsto P(u+w)$ is injective, so $\dim U+\dim W\le44$.

For an induced $rK_3$ use vectors supported on its vertices with a common sum $c$ on each triple. Then $x^t A x=r c^2-\lVert x\rVert^2$ and
```math
7\langle x,Px\rangle=4\lVert x\rVert^2+\frac{r(r-9)}9c^2.
```
For $r\ge9$ this gives a space of dimension $2r+1$. On the other family take sum zero on every triple, giving dimension $2s$. The supports are disjoint, so $2r+1+2s\le44$. If both families have fewer than nine triples the bound already holds.

## Scope and checks

The argument excludes a particular packing. There is no lower bound here forcing two families with total size 22 in every candidate graph. Existence remains undecided by this argument.

```sh
lake build +Conway99.TrianglePacking
lake env lean --stdin <<'LEAN'
import Conway99.TrianglePacking
#print axioms Conway99.Packing.dimension
#print axioms Conway99.Packing.projection_bound
#print axioms Conway99.Packing.triangle_packing
LEAN
lake env leanexport Conway99.TrianglePacking -- \
  Conway99.Packing.dimension Conway99.Packing.projection_bound \
  Conway99.Packing.triangle_packing > triangle_packing.export
lake env leanchecker-paranoid --from-export triangle_packing.export
```

The three declarations reported only propext, Classical.choice and Quot.sound. The default kernel accepted the joint export. A fresh reader checked the statements and definitions against the source question and the recorded packing target without seeing the proofs. The application to line labels is included in the later [ternary bound](ternary_labels.md).
