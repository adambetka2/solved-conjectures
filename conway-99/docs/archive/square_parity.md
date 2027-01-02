# Parity of squares

## Target on 30 December 2026

Keep the [locked statement](../../lean/Conway99/MathlibStatement.lean) and the [square space](square_correspondence.md) of dimension $m$ over $\mathbb Q$ for every graph with parameters $99,14,1,2$. The bounds of [the edge test](edge_rank.md) come from traces, and going much lower that way needs counts that are not controlled. Here the signs are removed by working modulo 2. The two inequalities of the next section are proved in Lean. **The description of surfaces below is partly on paper or numerical, and no lower bound for $`r`$ is known here.** The exact formula for $\dim M_2$ and the treatment of spheres in Lean are in [surface_cohomology.md](surface_cohomology.md).

## Reduction

Modulo 2 the adjacency matrix satisfies $A^2=A$. Let $S$ be the space of symmetric matrices over $\mathbb F_2$ which vanish on the diagonal and on edges and are equal on the two diagonals of each square, so $\dim S=2079$. Put
```math
M_2=\{X\in S:AX+XA=X\},\qquad C_2=\{X\in S:AX=XA\}.
```
An integral basis of the primitive lattice in the square space stays independent modulo 2, so $m\le\dim M_2$. This is [`parity_dimension`](../../lean/Conway99/PrimeReduction.lean), which holds for every finite graph. It follows from `reduction_dimension`, the same comparison for any rational subspace and any prime, by the Smith normal form.

Let $r$ be the rank over $\mathbb F_2$ of the map sending $X\in S$ to the sums $`(AX+XA)_{xy}+(AX+XA)_{uv}`$ over the diagonals $xy$, $uv$ of each square. For these graphs $r$ is also the rank of the matrix on squares whose entry at $(s,t)$ is the number, modulo 2, of pairs of diagonals $xy$ of $s$ and $xy'$ of $t$ with $y$ adjacent to $y'$. This description is not stated in Lean. Then
```math
2m+r\le2\dim M_2+r\le1968 .
```
This is [`parity_rank` and `square_rank`](../../lean/Conway99/ParityRank.lean). A lower bound $r\ge1068$ would give $m\le450$, and $r\ge1170$ would give $m\le399$.

The proof uses four dimensions. First $\dim S\le2079$. Second, $M_2$ and $C_2$ lie in the kernel of the map and meet in zero, so $\dim M_2+\dim C_2+r\le2079$. Third, consider the matrices commuting with $A$. Those orthogonal to $S$ have codimension at most $2079-\dim M_2$ among them, since $M_2$ lies in the image of $X\mapsto AX+XA$. Adding transposes gives symmetric matrices with zero diagonal, equal on the diagonals of squares, which commute with $A$. Without the orthogonality condition the matrices $X+X^t$ with $AX=XA$ span at least $4851-54\cdot45=2421$ dimensions. Fourth, a matrix so obtained is constant on the three edges of every triangle, and there are 231 triangles. Therefore $\dim C_2\ge\dim M_2+2421-2079-231=\dim M_2+111$.

## Test on a known graph

Eight graphs with parameters $243,22,1,2$ are known, and [surface_cohomology.md](surface_cohomology.md#known-graphs) treats all of them. This section concerns the first, G1, which has the largest square space. The same argument has constant 517 in place of 111. A computation gives rank 7568 on its 13365 squares, so the kernel has dimension 5797 and $\dim M_2=2640$. This equals the dimension of the square space over $\mathbb Q$ found by [sister_dimensions.py](../../experiments/sister_dimensions.py). In this example the reduction loses nothing.

Decomposing by characters of the translation group explains the size of this space. At the 132 characters which are nontrivial on 6 of the 11 directions of lines the solutions have dimension 5 and are the triangle rotations. At the 110 characters nontrivial on 9 directions the dimension is 18, of which 2 come from triangle rotations. So 1760 of the 2640 dimensions depend on the translations. The ratio of 2640 to the number of squares is $16/81$, which would correspond to about 411 for 2079 squares. An argument valid for all graphs in which edges lie in one triangle and nonedges in one square would have to allow this example.

## Surfaces

Regard an element of $S$ as a function on squares, and extend it by zero to triangles. For a nonedge $n=uv$ the condition for $C_2$ at $n$ is a sum over 24 squares. On paper these squares, together with the four triangles through $u$ or $v$ and a common neighbor of $u$ and $v$, form a closed surface $z_n$ modulo 2. A program confirmed this on 400 nonedges of G1, where 40 squares occur. So $\dim C_2$ measures how far the surfaces $z_n$ are from generating all closed surfaces made of squares and triangles. This is a question about filling surfaces and does not involve the counts above.

The surface $z_n$ can fall into pieces. On paper, the edges between the neighbors of $u$ and the neighbors of $v$ form a graph on 26 vertices in which every vertex has degree 2, and each of its cycles gives a closed sphere with poles $u$ and $v$. No cycle has length 4, since it would give two vertices with three common neighbors. A cycle of length 6 which avoids the common neighbors of $u$ and $v$ comes from a cube. Only the sum of the spheres over all cycles is $z_n$, so each single sphere may be a closed surface which the $z_n$ do not generate. In G1 all nonedges have seven cycles of length 6. This is a likely reason for the large value of $\dim M_2$ there. A lower bound for $r$ therefore has to control graphs with many cubes, and not only typical ones.

In G1 the closed surfaces have dimension 11825. The 60200 spheres from the tested nonedges span 11770 dimensions. The missing 55 is the number of pairs of directions, and a sphere from a cube uses the squares of each pair an even number of times. A triangular prism is also a closed surface and uses three squares of one pair. With the 8910 prisms the span is all of the 11825 dimensions. These numbers come from [square_surfaces.py](../../experiments/square_surfaces.py), which also computes the rank 7568. They support the questions below and prove nothing about 99 vertices.

## Checks

Run `lake build +Conway99.ParityRank`. The theorems use only `propext`, `Classical.choice` and `Quot.sound`, and `leanchecker-paranoid` accepted their exports. An independent reader confirmed the statements of `reduction_dimension` and `parity_dimension`. The same reader then confirmed `parity_rank` and `square_rank` and the statements they rest on, and restated the result in Lean from explicit conditions. The corrections to the wording above are theirs.

## Next step

Find a lower bound for $r$. Ordering squares so that a triangular submatrix appears gives only a few hundred, because each square has 48 neighbors. Traces are not available over $\mathbb F_2$. Two questions remain open.

* Do the spheres above and the triangular prisms generate all closed surfaces made of squares and triangles in every graph with parameters $99,14,1,2$?
* How large can the span of these spheres and prisms be modulo the surfaces $z_n$?

An answer to both would bound $m$ without counting chains of squares.
