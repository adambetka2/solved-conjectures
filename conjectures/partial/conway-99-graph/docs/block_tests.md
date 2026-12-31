# Tests on one eigenspace

## Question on 30 December 2026

Keep the [locked statement](../lean/Conway99/MathlibStatement.lean) unchanged and let $m$ be the dimension of the [square space](archive/square_correspondence.md) of a graph with parameters $99,14,1,2$. The best ceiling in Lean is $m\le723$, from two moments of a trace. The request was an upper bound method of a different kind that provably has room to reach 450.

**The inequality below is proved for every such graph, and so is the statement that it loses nothing in the limit. No number below 723 follows yet.** What is missing is a bound for one explicit space, called the remainder.

## The inequality

The adjacency matrix $A$ has the eigenvalues $14,3,-4$ with multiplicities $1,54,44$. Consider

* $B_3$, the symmetric matrices $X$ with $XA=3X$, of dimension 1485,
* any subspace $T$ of the symmetric matrices $Y$ with $YA=-4Y$, whose whole space has dimension 990,
* the remainder $Z(T)$, the matrices in $B_3+T$ with equal entries on the two diagonals of every 4-cycle.

For every $T$,

$$
m+\dim T\le594+\dim Z(T).
$$

**Proof.** The space of sign matrices has one dimension for each of the 2079 squares and contains the square space. Pair it with $B_3+T$ by the trace. The square space pairs to zero with $B_3$ and with $T$, because $XA+AX+X=0$ on it. The kernel of the pairing on the side of $B_3+T$ is $Z(T)$. So at least $1485+\dim T-\dim Z(T)$ dimensions of the 2079 are not in the square space.

No trace of an operator, no moment and no count of subgraphs is used.

## Verified statements

[BlockTests](../lean/Conway99/BlockTests.lean), for every graph with `G.IsSRGWith 99 14 1 2`:

| Theorem | Statement |
| --- | --- |
| `block_bound` | The inequality above for every $T$. |
| `single_block_bound`, `single_block_iff` | The case $T=0$: $m\le594+\dim Z(0)$, where $Z(0)$ consists of the symmetric $X$ with $XA=3X$ and equal entries on square diagonals. |
| `projector_remainder`, `remainder_positive` | The projector on the eigenspace of 3 lies in every $Z(T)$, so $\dim Z(T)\ge1$. |
| `block_exact` | For $T$ of dimension 990 the inequality is an equality. |
| `block_complete` | For every number $M$, $m\le M$ holds if and only if some $T$ gives $594+\dim Z(T)\le M+\dim T$. |
| `block_reach` | If some $T$ has $\dim T\ge145$ and $\dim Z(T)\le1$, then $m\le450$. |

So the method has no barrier of its own. If $m\le450$ is true for a graph, some $T$ proves it. This is a reformulation and gives no evidence that $m\le450$ is true. By an argument on paper from the review, a space $T$ as in the last theorem exists if and only if $\dim Z(0)=1$ and $m\le450$. The case $T=0$ is the first real target, since it asks for one explicit statement and already gives $m\le595$.

## The remainder is carried by triangles

Take $T=0$ and write $Z=Z(0)$ and $Z_0$ for its subspace of matrices with zero diagonal and zero entries on edges. [BlockEdges](../lean/Conway99/BlockEdges.lean) proves, for every such graph,

$$
\dim Z\le231+\dim Z_0,\qquad m\le825+\dim Z_0 .
$$

| Theorem | Statement |
| --- | --- |
| `triangle_rows` | For $X$ in any $Z(T)$ and any triangle, the three row sums of the $3\times3$ block of $X$ on the triangle are equal. |
| `totals_zero` | If the block total of $X\in Z$ is zero on every triangle, then $X\in Z_0$. |
| `single_block_edges`, `zero_edge_bound` | The two inequalities above. |

**Proof.** $X$ commutes with $A$. Compare the entries of $XA$ and $AX$ at an edge $xy$ with third vertex $z$. The twelve squares on the edge contribute equally to both, because $X$ agrees on their diagonals. What remains is $X_{xx}+X_{xz}=X_{yy}+X_{yz}$, which is the statement on row sums. If all block totals vanish then all row sums vanish. Adding them over the seven triangles at $x$ and using $XA=3X$ gives $14X_{xx}+6X_{xx}=0$. So the diagonal is zero, and then the edge entries are zero. There are 231 triangles.

This splits the open step into two parts. The first is a space of functions on triangles, the second is $Z_0$.

**Modulo 2.** The eigenvalue 3 is odd, so $A^2=A$ modulo 2 and the condition on $Z$ becomes $AX=X$. A space of rational solutions of integer equations has at most the dimension of the space of solutions modulo 2. For the graphs with 243 vertices the odd eigenvalue is $-5$. These are exact ranks over the field with two elements, outside Lean.

| Graph | Zero diagonal and edges | All of the remainder |
| --- | ---: | ---: |
| rook | 0 | 6 |
| G1 | 0 | 121 |
| G3 | 0 | 3 |
| G4 | 0 | 8 |
| G5 | 3 | 7 |
| G6 | 0 | 2 |
| G7 | 0 | 1 |
| G8 | 0 | 2 |

The value for zero diagonal and edges is 0 even in G1, but it is 3 in G5, so vanishing is not a law of the family. In the triangle-free Gewirtz graph the corresponding rational space for the eigenvalue 2 has dimension 70. There the number of equations does not exceed the number of unknowns.

## Measurements

These ranks are floating-point computations outside Lean on the graphs with 243 vertices. There $B$ has dimension 8778 for the eigenvalue 4, there are 13365 squares, and $T$ is the space of symmetric matrices on a random subspace of dimension $f$, invariant under the translations. The level of 450 at 99 vertices corresponds to a share of $450/2079=0.2165$.

| Graph | Remainder at $f=0$ | at $f=27$ | at $f=54$ | Smallest share seen | $f$ there |
| --- | ---: | ---: | ---: | ---: | ---: |
| G7 | 1 | 1 | 1 | 0.099 | 81 |
| G6 | 1 | 1 | 7 | 0.111 | 79 |
| G8 | 3 | 3 | 9 | 0.112 | 79 |
| G5 | 11 | | | 0.115 | 110 |
| G4 | 67 | | | 0.132 | 108 |
| G3 | 34 | 34 | 87 | 0.149 | 73 |
| G1 | 363 | | | 0.198 | 110 |

* At $f=110$, the full space, the computed bound equals the known $m$ in G1, G4 and G5. This agrees with `block_exact`.
* In G6 and G7 the remainder for $f=0$ is exactly the projector.
* In G1, where every two triangles at a vertex span a grid, the remainder is large. A proof that the remainder is 1 has to use something that fails there. The weaker target of 128 at 99 vertices is not excluded by G1.
* G2 was not run.

With a remainder of 1 the bound at 99 vertices would be 595 for $T=0$ and 442 for the symmetric matrices on a 17-dimensional subspace.

## Why this problem is different

A period bound asks that two spaces meet only in a known 364-dimensional space when their dimensions leave almost no room. The remainder for $T=0$ asks that 1485 dimensions satisfy 2079 equations with one known exception. With $\dim T=153$ it is 1638 dimensions. There is slack in both cases.

## The step that is open

Bound $\dim Z(T)$ for one $T$. For $T=0$ this means bounding the possible triangle totals and $Z_0$. A number below 723 needs $\dim Z(0)\le128$. If $Z_0=0$ this asks for 103 independent linear relations among the 231 triangle totals, not for a unique solution. In G1 the remainder modulo 2 has dimension 121 and there are 891 triangles. Facts from trying:

* **Row by row elimination is too weak.** Setting rows to zero one at a time and counting the free entries of the next row gives about half the number of squares on G1, G2 and G7. On random systems of 231 triangles on 99 points it gives about 1010. It uses only the equations near the rows already treated.
* **There is no product structure.** In the rook graph $Z(0)$ is closed under $XY+YX$. In G5 it is not, by 37 percent of the norm for random elements.
* **The equations of a few rows never suffice.** In G1 and G7 the equations of all 43 rows at two adjacent vertices and their neighbors, taken modulo 2, do not force one entry.

A geometric form may help. For $X$ in $Z(0)$ add a multiple of the projector to make it positive semidefinite with a kernel. It is then the Gram matrix of vectors $g_x$ in fewer than 54 dimensions with $\sum_{y\sim x}g_y=3g_x$ and $g_i\cdot g_j=g_k\cdot g_l$ on the two diagonals of every square. So $\dim Z(0)=1$ says that the graph has only one such representation up to scale. By `triangle_rows` the center of each triangle is the foot of the perpendicular from the origin to its plane. The rest of this form is not in Lean.

## A pattern in the known graphs

The bound $m\le648+q$ in [the remainder modulo 2](binary_remainder.md) needs $q\le25$ for $m\le673$. **No bound on $q$ is proved.** In G1 to G6 and G8 every member of that space has equal entries on at least one pair of opposite sides in every square. In G7 the space is one-dimensional and nothing can fail.

This does not come from the squares near a vertex. For G4 and G5 the conditions were added in order of distance from vertex 0. The 4400 squares meeting its closed neighborhood have rank 4389. After 5800 squares 206 dimensions remain, and random members still break the pattern in a quarter of the squares at the vertex, as unrelated values would. With all squares 6 and 7 dimensions remain and the pattern holds. So it describes the final space and gives no way to bound it. These are computations outside Lean.

## Checks

`lake build +Conway99.BlockEdges` compiled both files. The fifteen theorems use only `propext`, `Classical.choice` and `Quot.sound`. A `leanexport` replay with `leanchecker-paranoid --from-export` accepted them. A reader who had not studied the proofs translated the statements back and found that they match this note. That reader saw a few proof lines by accident, so the review was not perfectly blind. A second reader did the same for the six theorems of `BlockEdges` and found that they match.

```sh
cd conjectures/partial/conway-99-graph/experiments
uv run --no-project --with numpy --with scipy python -B block_tests.py 1 3 4 5 6 7 8
```

The spaces `positiveBlock` and `negativeBlock` and their dimensions come from [earlier work on balanced spaces](archive/balanced_dimension.md#cancellation-between-the-two-eigenvalues), which used the second one to count periods. No search of prior work was made for the inequality.
