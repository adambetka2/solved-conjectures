# Differences across intersecting triangles

For [Problem 2](https://oeis.org/A248380/a248380.pdf) use the [locked statement](../../lean/Conway99/MathlibStatement.lean), including asymmetric graphs. The question remains whether any graph satisfying the four parameters exists. The intermediate target is $301\le m\le400$ for the [rational square space](square_correspondence.md). A possible route uses two incidence matrices with 2079 rows and 2079 columns. This note is exploratory.

For each pair of distinct triangles $xaa',xbb'$ through a common vertex, take the difference
$$
X_{ab}-X_{a'b}-X_{ab'}+X_{a'b'}.
$$
The four entries come from four different induced squares. Changing the order within either pair only changes a row sign. We consider the two maps $W_+,W_-$ obtained by putting equal or opposite weights on the two diagonals. At general valency $2s$ the count of rows and columns is $v\binom s2$. If the mixed differences detect an explicit structural part of either square space, we can try to bound the remaining rank using the incidence geometry.

## Fixed examples

The [calculation](https://github.com/adambetka2/solved-conjectures/blob/fcdbcdca1660c17cc9eb6f1bb534a7588c537b8b/conjectures/partial/conway-99-graph/experiments/wedge_differences.py) works over the fields of orders 1000003 and 65539. It uses the [eight published graphs](observation_budget.md#test-on-eight-graphs) with 243 vertices and the $3\times3$ rook graph G0. It splits the matrices by the free translations already used for [projected columns](period_pencil.md). Only linear algebra on these specified graphs is involved. Both primes gave the same table.

Write $C$ for the equal-diagonal commuting space including the constant on nonedges and $M$ for the opposite-diagonal mixed space. Write $H=C\cap\ker W_+$. On $H$, $d$ is the rank of the three differences comparing the four values at every row with the first, $e$ the rank of the edge values of $AX$, and $j$ the rank of their differences within triangles.

| Graph | $\dim\ker W_+$ | $\dim\ker W_-$ | $\dim H$ | $\dim(M\cap\ker W_-)$ | $d$ | $e$ | $j$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| G0 | 5 | 0 | 1 | 0 | 0 | 1 | 0 |
| G1 | 7425 | 0 | 55 | 0 | 0 | 11 | 0 |
| G2 | 2046 | 540 | 2 | 0 | 0 | 2 | 0 |
| G3 | 3708 | 75 | 7 | 0 | 0 | 4 | 0 |
| G4 | 5362 | 240 | 21 | 1 | 6 | 14 | 0 |
| G5 | 4238 | 86 | 7 | 1 | 4 | 6 | 0 |
| G6 | 2941 | 30 | 1 | 0 | 0 | 1 | 0 |
| G7 | 2895 | 42 | 1 | 0 | 0 | 1 | 0 |
| G8 | 3542 | 87 | 2 | 0 | 0 | 2 | 0 |

An induced grid splits off a component. A corner of any of its nine squares uses two full triangles of the grid, so the four squares of that row stay in it. The resulting block of $W_+$ is a tensor product of directed incidence matrices of two triangles, up to row signs and permutations. Thus it has rank four. Switching to opposite signs changes the block to a tensor product of unsigned incidence matrices up to row and column signs, giving rank nine. These statements about a grid use that each pair of nonadjacent vertices has only two common neighbors.

In G6 and G7 the mixed differences detect every centered commuting weight, hence all the [periods missed by grid and symmetry tests](period_sources.md). In G4 and G5 the condition $W_+X=0$ does not force the four values to coincide, and $W_-$ fails to be injective on the mixed space in these two finite fields. In all nine examples $j=0$. Thus the centered part of $H$ satisfies the [closed period equations](rational_surfaces.md) in both fields. No general implication to that effect was found. Even if it holds, the rank of $W_+$ on periods would still have to be bounded.

```sh
cd conjectures/partial/conway-99-graph/experiments
for q in 1000003 65539; do
  uv run --no-project --with python-flint --with numpy --with scipy python -B wedge_differences.py --prime "$q" 0 1 2 3 4 5 6 7 8
done
```

## Sums across the same triangles

Replace the four signs by pluses. This gives
$J_\pm X=(B^t X B)_{TU}$ for intersecting distinct triangles $T,U$, with $B$ their vertex incidence matrix. The subscript still distinguishes the equal and opposite signs on diagonals. Repeating the command above with `--sums` gives the following dimensions at both primes.

| Graph | $\dim\ker J_+$ | $\dim\ker J_-$ | $\dim(C\cap\ker J_+)$ | $\dim(M\cap\ker J_-)$ |
| --- | ---: | ---: | ---: | ---: |
| G0 | 0 | 5 | 0 | 4 |
| G1 | 0 | 7425 | 0 | 880 |
| G2 | 1 | 2805 | 0 | 110 |
| G3 | 38 | 4078 | 0 | 80 |
| G4 | 240 | 5325 | 0 | 84 |
| G5 | 78 | 4343 | 0 | 4 |
| G6 | 30 | 3349 | 0 | 1 |
| G7 | 42 | 3347 | 0 | 0 |
| G8 | 39 | 3688 | 0 | 1 |

If $J_+X=0$, fix $T=xaa'$ and sum over all $U$ through $x$. This gives $(XA)_{ax}+(XA)_{a'x}=0$. On $C$ the matrix $XA$ is symmetric. Applying the same argument at the other two vertices gives three equations in the three edge values of $XA$, forcing all three to vanish in characteristic different from two. Thus a possible kernel must also satisfy the quiet equations. For $J_-$ the edge matrix is skew on $M$, and the three equations allow a circulation on each triangle. None of these calculations establishes an upper bound on the rank of the image at 99 vertices.
