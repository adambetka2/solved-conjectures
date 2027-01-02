# Observation budget

## Question on 30 December 2026

Keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) and the [locked statement](../../lean/Conway99/MathlibStatement.lean) unchanged. The [research handoff](column_cycles.md#research-handoff-29-december) proposes three ways to finish. Bound the classes that survive when two adjacent columns vanish, do the same for the three columns of a triangle, or [exclude primitive blocks of low rank](primitive_rank.md). A fourth proposal is to reconstruct a matrix from a few columns with relative error below one. The question was whether any of them can be completed on paper.

**None was completed, and existence remains open.** The first three premises each imply $k\ge p+11$ for the two dimensions below, while $k\le10$ is proved. The fourth fails on at least 11 dimensions for every linear reconstruction from two adjacent columns. This is a statement about these routes. It is no evidence for or against a graph.

## The budget

Let $G$ be any graph with Mathlib parameters $99,14,1,2$. Write $M$ for the [square space](square_correspondence.md), $m=\dim M$, $R\subseteq M$ for the 231-dimensional space of triangle rotations, $k$ for the dimension of the edge kernel and $p$ for that of the [period space](balanced_periods.md). An observation is any rational linear map $\rho$ on matrices, with values in any vector space. Put
```math
q_\rho=\dim\frac{(M\cap\ker\rho)+R}{R},\qquad
\ell_\rho=\mathop{\mathrm{rank}}(\rho|_M)-\mathop{\mathrm{rank}}(\rho|_R).
```
Thus $q_\rho$ counts the classes that $\rho$ cannot see, and $\ell_\rho$ is the loss.

**Theorem.** For every observation $\rho$,
```math
q_\rho+\ell_\rho=m-231=67+p-k\ge57 .
```
In particular $q_\rho+\ell_\rho\le56$ holds if and only if $k\ge p+11$.

*Proof.* Since $R\subseteq M$, the kernel of $M\cap\ker\rho\to M/R$ is $R\cap\ker\rho$. Hence
```math
q_\rho=\dim(M\cap\ker\rho)-\dim(R\cap\ker\rho)
=(m-\mathop{\mathrm{rank}}\rho|_M)-(231-\mathop{\mathrm{rank}}\rho|_R).
```
This is the first equality. The second is the exact identity $m+k=298+p$ of [`period_rank`](../../lean/Conway99/BalancedPeriods.lean). The inequality uses $p\ge0$ and $k\le10$ from [`edge_ten`](../../lean/Conway99/EdgeGap.lean). $\square$

The sum does not depend on $\rho$. Reading more columns moves dimensions from $q_\rho$ to $\ell_\rho$ and leaves the total unchanged.

## What each route requires

* **Two columns.** The verified loss at an edge is at most 46. If $q_{xy}\le10$ at one edge then $67+p-k\le56$, so $k\ge p+11$.
* **Three columns.** For the columns of a triangle $T$ the handoff asks for $c_T+\dim Q_T\le56$. The left side is $m-231$ for every $T$. The cycle estimate for $c_T$ can redistribute the two terms but cannot change their sum.
* **Low rank.** A space of $44$ by $54$ complex matrices whose nonzero elements all have rank above 40 has dimension at most $4\cdot14=56$. The primitive pencil has dimension $m-231$. Excluding ranks up to 40 therefore gives $k\ge p+11$ again.
* **Reconstruction.** Let $N$ be the matrices in $M$ whose columns at $x$ and $y$ vanish. For every linear map $T$ from two columns to matrices and every $Y\in N$, the error $Y-T(\text{columns of }Y)$ is $Y$ itself. The relative error is one on a space with at least 11 dimensions modulo $R$. Allowing three exceptional dimensions does not help.

The common conclusion asks for at least eleven independent symmetric edge weights with sum zero on every triangle and every square. Propagating zeros through $Y$ does not produce such weights. The equations defining $M$ have dependencies given by $L(Z)+\mathbb QJ$, a space of dimension $793-k$, and these keep the solution space at dimension at least $298-k$ however the equations are combined.

These implications are not a reduction. Each premise is false for every graph with these parameters by the results already in the library. The statement that every such graph has an edge with $q_{xy}\le10$ is equivalent to nonexistence.

<a name="test-on-eight-graphs"></a>

## Test on eight graphs with 243 vertices

An argument for vanishing that uses only one triangle on each edge and two common neighbours for each nonadjacent pair would also apply to graphs with parameters $(243,22,1,2)$. [Djematene, *Eight strongly regular graphs with parameters (243,22,1,2)*](https://zenodo.org/records/25077279) (preprint of 11 December 2026, CC BY 4.0) gives formulas for eight of them. [sister_graphs.py](../../experiments/sister_graphs.py) rebuilds them and checks $A^2=20I-A+2J$. The numbers of grids agree with the paper for all eight. The orders of the automorphism groups of G3 to G8 were recomputed and agree. Those of G1 and G2 were not recomputed.

The next table samples six triangles in each graph. The dimensions are floating-point ranks outside Lean. In the last column $k$ and the ranks of rotations are computed modulo the prime 1000003. This gives a lower bound for $\dim Q_T$ at some triangle, using $m+k\ge1156$ and the ranks $219,199,179$ available to three successive columns.

| Graph | Grids | $m$ | $k$ | $p$ | $\dim Q_{xy}$ | $\dim Q_T$ | Modular bound for $\dim Q_T$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| G1, Berlekamp, van Lint and Seidel | 1485 | 2640 | 0 | 1484 | 1652 | 1608 | 113 |
| G2 | 405 | 1534 | 0 | 378 | 595 to 606 | 569 to 574 | 212 |
| G3 | 621 | 1580 | 0 | 424 | 633 to 640 | 601 to 614 | 195 |
| G4 | 837 | 1769 | 0 | 613 | 801 to 808 | 765 to 776 | 167 |
| G5 | 675 | 1536 | 0 | 380 | 586 | 560 | 179 |
| G6 | 459 | 1304 | 0 | 148 | 374 to 377 | 341 to 352 | 208 |
| G7 | 459 | 1250 | 0 | 94 | 321 to 323 | 296 to 303 | 209 |
| G8 | 513 | 1327 | 0 | 171 | 391 to 396 | 368 to 372 | 209 |

Vanishing on a whole triangle leaves hundreds of classes in each graph. A proof of rigidity must use the number 99 or some property that fails in all eight.

## Consequence for periods and grids

The same graphs test the [period target](period_grids.md), which was compared earlier with G1 and the rook graph only. These are floating-point ranks as well. In G3 to G8 the squared singular values counted as zero and as nonzero are separated by more than nine orders of magnitude. An exact certificate has not been produced.

* The equality $p=g-1$ for the number $g$ of grids holds in those two graphs and fails in G2 to G8.
* The hypothesis `GridsDetect` says that a matrix in the dual space with all grid sums zero is an edge shift. It holds in G1 and fails in G2 to G8. The undetected dimensions are 82, 38, 98, 128, 7, 5 and 4 in that order.
* The first approach in that note needs the same implication modulo $J-I-A$. Every grid sum of $J-I-A$ is 36, so on these ranks the lemma does not follow from the local rules.
* Symmetry does not explain all of it. After adding the traces against every automorphism, 17, 8, 12, 6, 2 and 0 dimensions remain undetected in G3 to G8. This was not run for G2.
* The inequality $p\le g$ holds in all eight graphs. The target survives as an inequality.

At 99 vertices [`grid_period`](../../lean/Conway99/GridPeriods.lean) gives $g\le p+1$. This fails in G2 to G8. Its proof uses that each vertex outside a grid has exactly one neighbour in it, which holds because $9\cdot10=99-9$. This is one place where the parameters 99 and 243 give different answers in these spaces.

## What remains

Two statements would sharpen the picture without deciding existence.

* Prove $k=0$. It holds in the eight graphs above and fails in the rook graph, where $k=4$. It would give $m=298+p$.
* Prove $p\le g$, for which the mechanism proposed so far fails on these graphs.

A contradiction needs a fact that is not a linear consequence of the equations for $M$. No such fact was found here.

## Verification

Run `lake build +Conway99.ObservationBudget` from the repository root. The statements are in [ObservationBudget](../../lean/Conway99/ObservationBudget.lean).

| Statement | Content |
| --- | --- |
| `observation_identity` | $q_\rho+231+\mathop{\mathrm{rank}}\rho\vert_M=m+\mathop{\mathrm{rank}}\rho\vert_R$ |
| `observation_budget` | $q_\rho+\mathop{\mathrm{rank}}\rho\vert_M+k=67+p+\mathop{\mathrm{rank}}\rho\vert_R$ |
| `observation_floor` | $57+\mathop{\mathrm{rank}}\rho\vert_R\le q_\rho+\mathop{\mathrm{rank}}\rho\vert_M$ |
| `observation_threshold` | The threshold 56 is equivalent to $k\ge p+11$. |
| `pair_threshold` | $q_{xy}\le10$ at an edge implies $k\ge p+11$. |
| `rank_threshold` | If every nonzero element of one primitive pencil has rank above 40 then $k\ge p+11$. |
| `reconstruction_failure` | One subspace with at least 11 classes on which every reconstruction from two adjacent columns has error equal to its input |
| `rigidity_iff_nonexistence` | $q_{xy}\le10$ at some edge of every graph is equivalent to nonexistence. |

All eight use only `propext`, `Classical.choice` and `Quot.sound`. Their joint export passed `leanchecker-paranoid --from-export`. A reader who had not seen the proofs translated the statements and found that they match. The reader noted that `reconstruction_failure` could name the subspace before the reconstruction, and it was changed to that stronger order afterwards. The three-column case is `observation_threshold` applied to `readColumns`.

The table is reproduced by

```sh
cd conway-99/experiments
uv run --no-project --with numpy --with scipy python sister_graphs.py 7 dimensions
uv run --no-project --with numpy --with scipy python sister_graphs.py 7 certificate
uv run --no-project --with numpy --with scipy --with igraph python sister_graphs.py 7 periods --automorphisms
```

with 7 replaced by the number of the graph. G2 takes several minutes. No search of prior work was made for the budget identity, so priority is unchecked.
