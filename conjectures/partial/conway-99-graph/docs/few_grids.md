# Graphs with few grids

## Question on 30 December 2026

Keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) and the [locked statement](../lean/Conway99/MathlibStatement.lean) unchanged. Let $m$ be the dimension of the [square space](archive/square_correspondence.md) of a graph with Mathlib parameters $99,14,1,2$, let $g$ be the number of its induced $3\times3$ grids, $p$ the dimension of its [period space](archive/balanced_periods.md) and $k$ the dimension of its edge kernel. The [note on columns](archive/column_extension.md) left one case of $m\ge320$ open, the graphs with $g\le31$.

**The case is not settled.** Since $m=298+p-k$, it needs $p\ge22+k$. For a graph without grids no source of periods is known that must occur, and the bound there is $m\ge290$. Two partial results are proved in Lean.

* Every grid gives a period, with an exception only when $g\equiv3\pmod4$. The bound rises by one for all other $g$, and $m\ge320$ now covers 31 grids if the number of pairs of grids sharing a line is even.
* Grids are one kind of a larger class of vertex sets that give linear conditions on periods. The class has six possible sizes. No theorem says that a set other than a grid occurs.

**Update.** Later the same day [`edge_eight`](../lean/Conway99/EdgeEight.lean) lowered $k\le9$ to $k\le8$. The [argument](dense_sets.md) settles $m\ge320$ for every graph with at least 30 grids by `grid_square_eight`. The case is now $g\le29$. The theorems below still use $k\le9$.

The arguments of this note use no moments and nothing about surfaces. The numbers 288, 289 and 290 in its theorems also contain the bound $k\le9$ from [EdgeNine](../lean/Conway99/EdgeNine.lean), which was proved with moments.

## The period lost by grids

[`grid_period`](../lean/Conway99/GridPeriods.lean) gives $g\le p+1$. The [note on grid tests](archive/grid_tests.md) recorded that its witnesses cannot remove the loss of one for eleven grids that pairwise share at most a vertex. The next theorem says when the loss can occur at all. Let $e$ be the number of unordered pairs of grids that share a line.

**Theorem.** If $p<g$ then $g\equiv3+4e\pmod8$. In particular $p\ge g$ whenever $g\not\equiv3\pmod4$.

*Proof.* If $p<g$, some nonzero rational combination $\sum c_SJ_S$ of the grid matrices $J_S=\mathbf1_S\mathbf1_S^t$ lies in the span of the tests that every graph has. Pair it with the [witness](../lean/Conway99/GridTests.lean) of each grid $T$. Two grids share no vertex, one vertex or a line, and the pairing gives
$$
33\,c_T+22\sum_{S\text{ shares a line with }T}c_S=3C,\qquad C=\sum_Sc_S .
$$
The matrix of this system has integer entries, so it also has an integer solution with some $c_S$ odd. Modulo 2 every $c_S$ has the parity of $C$. So all $c_S$ and $C$ are odd. Let $d_T$ be the number of grids sharing a line with $T$, so that $\sum d_T=2e$.

* Modulo 4 the equation gives $c_T\equiv3C+2d_T$. Since $\sum d_T^2$ is even, it follows that $\sum_Td_Tc_T\equiv2e\pmod4$.
* Modulo 8 the equation is $c_T+6\sum c_S\equiv3C$. The sum over $T$ is $C+6\sum_Sd_Sc_S\equiv3gC$, hence $C+4e\equiv3gC$. Multiplying by $3C$ and using $C^2\equiv1$ gives $g\equiv3+4e$. $\square$

| Theorem in [GridResidue](../lean/Conway99/GridResidue.lean) | Hypothesis | Conclusion |
| --- | --- | --- |
| `grid_residue` | $p<g$ | $g\equiv3+4e\pmod8$ |
| `grid_full` | $g\not\equiv3\pmod4$ | $g\le p$ |
| `grid_gain` | $g\not\equiv3\pmod4$ | $m\ge289+g$ |
| `grid_any` | $g\ge1$ | $m\ge290$ |
| `grid_thirty_one` | $g=31$ and $e$ even | $m\ge320$ |
| `grid_remaining` | none | $m\ge320$, or $g\le30$, or $g=31$ and $e$ is odd |
| `grid_exact` | $p\le g$ and $g\not\equiv3\pmod4$ | $m=298+g-k$ |
| `grid_required` | $p\le g$ and $m\ge320$ | $g\ge22+k$ |

The Lean files count ordered pairs, so `lineSharing` equals $2e$.

The last two rows assume the [period target](archive/period_grids.md) $p\le g$, which is open. Under it the lower and upper bounds for $m$ meet at $298+g-k$ for every $g\not\equiv3\pmod4$, and **no graph with at most 21 grids has $m\ge320$**. So a proof of $m\ge320$ for all graphs would, together with the target, exclude every graph with at most 21 grids.

Dependent systems do occur for abstract patterns of shared lines. In 60000 random patterns with at most 12 members the only cases were $g\equiv3$ with $e$ even and $g\equiv7$ with $e$ odd modulo 8, as the theorem predicts. Whether such a pattern of grids occurs in a graph is not known.

## Tight sets

Call a set $S$ of vertices *tight* if every vertex of $S$ has $a$ neighbors in $S$, every other vertex has $b$ neighbors in $S$, and $S$ contains the third vertex of every triangle on an edge inside $S$. A grid is tight with $a=4$, $b=1$.

**Theorem.** For a tight set $S$ the sum of the entries of $X$ over $S\times S$ is zero for every edge shift $X$. So these sums are linear functions on the space $C$ of matrices that contains the periods, taken modulo edge shifts.

*Proof.* Let $L(X)=AX+XA+X$. Then $L(J_S)=(2a-2b+1)J_S+b(\mathbf1_S\mathbf1^t+\mathbf1\mathbf1_S^t)$. An edge shift is $L(B)$ for an edge weight $B$ with sum zero at every vertex and on every triangle. The sum over $S$ of $L(B)$ is the pairing of $L(J_S)$ with $B$. Its second part vanishes by the vertex sums. The first is a multiple of the sum of $B$ over the edges inside $S$, which are the edges of a set of triangles. $\square$

| Theorem in [TightSets](../lean/Conway99/TightSets.lean) | Content |
| --- | --- |
| `tight_sum_shift` | The theorem above |
| `grid_tight` | Every grid is tight. |
| `tight_types` | A tight set other than the empty set and the whole vertex set has one of the sizes in the next table. |
| `tight_periods` | If the sums over a family of tight sets have rank $r$ on $C$, then $r\le p+1$. |
| `tight_lower`, `tight_enough` | Then $m\ge288+r$, and $r\ge32$ gives $m\ge320$. |

| Size | Neighbors inside | Neighbors from outside | Description |
| ---: | ---: | ---: | --- |
| 9 | 4 | 1 | A grid |
| 22 | 0 | 4 | An independent set of the largest size allowed by the ratio bound |
| 27 | 6 | 3 | Three triangles through each vertex |
| 33 | 2 | 6 | Eleven disjoint triangles |
| 45 | 8 | 5 | Four triangles through each vertex |
| 63 | 10 | 7 | Five triangles through each vertex |

**What is not proved.** None of these sets is known to occur. The rank hypothesis of `tight_enough` is an assumption. The whole vertex set is tight and accounts for one dimension, so with at most 30 grids the hypothesis needs at least one of the other five types.

## Tests on known graphs

The [graphs with 243 vertices](archive/observation_budget.md#test-on-eight-graphs-with-243-vertices) have tight sets for the eigenvalues $4$ and $-5$. The script below finds those invariant under chosen groups of translations. All ranks are floating-point computations outside Lean. The second column is $p+1$.

| Graph | $p+1$ | Grid sums | Grids and symmetries | Grids and tight sets found |
| --- | ---: | ---: | ---: | ---: |
| G7 | 95 | 90 | 93 | **95** |
| G8 | 172 | 168 | 172 | **172** |
| G6 | 149 | 142 | 143 | 145 |
| G4 | 614 | 516 | 606 | 594 |
| G5 | 381 | 253 | 369 | 321 |

* In G7 grids and tight sets account for every period. Before, two dimensions had [no known source](archive/period_sources.md#where-periods-come-from-in-the-eight-graphs).
* In G4, G5 and G6 the tight sets found do not suffice. Only invariant sets were searched, so this does not show that tight sets fail there. G1 and G2 were not run, and G3 did not finish within three minutes.
* These graphs have at least 405 grids. They do not test the case of few grids.

**A graph without grids.** The Gewirtz graph has parameters $56,10,0,2$, so it has no triangles and no grids. The analogous spaces have $m=225$ against $71$ from the dimension count, so $p=154$. Its 42 independent sets of size 16 are tight and their sums have rank 21. The traces against its automorphisms already detect all 154 dimensions and the constant. So periods can occur without grids, but in this example symmetry explains them. A graph with 99 vertices has at most two automorphisms by part 20 of [PROOF.md](../PROOF.md).

## The step that fails

For $g\le30$ one needs periods that no grid provides. Tight sets are the only further source found here that does not need symmetry, and nothing forces one to exist. No count known here contradicts $p=k=0$. So the open case asks for one of two things.

* A reason why a graph with few grids contains many other tight sets.
* A proof that a graph with few grids does not exist.

The other term in $m=298+p-k$ cannot replace this. Even $k=0$ gives only $m\ge298$ without grids. Together with the first theorem it would give $m\ge320$ for every graph with at least 22 grids.

### How far each case is from 320

By `grid_residue` and $m=298+p-k$, the bound $m\ge320$ follows from $k\le g-22$, or from $k\le g-23$ in the exceptional case $g\equiv3+4e\pmod8$. The known bound is [$k\le8$](dense_sets.md).

| Grids | Sufficient bound on $k$ |
| ---: | --- |
| 31 with $e$ odd, or 30 | $k\le8$, proved |
| 29 | $k\le7$ |
| 28 | $k\le6$ |
| 22 | $k=0$ |
| 21 or fewer | No bound on $k$ suffices. Periods from another source are needed. |

### Routes tried on paper without success

* **Another witness for the exceptional case.** A dependence among the grids means that some edge weight $\zeta$ has prescribed sums at every vertex, on every triangle and on every square. For a single grid these prescriptions determine the sums of $\zeta$ over its edges at each vertex, over the edges leaving it, and over the edges between any two of its nine outer classes. All these sums are consistent with the equation used above, so they give no contradiction.
* **Periods from pairs of grids.** The matrices $\mathbf1_S\mathbf1_T^t+\mathbf1_T\mathbf1_S^t$ for two grids commute with $A$ after centering. For disjoint $S,T$ the nine edges between them form a perfect matching. Its sum does not vanish on edge weights in general, and the matrix is not equal on the two diagonals of every square.
* **The edge kernel near a grid.** A member of the edge kernel restricted to a grid is a $3\times3$ array with zero row and column sums, taken with opposite signs on rows and columns. This leaves four free dimensions on each grid, and the sums between grids are zero automatically. No bound on $k$ follows.

The proofs of $k\le9$ and $k\le8$ use moments, a method this project otherwise set aside. The second adds a [count of small configurations](dense_sets.md). No argument without moments that reaches $k\le9$ is known here. A trace-free restriction on a single edge weight is in [zero rows](kernel_rows.md). It does not change this table.

## Verification

```sh
lake build +Conway99.TightSets
cd conjectures/partial/conway-99-graph/experiments
export OMP_NUM_THREADS=2
uv run --no-project --with numpy --with scipy python -B tight_sets.py residues
uv run --no-project --with numpy --with scipy --with igraph python -B tight_sets.py gewirtz
printf '%s\n' 6 7 8 | xargs -P 3 -n 1 uv run --no-project --with numpy --with scipy python -B tight_sets.py
printf '%s\n' 4 5 | xargs -P 2 -n 1 uv run --no-project --with numpy --with scipy python -B tight_sets.py --order 27 --count 40
```

The fourteen theorems in the tables, with `residue_rule`, `grid_dependence`, `tight_sizes` and `set_sums_apply`, use only `propext`, `Classical.choice` and `Quot.sound`. Their exports passed `leanchecker-paranoid --from-export`. A reader who had not seen the proofs translated the statements and definitions and found no mismatch. The reader stressed that `grid_exact` and `grid_required` depend on the open inequality $p\le g$, that the content of `tight_enough` sits in its rank hypothesis, and that `tight_types` lists possibilities without asserting that any occurs. The bound $b\le7$ behind that table was the reader's suggestion. Both modules are built through the `Conway99.+` glob and are not yet listed in [Conway99.lean](../lean/Conway99.lean) or [Audit.lean](../lean/Conway99/Audit.lean), which other work was editing. No search of prior work was made for these statements, so priority is unchecked.
