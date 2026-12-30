# What carries the periods

## Question on 30 December 2026

Keep the [locked statement](../../lean/Conway99/MathlibStatement.lean) unchanged. For every graph with parameters $99,14,1,2$ let $m$ be the dimension of the [square space](square_correspondence.md), $k$ that of the edge kernel and $p$ that of the [period space](balanced_periods.md), so $m+k=298+p$. The best ceiling in Lean is $m\le723$, from two moments of a trace. The [forecast for that order](moment_limits.md) stops near 670. The request was a method of a different kind that can reach the region of 450, with a proof that it can reach it.

**The reach is proved in Lean. The inequality it rests on is not.** No unconditional bound on $m$ below 723 follows from this note.

## The road

Count two things in the graph: the number $g$ of induced $3\times3$ rook grids and the number $P$ of prisms, that is, unordered pairs of disjoint triangles joined by a perfect matching. The proposed inequality is

$$
p\le g,\qquad\text{or in the weaker form}\qquad 6p\le P .
$$

It bounds a dimension by a count of subgraphs. It uses no trace, no spectrum and no moments. The first form is the [period target](period_grids.md) already recorded for graphs without symmetry. The second form is new here.

## Verified statements

[PeriodReach](../../lean/Conway99/PeriodReach.lean), for every graph with `G.IsSRGWith 99 14 1 2`:

| Theorem | Hypothesis | Conclusion |
| --- | --- | --- |
| `six_prisms` | none | $6g\le P$ |
| `grid_limit` | none | $g\le126$ |
| `prism_reach` | $6p\le P$ | $m+k\le439$ |
| `grid_reach` | $p\le g$ | $m+k\le424$ |
| `grid_reach_exact` | $p\le g$ | $m+k$ is $297+g$ or $298+g$ |

The last three are conditional. The number 439 comes from [$P\le849$](grid_trade.md). The numbers 424 and 126 come from $27P+36g\le24948$ and $6g\le P$. By `six_prisms` the first form of the inequality implies the second. The parameters 99 and 14 enter through these counts, so the [barrier for local rules](moment_limits.md#a-barrier-for-local-rules) at 528 does not apply.

A first unconditional step in this direction was already in Lean. [`quiet_square_bound`](../../lean/Conway99/QuietPeriods.lean) gives $m+k\le528+q$, where $q$ is the dimension of the periods $X$ with $AX=0$ on all edges.

## Evidence

The periods were counted over the primes stated in the program, the subgraphs exactly. These are computations outside Lean.

| Graph | $p$ | $g$ | $P/6$ | $p/g$ | Rank of $A-4$ modulo 3 |
| --- | ---: | ---: | ---: | ---: | ---: |
| rook | 0 | 1 | 1 | 0 | |
| G1 | 1484 | 1485 | 1485 | 1.00 | 67 |
| G2 | 378 | 405 | 405 | 0.93 | 86 |
| G4 | 613 | 837 | 945 | 0.73 | 81 |
| G3 | 424 | 621 | 693 | 0.68 | 90 |
| G5 | 380 | 675 | 756 | 0.56 | 84 |
| G8 | 171 | 513 | 639 | 0.33 | 90 |
| G6 | 148 | 459 | 540 | 0.32 | 94 |
| G7 | 94 | 459 | 531 | 0.20 | 95 |

* In all nine graphs $p<g$. G2 is the most telling case. It has the fewest prisms and grids of the eight large graphs, and the inequality holds there with 7 percent to spare.
* The [earlier table of sources](period_sources.md#where-periods-come-from-in-the-eight-graphs) shows that sums over grids and traces against automorphisms account for almost all of $p+1$. In the seven graphs of that table at most 17 dimensions are left over.
* In the rook graph and G1 the value of $p+1$ equals $g$ exactly.

**Limits of the evidence.** Nine graphs were tested, and all of the large ones are related and symmetric. An automorphism can carry a period without any grid, so $p\le g$ cannot be expected for symmetric graphs in general. A graph with 99 vertices has at most two automorphisms by part 20 of [PROOF.md](../../PROOF.md), and the second would be an involution. No graph with few prisms is known, so the inequality has not been tested where $P$ is small.

## What was tried for a proof

* **Square by square.** In G3 to G8 a square that lies in no prism carries on average between 66 and 82 percent of what a square in two prisms carries. In G7 the averages are 0.0061 and 0.0089. So the inequality is not a sum of local inequalities at single squares.
* **Homology modulo the difference of the eigenvalues.** Modulo $r-s$, which is 7 here and 9 with prime 3 for the large graphs, $N=A-r$ satisfies $N^2=2J$. On vectors with sum zero it is a differential. Commuting matrices are chain maps and edge shifts are homotopic to zero. The last column shows that high rank goes with few periods. The simplest form of the idea is false. In G7 the periods fixed by a translation of order 3 have dimension 50, and only 6 of these dimensions are visible on homology. In G6 and G8 the numbers are 62 of 132 and 58 of 89. For G7 the edge shifts also miss 151 dimensions of null-homotopic maps over the field with three elements.
* **One eigenspace.** In G1, G3, G4 and G7 no nonzero matrix of this kind lives on a single eigenspace of $A$, so a period is determined by either of its two blocks. In G4 the largest eigenvalue of the corresponding compression is 0.9968, so a short local proof is not to be expected.
* **Readings outside triangles.** See [missed periods](missed_periods.md). They restate the bound.

## The step that is open

Every period of a graph with 99 vertices should come from a grid. In positive form: a matrix that commutes with $A$, vanishes on the diagonal and on edges, takes equal values on the two diagonals of every square and has sum zero over every grid should be an edge shift. For a graph without grids this says $p=0$. The known graphs cannot test that case.

## Checks

`lake build +Conway99.PeriodReach` compiled the file. The five theorems use only `propext`, `Classical.choice` and `Quot.sound`. A `leanexport` replay with `leanchecker-paranoid --from-export` accepted them. A reader who had not seen the proofs translated the statements back and found that they match this note. The same reader pointed out that by $m+k=298+p$ each hypothesis is itself an upper bound for $m+k$, so the conditional theorems show where the inequality leads and give no evidence for it.

```sh
cd conjectures/partial/conway-99-graph/experiments
uv run --no-project --with python-flint --with numpy --with scipy python -B period_carriers.py 1 2 3 4 5 6 7 8
```

G2 takes several minutes because its symmetry group is small. No search of prior work was made for the inequality $6p\le P$.
