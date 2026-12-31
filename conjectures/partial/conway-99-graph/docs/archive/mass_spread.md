# Spreading of mass

## Target on 30 December 2026

Keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) and the [locked statement](../../lean/Conway99/MathlibStatement.lean) unchanged. For every graph with Mathlib parameters $99,14,1,2$ lower the ceiling on the dimension $m$ of the [square space](square_correspondence.md) from 723 to 550 without global traces or moments.

**It was not reached. The proved interval is still $289\le m\le723$.** This note gives a method whose measured strength on the known graphs is enough for 550. The estimate it needs at 99 vertices is not proved.

## The method

A member $X$ of the square space satisfies $AX+XA+X=0$. A large entry $X_{ij}$ therefore forces other entries to be large. If every member has to spread its mass, there cannot be many independent members.

| Statement in [MassSpread](../../lean/Conway99/MassSpread.lean) | Hypothesis | Conclusion |
| --- | --- | --- |
| `spread_dimension` | $M\subseteq\mathbb Q^n$, $c_i\ge0$, and $f_i^2\le c_i\sum_jf_j^2$ for all $f\in M$ and all $i$ | $\dim M\le\sum_ic_i$ |
| `spread_shares` | $X_{ij}^2\le c_{ij}\sum_{x,y}X_{xy}^2$ for all $X$ in the square space and all distinct nonadjacent $i,j$, with $c\ge0$ | $m\le\sum c_{ij}$ over ordered nonadjacent pairs |
| `spread_ceiling` | The same with one constant $c$, for the parameters $99,14,1,2$ | $m\le8316\,c$ |
| `spread_threshold` | $378X_{ij}^2\le25\sum_{x,y}X_{xy}^2$, for the same parameters | $m\le550$ |

The first is unconditional. The other three are conditional on the displayed inequality. Sums run over ordered pairs. The principle is known in geometric analysis, where a bound for the largest value of a solution bounds the number of independent solutions. No source was checked for it here.

Every square has four ordered entries. Call $4c$ the *share* of a square, the largest part of its mass that a solution can put on it. Then $m$ is at most 2079 times the average share, and 550 needs an average share of at most $0.2645$. The present bound 723 corresponds to $0.3478$.

**Relation to traces.** The best constants are the diagonal entries of the projection onto the square space, and these add up to $m$. So the last step is an average over the graph, as in the [earlier tests](ring_patterns.md). The difference is in how a share is bounded. Here the equations near one triangle are solved exactly, while the earlier tests use a few global weights. The [limits proved for those tests](../rank_barrier.md) do not cover this.

## Measurements

[mass_spread.py](https://github.com/adambetka2/solved-conjectures/blob/fcdbcdca1660c17cc9eb6f1bb534a7588c537b8b/conjectures/partial/conway-99-graph/experiments/mass_spread.py) keeps only the equations in chosen rows of $AX+XA+X=0$ and computes the best share that they imply. Dropping equations can only raise the share, so each value is an upper bound for its graph, up to floating point. The graphs are [eight with parameters](observation_budget.md#test-on-eight-graphs-with-243-vertices) $243,22,1,2$. One region was sampled in each case.

| Rows used | G7 share | G7 bound on $m$ | G1 share | G1 bound on $m$ |
| --- | ---: | ---: | ---: | ---: |
| one vertex | 0.535 | 7154 | 0.536 | 7164 |
| closed neighborhood of a vertex | 0.337 | 4501 | 0.339 | 4533 |
| closed neighborhoods of an edge | 0.290 | 3874 | 0.303 | 4054 |
| closed neighborhoods of a triangle | 0.221 | 2952 | 0.239 | 3187 |
| true dimension | 0.094 | 1250 | 0.198 | 2640 |

For comparison, the best trace test in [the dual ceiling](dual_ceiling.md#the-mixed-side) gives 4427 in G7 and 4490 in G1. In G2, G3, G4, G5, G6 and G8 the triangle share lies between 0.217 and 0.226. It hardly depends on the graph, although the true dimensions range from 1250 to 2640.

## What to expect at 99 vertices

The [best earlier test](dual_ceiling.md#the-mixed-side) was evaluated both on the known graphs and at 99 vertices. Its share is 2 to 5 percent larger at 99 vertices. Applying the same factor to the measured shares gives the following.

| Region | Forecast for $m$ at 99 vertices |
| --- | ---: |
| closed neighborhood of a vertex | 714 to 741 |
| closed neighborhoods of an edge | 615 to 663 |
| closed neighborhoods of a triangle | 460 to 521 |

**These are forecasts and not bounds.** No graph with 99 vertices is available for a test. One vertex would not improve 723. An edge would, and a triangle would give 550.

G1 shows how far any such argument can go. A bound that uses only the common local rules allows a share of $0.198$, which corresponds to 411 at 99 vertices.

## What is missing

One has to bound the average share on the 36 squares at a triangle by $0.2645$ in every graph with the parameters. The rows in question are the 39 vertices in the closed neighborhoods of the triangle.

Combining equations repeatedly is too slow. After $r$ rounds of the same combination on all squares the shares are as follows.

| Rounds | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| G7, triangle rows | 0.480 | 0.370 | 0.321 | 0.301 | 0.289 | 0.270 | 0.262 | 0.256 |
| G1, triangle rows | 0.485 | 0.379 | 0.334 | 0.314 | 0.303 | 0.286 | 0.275 | 0.270 |

Seven rounds would need counts of long chains of squares. With all rows in place of the triangle rows this would be the trace method again. So the equations have to be solved exactly.

## An attempt at the proof

**The estimate was not proved.** Two ways were tried on 30 December.

* **Equations everywhere, signs only nearby.** The projection onto the mixed matrices has entries that depend only on adjacency, so the equations can be solved exactly over the whole graph. One then uses the rule of opposite signs only on the squares meeting the closed neighborhood of a vertex. This gives a share of 0.348 in G7 and 0.352 in G1, worse than 0.337 and 0.339 above. With the rule only on squares at the vertex itself, where all entries are known, it gives about 0.53.
* **One vertex exactly.** By the forecast this gives no improvement at 99 vertices, so it was not carried out.

An edge or a triangle involves chains of three squares and more. The number of such chains is not determined by the known counts. The same obstacle is described in [what trace bounds can reach](moment_limits.md#the-step-that-fails), where a third moment is forecast to give 627 to 640. That is close to the forecast for an edge. **So the missing statement appears to be the same in both methods**, an upper bound for the number of closed rings of three squares. This comparison is numerical.

A method with no traces at all is [`single_block_bound`](../../lean/Conway99/BlockTests.lean), described in [tests on one eigenspace](../block_tests.md). It gives $m\le594+z$, where $z$ is the dimension of the symmetric matrices $X$ with $XA=3X$ and equal entries on the two diagonals of every square. Any bound $z\le128$ would improve 723.

## Checks

```sh
lake build +Conway99.MassSpread
cd conjectures/partial/conway-99-graph/experiments
uv run --no-project --with numpy --with scipy python mass_spread.py 7 triangle
uv run --no-project --with numpy --with scipy python mass_spread.py 7 triangle --rounds 8
uv run --no-project --with numpy --with scipy python mass_spread.py 7 projected
```

A reader who had not seen the proofs translated the four statements and found that they match the table. No search of prior work was made, so priority is unchecked.
