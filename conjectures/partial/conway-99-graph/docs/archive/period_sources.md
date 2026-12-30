# Sources of periods

## Question on 30 December 2026

Keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) and the [locked statement](../../lean/Conway99/MathlibStatement.lean) unchanged. For every graph with Mathlib parameters $99,14,1,2$ the dimension $m$ of the [square space](square_correspondence.md) is at least 288. The request was a lower bound between 350 and 400.

**It was not proved, and no lower bound above 288 was obtained.** The calculations here suggest that such a bound is not forced by the known structure. They are floating-point or integer computations outside Lean on graphs with 243 vertices, together with arithmetic from proved identities.

## What the target says

By [`period_rank`](../../lean/Conway99/BalancedPeriods.lean) $m=298+p-k$, where $k\le10$ is the dimension of the edge kernel and $p$ that of the [period space](balanced_periods.md). Therefore

$$
m\ge350\iff p\ge52+k .
$$

* Removing the edge kernel completely gives $m\ge298$ and no more.
* The bound [`grid_square_lower`](../../lean/Conway99/GridPeriods.lean) gives $m\ge285+g$ for a graph with $g$ grids, so 65 grids would suffice.
* If the [period target](period_grids.md) $p\le g$ holds, then $m\ge350$ needs at least 52 grids.
* The [prism inequalities](../literature_status.md#before-starting-work) allow integer counts with no prisms, hence no grids. No known argument forces one grid.

These equivalences and the statement about 52 grids were proved in Lean independently in [spectral relations](spectral_relations.md). A bound $m\ge400$ would need 102 grids under $p\le g$, more than the 63 that [Zhang reports](https://github.com/mxym/math/blob/3d2ce621c392e47246540d39a83c8283016c5305/research/theory-2026-12-13/conway-99/grid-bound-63/README.md) as the maximum. That report was not checked here.

A proof of $m\ge350$ for all graphs would exclude every graph with $p\le51+k$. If $p\le g$ holds, this includes every graph with fewer than 52 grids.

## Where periods come from in the eight graphs

These are the graphs of [Djematene](https://zenodo.org/records/25077279) as rebuilt for the [observation budget](observation_budget.md). The dual space modulo edge shifts has dimension $p+1$. The table splits it into the rank of the grid sums, the further rank from traces against automorphisms, and the rest.

| Graph | Automorphisms | $p+1$ | Grid sums | Automorphisms add | Unexplained | $m/1156$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| G1 | 3849120 | 1485 | 1485 | 0 | 0 | 2.28 |
| G4 | 3888 | 614 | 516 | 90 | 8 | 1.53 |
| G3 | 864 | 425 | 387 | 21 | 17 | 1.37 |
| G5 | 2916 | 381 | 253 | 116 | 12 | 1.33 |
| G8 | 108 | 172 | 168 | 4 | 0 | 1.15 |
| G6 | 108 | 149 | 142 | 1 | 6 | 1.13 |
| G7 | 162 | 95 | 90 | 3 | 2 | 1.08 |

G2 has $p+1=379$, of which grid sums give 297, and ratio 1.33. Its automorphisms were not tested. The value 1156 is what the dimension count gives when $p=k=0$. The ratio $350/298$ is 1.17. The three graphs with fewest automorphisms are below it although each has at least 459 grids. Almost all of $p$ is accounted for by grids and symmetry. A graph on 99 vertices has at most two automorphisms by part 20 of [PROOF.md](../../PROOF.md). In the rook graph $p=0$ by [`rook_periods`](../../lean/Conway99/RookPeriods.lean), so no bound $p\ge1$ holds for the whole family.

## One switch behind seven graphs

A graph with smaller $p$ would be a stronger test. The differences between the known graphs suggested a switch that produces them without a search.

In G1, the Cayley graph on $\mathbb F_3^5$ with eleven directions, take a hyperplane containing five of them. With suitable signs $r_1+\dots+r_5=0$. On one level of the hyperplane keep $r_f$ and replace $r_i$ by $r_i-r_f$ for the other four. This changes 648 edges on 81 vertices and again gives parameters $(243,22,1,2)$.

There are $66\cdot3\cdot5=990$ such switches. All are valid. If $N_1,N_2$ are two of them then both can be applied exactly when $N_1N_2+N_2N_1=0$ and the entries stay 0 or 1, because the defining equation is quadratic. Each switch is compatible with 91 others, and the compatible families have at most six members.

* One, two or three compatible switches give graphs isomorphic to G3, G4, G5, G6, G7 and G8. The isomorphisms were checked. The paper reports G6 to G8 as solver output without a formula.
* All 6312 compatible families through one switch have the fingerprint of one of G1, G3 to G8. The fingerprint counts prisms around triangles and vertices.
* The same switch was then located inside each graph. From each of G1, G3 to G8 it leads only to these fingerprints. G2 has none.
* The switch from G1 to G2 has 891 images. None is compatible with another or with any of the 990.

No new graph was found, so G7 has the smallest $p$ available. Equal fingerprints are weaker than isomorphism, except for the seven representatives checked.

## The edge kernel

On thin weights the operator $h$ joining opposite edges has least eigenvalue between $-4.0$ and $-9.7$ in the eight graphs. A nonzero edge kernel would need $-19$. A test polynomial of degree three in $h$ already gives a bound below one, so $k=0$, in each of them.

At 99 vertices the analogous test needs the sixth moment of $h$. Let $\nu_3$ be the mean over edges of the squared number of nonbacktracking three-step routes to each edge, after subtracting the constant part, divided by its value $1452$ for independent routes. If the trace is distributed on thin weights in proportion to their dimension 364, then $\nu_3<2.47$ would give $k=0$ even with the worst two-step count now allowed. The proportionality is an assumption. In the eight graphs $\nu_3$ is between 3.4 and 27.9 with a wider margin. No upper bound on $\nu_3$ at 99 vertices is known here. Success would give $m\ge298$.

## Reproduction

```sh
cd conjectures/partial/conway-99-graph/experiments
uv run --no-project --with numpy --with scipy --with networkx --with igraph python graph_switches.py
uv run --no-project --with numpy --with scipy --with networkx --with igraph python graph_switches.py 7
uv run --no-project --with numpy --with scipy --with igraph python sister_graphs.py 7 periods --automorphisms
uv run --no-project --with numpy --with scipy python sister_graphs.py 7 walks
```

The first command lists the switches for each graph. The second locates the switches inside the graph with the given number. No search of prior work was made for the switch, so priority is unchecked.
