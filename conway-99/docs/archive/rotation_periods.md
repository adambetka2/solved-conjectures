# Rotations and periods

## Target on 30 December 2026

Keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) and the [locked statement](../../lean/Conway99/MathlibStatement.lean), including asymmetric graphs. For every finite graph with Mathlib parameters $99,14,1,2$ seek the upper bound $m\le550$ on the [rational square dimension](square_correspondence.md). For background see the [literature record](../literature_status.md#before-starting-work). Replace the two unknown inputs to the [alternating triple](alternating_triples.md) by an explicit triangle rotation and a period. Use only triples with exactly one edge.

Choose a cyclic orientation on each triangle $T$. Write $W_T$ for the skew edge circulation on $T$ and $R_T=[A,W_T]$ for its rotation. Take a separate $Y_T$ in the [period space](balanced_periods.md) for each triangle. For an edge $ij$ and a vertex $k$ adjacent to neither endpoint and distinct from both, measure
```math
 D_{ij,k}=\sum_T\left(R_T(i,k)Y_T(j,k)-R_T(j,k)Y_T(i,k)\right).
```
Each measurement involves at most eight entries of the family, since each nonedge is on just one square and a rotation there comes from one of the four sides. Also measure $Y_T$ on each square having a side in $T$. Denote these last measurements by $B$. Each row of $B$ has one entry.

The domain has dimension $231p$, where $p$ is the period dimension. The row counts are $693\cdot72=231\cdot216$ for $D$ and $231\cdot36$ for $B$. This gives the following precise sufficient conditions on paper.
```math
 \ker(D,B)=0\quad\text{or more generally}\quad
 \dim\ker(D,B)\le230+231k
 \quad\Longrightarrow\quad m\le550.
```
Here $k$ in the inequality is the [edge kernel dimension](edge_gap.md), using $m+k=298+p$. One can equivalently aim to bound $\dim\ker D$ by $8546+231k$. Either approach would cover general linear combinations of rotations and periods. A proof for one rotation times one period would not suffice.

## Path equations

These are paper calculations. Let $U_b$ denote the twelve external neighbors of a vertex $b$ of $T$, $U_T$ their disjoint union and $O_T$ the sixty remaining vertices outside $T$. For any directed edge $ab$ put
```math
 \phi_{ab}=W_{T(a,b)}(a,b)Y_{T(a,b)}.
```
Thus $\phi_{ba}=-\phi_{ab}$. The condition $B=0$ says exactly that each $Y_T$ is zero on $T\times U_T$. Indeed each of the 72 far entries there belongs to a square with one side in $T$, and the two entries of a square agree.

Take $cd$ an edge and $a$ far from both. The term $R_T(a,c)$ is the sum over $b$ adjacent to both $a,c$ of $W_T(b,c)-W_T(a,b)$. If $b$ is also adjacent to $d$, the first triangle is $bcd$ and the second contains $a,b$. Both period entries at $ad$ vanish by $B=0$. Thus $D_{cd,a}=0$ reduces to
```math
 \sum_{a-b-c-d}\big(\phi_{bc}(a,d)-\phi_{ab}(a,d)\big)
 =
 \sum_{a-b-d-c}\big(\phi_{bd}(a,c)-\phi_{ab}(a,c)\big),
```
summing only over induced paths. There are 22 induced length-three paths between any two fixed far endpoints. The total is 26 by $A^3$, with two paths through a common neighbor at each end. The two common neighbors are nonadjacent, so these exceptions are disjoint.

The middle terms $\phi_{bc}(a,d)$ use $a\in U_b,d\in U_c$ for $T=T(b,c)$. Each such path links two rows, one at $cd,a$ and one at $ba,d$. In contrast, the first terms $\phi_{ab}(a,d)$ vanish unless $d\in O_{T(a,b)}$. For each $a\in T,d\in O_T$ there are four occurrences, two choices of $b$ and two common neighbors $c$ of $b,d$. No such $c$ can be adjacent to $a$ since the third vertex of $ab$ is far from $d$. The columns of the two kinds are related. For $b,c\in T$, $b\ne c$ and $d\in U_c$,
```math
 \sum_{a\in U_b}Y_T(a,d)=\sum_{y\in N(d)\cap O_T} Y_T(b,y).
```
This is $AY_T=Y_T A$ at $b,d$, after removing entries zero by $B$ and far support. These equations display the possible cancellations. Their rank on all period families still needs to be bounded.

## Fixed examples

The [calculation](https://github.com/adambetka2/solved-conjectures/blob/fcdbcdca1660c17cc9eb6f1bb534a7588c537b8b/conjectures/partial/conway-99-graph/experiments/rotation_periods.py) on the [published examples](observation_budget.md#test-on-eight-graphs) gives these modular dimensions at each of 65539 and 1000003. It first imposes $B$, then restricts $D$ to its kernel and uses every character of the given translation group up to conjugation. Each triangle orbit contributes only the coefficients invariant under its stabilizer after the character twist. The test checks the sum of the initial dimensions before $B$ against the full tensor dimension.

| Graph | $p$ | $891p$ | $\dim\ker(D,B)$ |
| --- | ---: | ---: | ---: |
| G7 | 94 | 83754 | 0 |
| G6 | 148 | 131868 | 0 |
| G8 | 171 | 152361 | 0 |

At valency 22 the number of available observations per triangle is 660. The example G1 has $p=1484$ and cannot have this injectivity. These checks are outside Lean and do not establish anything at 99 vertices.

```sh
cd conway-99/experiments
uv run --no-project --with python-flint --with numpy --with scipy python -B rotation_periods.py --prime 65539 --count 30 7 6 8
uv run --no-project --with python-flint --with numpy --with scipy python -B rotation_periods.py --prime 1000003 --count 30 7 6 8
```
