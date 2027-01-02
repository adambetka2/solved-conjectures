# Extending columns to solutions

## Question on 30 December 2026

Keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) and the [locked statement](../../lean/Conway99/MathlibStatement.lean) unchanged. For every graph with Mathlib parameters $99,14,1,2$ let $m$ be the dimension of the [square space](square_correspondence.md) $M$. Its elements are the symmetric rational matrices $X$ that vanish on the diagonal and on edges, take opposite values on the two diagonals of every square, and satisfy $AX+XA+X=0$. The request was a lower bound by a method unrelated to traces, able to reach about 500.

**No unconditional improvement of $`m\ge289`$ is proved here.** The note gives a method whose exact capacity is known. Six columns can certify at most 468 and seven can certify 539. It also states what remains to be shown and why this is hard.

## The method

Choose vertices $w_1,\dots,w_s$, pairwise distinct and nonadjacent. Prescribe the entries of $X$ on the rows of these vertices and ask whether the prescription extends to an element of $M$. If every admissible prescription extends then $m$ is at least the dimension of the space of prescriptions. No estimate of an operator is involved.

Call a prescription admissible if it comes from a matrix with the zero and sign rules above such that

* each chosen row has sum zero, and
* the entry of $AX+XA+X$ at each pair $w_i,w_j$ is zero.

The second condition involves only entries in the chosen rows. Elements of $M$ satisfy both. Let $u(w)$ be the codimension, among admissible prescriptions, of those that extend.

**Column law.** For $s\le7$ the admissible prescriptions have dimension exactly
```math
 s(84-s).
```
Consequently, for every such choice,
```math
 \boxed{\,s(84-s)\le m+u(w)\,}
```
and the rows of elements of $M$ span at most $s(84-s)$ dimensions.

| $s$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $s(84-s)$ | 83 | 164 | 243 | 320 | 395 | 468 | 539 |

*Proof of the law.* Each $w_i$ has $84$ nonneighbours. The matrices with the zero and sign rules have, on the chosen rows, $84s-\binom s2$ free values, since the only repetition is $X_{w_iw_j}=X_{w_jw_i}$. Indeed no square has two adjacent chosen corners, so opposite signs never relate two chosen rows.

There are $s+\binom s2$ further equations. They are independent. Take $z$ nonadjacent to $w_i$ and not a chosen vertex, and let $D(i,z)$ be the matrix with entry $1$ on the diagonal $w_iz$ of its square and $-1$ on the other diagonal. Its row sum is $1$ at $w_i$ and $0$ at the other chosen vertices. Its entry of $AX+XA+X$ at $w_i,w_j$ is $1$ if $w_j\sim z$ and $0$ otherwise. All other pairs give $0$.

* A nonneighbour $z$ of $w_i$ adjacent to no chosen vertex isolates the row equation at $i$. The other chosen vertices exclude at most $13(s-1)\le78$ of the $84$ nonneighbours, since each shares two neighbours with $w_i$.
* A neighbour $z$ of $w_j$ adjacent to no other chosen vertex then isolates the equation at $i,j$. At most $2(s-1)\le12$ of the $14$ neighbours are excluded.

The dimension is $84s-\binom s2-s-\binom s2=84s-s^2$. $\square$

## Statements in Lean

All are in [ColumnExtension](../../lean/Conway99/ColumnExtension.lean) and assume `G.IsSRGWith 99 14 1 2`. The columns are a separated family, meaning pairwise distinct and nonadjacent.

| Theorem | Content |
| --- | --- |
| `column_law` | The admissible prescriptions have dimension $s(84-s)$ for $s\le7$. |
| `column_ceiling`, `few_columns` | The rows of $M$ span at most $s(84-s)$ dimensions, hence at most 468 for $s\le6$. |
| `column_bound` | $s(84-s)\le m+u(w)$ |
| `seven_columns` | A separated family of seven exists, its prescriptions have dimension 539, and $539\le m+u(w)$. |
| `seven_filled` | If $u(w)\le39$ for one separated family of seven then $m\ge500$. |
| `four_filled` | If $u(w)=0$ for one separated family of four then $m\ge320$ and $p\ge22+k$. |
| `column_need` | $s(84-s)+k\le298+p+u(w)$ |

The last three lines are conditional or contain the unknown $u(w)$. No bound on $u(w)$ is proved.

## Test on known graphs

At 243 vertices the same argument gives $s(220-s)$. The table shows the dimension spanned by the chosen rows of $M$ for a random separated family. Bold entries equal the law. These are floating-point ranks from [column_extension.py](https://github.com/adambetka2/solved-conjectures/blob/fcdbcdca1660c17cc9eb6f1bb534a7588c537b8b/conjectures/partial/conway-99-graph/experiments/column_extension.py), outside Lean.

| Graph | $m$ | 4 | 5 | 6 | 7 | 9 | 14 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $s(220-s)$ | | 864 | 1075 | 1284 | 1491 | 1899 | 2884 |
| G1 | 2640 | **864** | **1075** | **1284** | **1491** | **1899** | 2626 |
| G4 | 1769 | **864** | **1075** | **1284** | **1491** | 1714 | 1753 |
| G3 | 1580 | **864** | **1075** | **1284** | 1472 | 1523 | 1569 |
| G5 | 1536 | **864** | **1075** | **1284** | 1432 | 1470 | 1519 |
| G8 | 1327 | **864** | **1075** | 1171 | 1231 | 1263 | 1317 |
| G6 | 1304 | **864** | **1075** | 1148 | 1202 | 1241 | 1295 |
| G7 | 1250 | **864** | 1051 | 1093 | 1152 | 1195 | 1238 |

* In the sampled families every prescription extends until the law reaches about 70 to 85 percent of $m$. After that the rows still see almost all of $M$. Fourteen columns recover at least 98 percent of it.
* So the method has no built-in limit below $m$. The count behind $m\ge298-k$ has one.
* In the rook graph the law is $s(4-s)$ for $s\le2$, and two columns give $4=m$.

**Not every family extends.** The table uses one random family for each size. With 60 random families of four in each graph, the number with $u(w)=1$ was as follows. All others had $u(w)=0$.

| Graph | G1 | G3 | G4 | G5 | G6 | G7 | G8 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Families of four with $u(w)=1$, out of 60 | 4 | 0 | 0 | 0 | 3 | 0 | 2 |

Single failures by one dimension also occur for five and six columns in G1. An example in G6 is the family 2, 28, 54, 241 in the numbering of [sister_graphs.py](../../experiments/sister_graphs.py). So the statement that all separated families of four extend is false in at least three of these graphs, and rules shared with them cannot prove it. The theorems above need only one family.

## The exact balance

The number of blocked dimensions is not free. Let $u(w)$ be as above and let $q(w)$ be the dimension of the elements of $M$ that vanish on all chosen rows. Rank and nullity of the reading map give
```math
 \boxed{\,s(84-s)+q(w)=m+u(w)\,}
```
for every separated family with $s\le7$. A triangle is far from the family if none of its vertices is chosen or adjacent to a chosen vertex. Its rotation vanishes on the chosen rows, and rotations are independent. So the number $f(w)$ of far triangles is at most $q(w)$, and
```math
 s(84-s)+f(w)\le m+u(w).
```

**Four columns.** Some separated family of four has $f(w)\ge25$. For it $345\le m+u(w)$, so at most 25 blocked dimensions would already give $m\ge320$.

*Proof.* Any nonadjacent pair has exactly 85 far triangles, by [`near_faces_gram`](../../lean/Conway99/WindowFaces.lean), and at least 71 vertices outside its closed neighbourhoods. Let $O$ be the set of outside vertices for a family of two or three. A vertex of $O$ has at least three neighbours among the neighbours of the family, so at most 11 in $O$. A far triangle lies in $O$ and at most $3+3\cdot9=30$ vertices of $O$ are on it or adjacent to it. Averaging over the next vertex keeps at least $85\cdot41/71$, hence 50, triangles at the third step. Then $\lvert O\rvert\ge59$ and at least $50\cdot29/59$, hence 25, remain at the fourth. $\square$

| Theorem in [ColumnBalance](../../lean/Conway99/ColumnBalance.lean) | Content |
| --- | --- |
| `column_balance` | The displayed equality for $s\le7$ |
| `far_hidden`, `far_bound` | $f(w)\le q(w)$ and the displayed inequality |
| `four_far`, `four_columns` | A separated family of four with $f(w)\ge25$ exists, and one with $345\le m+u(w)$ exists. |
| `four_criterion` | For every separated family of four, $m\ge320$ if and only if $u(w)\le q(w)$. |
| `twenty_periods` | $m\ge320$ if and only if $p\ge22+k$. |
| `grids_or_blocked` | Either $m\ge320$, or there are at most 31 grids and some separated family of four has $u(w)\ge26$. |

**The choice of columns cannot help by itself.** By the equality $u(w)-q(w)=320-m$ for every separated family of four. So the criterion holds for all of them or for none.

### Blocking is forced by counting

The equality forces $`u(w)\ge\max(0,\,s(84-s)+f(w)-m)`$. At 243 vertices the same holds with $s(220-s)$. The table gives $u(w)$ with the forced value in brackets for one random family of each size.

| Graph | $m$ | 4 | 5 | 6 | 7 |
| --- | ---: | ---: | ---: | ---: | ---: |
| G1 | 2640 | 0 (0) | 0 (0) | 0 (0) | 0 (0) |
| G4 | 1769 | 0 (0) | 0 (0) | 0 (0) | 0 (0) |
| G3 | 1580 | 0 (0) | 0 (0) | 0 (0) | 19 (19) |
| G5 | 1536 | 0 (0) | 0 (0) | 0 (0) | 59 (59) |
| G8 | 1327 | 0 (0) | 0 (0) | 113 (113) | 260 (260) |
| G6 | 1304 | 0 (0) | 0 (0) | 136 (136) | 289 (289) |
| G7 | 1250 | 0 (0) | 24 (22) | 191 (191) | 339 (339) |

They agree in 27 of 28 cases. If a 99-vertex graph with $p=k=0$ behaves in the same way, three columns extend and four are blocked in about $320+f(w)-298\ge47$ dimensions for the family above. In such a graph no argument can make four columns extend.

### What is left for 320

* A graph with at least 32 grids has $m\ge320$. This follows from [`threshold_lower`](../../lean/Conway99/GridThreshold.lean) without columns.
* For a graph with at most 31 grids one has to produce $22+k$ periods, or show that the graph does not exist. The [note on few grids](../few_grids.md) settles 31 grids when an even number of pairs of grids share a line, and describes a further source of periods, the tight sets. No theorem forces a tight set other than a grid to occur, and a 99-vertex graph has at most two automorphisms.
* All eight graphs with 243 vertices satisfy the scaled statement, since $m/1156\ge1.08$ and $320/298\approx1.074$. They all have at least 405 grids, so they do not test the case of few grids.

### Grids do not explain the exceptional families

Some families are blocked by one dimension although nothing forces it. In three of the first examples inspected a grid contained three of the four vertices. This is not a rule. Three separated vertices of a grid were blocked in 15 of 15 samples in G1, 5 of 15 in G4, 4 of 15 in G3, 3 of 15 in G6 and in none of 15 in each of G5, G7 and G8. In two of the samples in G6 the triple was blocked in 25 dimensions.

## What a bound of 500 would mean

By [`period_rank`](../../lean/Conway99/BalancedPeriods.lean) $m=298+p-k$. This is exact, so it applies to every method.

* $m\ge500$ holds for a graph if and only if its period space has dimension at least $202+k$.
* `column_need` says the same for columns. In a graph with fewer than $22+k$ periods, **every** separated family of four has a prescription that does not extend.
* The ratio $500/298$ is about $1.68$. At 243 vertices the ratio $m/1156$ is $2.28$ for G1 and at most $1.53$ for the other seven graphs. The analogues therefore do not suggest that 500 holds for every graph.
* If the [period target](period_grids.md) $p\le g$ holds, then $m\ge500$ needs at least 202 grids. There are at most 141, by [`prism_cap`](../../lean/Conway99/GridTrade.lean) and the six prisms in each grid. The two statements together would exclude the graph.

So a proof of $m\ge500$ for all graphs would be close to a proof that no such graph exists. It should not be expected from rules that the known graphs also satisfy.

## What an obstruction looks like

This is on paper. A linear relation among the chosen rows that holds on $M$ is a matrix supported on those rows and columns and orthogonal to $M$. Since $M$ is the intersection of the sign space with the mixed space, such a relation is the sign projection of a symmetric matrix $Y$ whose block between the eigenspaces for $3$ and $-4$ is zero. Hence $Y$ has equal entries on the two diagonals of every square with no chosen corner. It may fail this only at squares that contain a chosen vertex.

The matrices $e_{w_i}\mathbf1^t+\mathbf1e_{w_i}^t$ and $L(e_{w_i}e_{w_j}^t+e_{w_j}e_{w_i}^t)$ with $L(X)=AX+XA+X$ are the $s+\binom s2$ evident examples. The number $u(w)$ counts the others. **To show that a given family of four extends, one has to show that a matrix of this kind whose defects lie on those four columns is a combination of the evident ones and of a matrix without defects.** This is the first case with new content, because $320>298$. By the balance above it is enough to do this up to 25 dimensions for the family of `four_columns`.

## Two sources that do not work

[solution_sources.py](https://github.com/adambetka2/solved-conjectures/blob/fcdbcdca1660c17cc9eb6f1bb534a7588c537b8b/conjectures/partial/conway-99-graph/experiments/solution_sources.py) tests two ways of building elements of $M$ directly.

* **Small supports.** In G1, G5, G6, G7 and G8 the solutions supported on the squares containing an edge of a given vertex set were computed for a triangle, a grid, and the neighborhoods of a vertex, an edge and a triangle. The last has 63 vertices. In every case they are exactly the rotations of the triangles inside the set. Counting local pieces therefore stops at 231, the number of triangles. The [shortening theorem](../derivations/local_systems.md#shortening-on-a-set-of-vertices) proves a statement of this kind at 99 vertices.
* **Triple brackets.** The mixed space is closed under $[[X,Y],Z]$, being the tangent space of a Grassmannian. Applied to rotations at neighbouring triangles the bracket is mixed but breaks the sign rule. In 60 to 80 nonzero samples in each graph the violation was at least 0.6 of the norm. It gives no new solutions.

## Verification

```sh
lake build +Conway99.ColumnBalance
cd conway-99/experiments
export OMP_NUM_THREADS=2
printf '%s\n' 1 3 4 5 6 7 8 | xargs -P 4 -n 1 uv run --no-project --with numpy --with scipy python -B column_extension.py
printf '%s\n' 1 3 4 5 6 7 8 | xargs -P 7 -n 1 env OMP_NUM_THREADS=1 uv run --no-project --with numpy --with scipy python -B column_extension.py --sizes 4 5 6 7 --trials 1
printf '%s\n' 1 3 4 5 6 7 8 | xargs -P 7 -n 1 env OMP_NUM_THREADS=1 uv run --no-project --with numpy --with scipy python -B column_extension.py --grids --trials 60
printf '%s\n' 1 3 4 5 6 7 8 | xargs -P 7 -n 1 env OMP_NUM_THREADS=1 uv run --no-project --with numpy --with scipy python -B column_extension.py --sizes 4 --trials 60
printf '%s\n' 1 5 6 7 8 | xargs -P 4 -n 1 uv run --no-project --with numpy --with scipy python -B solution_sources.py
```

The eight theorems of the first file and the eight of the second use only `propext`, `Classical.choice` and `Quot.sound`. Their exports passed `leanchecker-paranoid --from-export`. A reader who had not seen the proofs translated the definitions and statements and found no mismatch. That reader stressed that nothing here bounds $m$ without a hypothesis on $u(w)$, and that the hypothesis of `seven_filled` is equivalent to a rank of 500 on the seven rows. The reader also found the first family with $u(w)=1$. A second such reader translated the statements of ColumnBalance, found no mismatch, and pointed out that $u(w)-q(w)$ does not depend on the family and that the grid case of `grids_or_blocked` needs no columns. Both modules are built through the `Conway99.+` glob and are not yet listed in [Conway99.lean](../../lean/Conway99.lean) or [Audit.lean](../../lean/Conway99/Audit.lean), which other work was editing. No search of prior work was made for these statements, so priority is unchecked.
