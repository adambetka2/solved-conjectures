# Periods seen from outside triangles

## Question on 30 December 2026

Keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) and the [locked statement](../../lean/Conway99/MathlibStatement.lean) unchanged. The [outer surface bound](outer_surfaces.md) gives $m+k\le398+d_T$ for each triangle $T$, where $d_T$ is the dimension of the periods missed at $T$. No bound on $d_T$ is known. Can two or more triangles together replace that bound? If the periods missed at both of two triangles were only zero, then $p\le200$ and $m\le498-k$.

**No new bound on $m$ comes out of this.** The reduction below is proved. The hypothesis it needs is not, and the tests show that it is a restatement of an upper bound on $p$, not a route to one.

## Terms

Fix a triangle $T$ and keep the vertices outside $T$ with no neighbor in $T$. Take all rational weights on the triangles and induced squares among these vertices such that at each edge the weights of the incident faces add to zero. A period is missed at $T$ if its values on the faces pair to zero with all these weights. This is `missedPeriods`, and `outerCycles` is the space of weights, of dimension at most 100.

## Verified statements

In [MissedPeriods](../../lean/Conway99/MissedPeriods.lean), for every graph with `G.IsSRGWith 99 14 1 2`:

| Theorem | Statement |
| --- | --- |
| `common_missed_bound` | $m+k\le298+100\lvert F\rvert+\dim M_F$ for every finite set $F$ of triangles, where $M_F$ consists of the periods missed at every triangle of $F$. |
| `missed_pair_bound` | $m+k\le498+\dim(M_S\cap M_T)$ for all triangles $S,T$. |

Each further triangle reads at most 100 more dimensions of what is left. Neither theorem bounds $m$ until $\dim M_F$ is bounded. With $M_F=0$ one would need $\lvert F\rvert\le4$ to improve the present ceiling 723 of [RunTotal](../../lean/Conway99/RunTotal.lean), with values $698,598,498$ for four, three and two triangles.

## Tests on the eight graphs with 243 vertices

These are ranks over the primes 1000003 and 65539, outside Lean.

**Two triangles.** In G3 to G8 no tested triangle misses any period. In G1 every tested triangle misses 20 dimensions, and in G2 the first triangle misses 10 while the others tested miss none. In every tested pair the common missed space is zero, for each relative position of the two triangles.

**Why this is weak evidence.** At 243 vertices the outer weights have dimension near 2400, more than the largest $p$, which is 1484. At 99 vertices they have dimension at most 100. To compare like with like, use the vertices that are outer for two random triangles at once. These windows have capacity between 43 and 348, up to 2.6 percent of the squares, against 4.8 percent at 99 vertices.

| Graph | $p$ | Capacities of successive windows | Missed by all so far |
| --- | ---: | --- | --- |
| G7 | 94 | 210 | 0 |
| G6 | 148 | 190 | 0 |
| G8 | 171 | 211 | 0 |
| G2 | 378 | 43, 180, 322 | 335, 155, 0 |
| G5 | 380 | 202, 123, 207 | 178, 55, 0 |
| G3 | 424 | 348, 205 | 76, 0 |
| G4 | 613 | 209, 192, 224 | 404, 212, 0 |
| G1 | 1484 | 198 six times | 1286, 1088, 890, 692, 494, 296 |

In every row the missed dimension is exactly the larger of zero and $p$ minus the total capacity so far. The windows behave like generic readings.

## The step that fails

One needs a reason why a period missed at both triangles vanishes. In the scaled tests this happens exactly when $p$ is already at most the total capacity. At the full windows of G1 and G2 even that is not enough for a single triangle. So the hypothesis for two triangles behaves like the inequality $p\le200$ itself. The same was found for [columns of periods](dual_ceiling.md#reading-periods).

Nor do the relations inside the windows help directly. The commutation relation at a nonadjacent pair $u,v$ involves faces at every vertex of the closed neighborhoods of $u$ and $v$, and every outer vertex has six neighbors that are not outer. So no single such relation lies inside a window. An argument has to bound $p$ by means other than reading it off a small set of faces.

## Checks

`lake build +Conway99.MissedPeriods` compiled the file. Both theorems use only `propext`, `Classical.choice` and `Quot.sound`. A `leanexport` replay with `leanchecker-paranoid --from-export` accepted them. A reader who had not seen the proofs translated both statements back and confirmed the quantifiers, including the case $S=T$.

```sh
cd conjectures/partial/conway-99-graph/experiments
uv run --no-project --with python-flint --with numpy --with scipy python -B missed_periods.py --samples 3 --seed 1 7 6 8 3 5 4 1 2
uv run --no-project --with python-flint --with numpy --with scipy python -B missed_periods.py --avoid 2 --samples 6 --seed 1 7 6 8 3 5 4 1 2
```

No search of prior work was made for these statements.
