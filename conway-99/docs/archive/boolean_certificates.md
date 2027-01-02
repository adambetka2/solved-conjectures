# Boolean certificates

## Request on 30 December 2026

Keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) and the [locked statement](../../lean/Conway99/MathlibStatement.lean) unchanged. Adam asked for a method from a different lineage than traces, with a formal proof that it can reach a lower bound of 800 to 1000 for the dimension $m$ of the [square space](spectral_relations.md).

## What such a proof can say

By [`thin_upper`](../../lean/Conway99/ThinRank.lean), $m\le790$ for every graph with these parameters. So a lower bound of 800 holds for all of them exactly when no graph exists. A sound method can prove $m\ge800$ only by proving nonexistence. The strongest formal statement of reach is therefore that the method proves the bound **exactly when the bound is true**. This is proved below. It is not a proof that the bound is true.

## The method

Use one variable $x_{ij}$ for each ordered pair of the vertices $0,\dots,98$. The generators are

* $x_{ij}^2-x_{ij}$, so values are $0$ or $1$;
* $x_{ii}$ and $x_{ij}-x_{ji}$, for a loopless symmetric relation;
* $\sum_jx_{ij}-14$, for valency 14;
* $\sum_kx_{ik}x_{kj}+x_{ij}-2$ for $i\ne j$, which says one common neighbour on an edge and two otherwise.

A **certificate** is an identity $1=\sum_rg_rf_r$ with polynomials $g_r$ over $\mathbb Q$ and generators $f_r$. It is checked by expanding polynomials. Its level is the largest degree of a term $g_rf_r$. Nothing in it refers to traces, eigenvalues or the square space.

## Proved in Lean

The statements are in [BooleanCertificates](../../lean/Conway99/BooleanCertificates.lean). `Conway99Problem` is the existence of a graph with these parameters on 99 labelled vertices, as in the locked statement.

| Statement | Content |
| --- | --- |
| `certificate_sound` | If a certificate exists, no graph on any finite vertex set has the parameters. |
| `certificate_complete` | If no such graph exists, a certificate exists. |
| `certificate_iff` | A certificate exists if and only if `Conway99Problem` is false. |
| `certificate_reaches` | For every $c\ge791$, the bound $m\ge c$ for all such graphs holds if and only if a certificate exists. |
| `certificate_thousand` | The case $c=1000$. |

*Proof.* Soundness: evaluate the identity at the adjacency matrix of a graph. Every generator vanishes there, by $A^2+A=12I+2J$, so $1=0$. Completeness: for each 0/1 point $a$ let $\delta_a=\prod_v\ell_v$ with $\ell_v=x_v$ where $a_v=1$ and $\ell_v=1-x_v$ where $a_v=0$. Then $\sum_a\delta_a=1$. Modulo the first generators $`q\,\delta_a\equiv q(a)\,\delta_a`$ for every polynomial $q$. Without a graph, every point $a$ makes some generator $f$ nonzero, and $`\delta_a\equiv f(a)^{-1}f\,\delta_a`$. So each $\delta_a$, and hence $1$, lies in the ideal.

## What this does and does not show

* **`certificate_reaches` adds nothing beyond `certificate_iff`.** It is that equivalence combined with `thin_upper`. It proves no lower bound on $m$, and it says nothing about bounds $c\le790$. A version for every $c$ would need the dimension of the square space written as polynomial equations, which is not done.
* **There is no ceiling.** Unlike the trace lineage below, the method is not stuck at any value below the truth.
* **It does not show that a short certificate exists.** Completeness uses certificates of level about $9801$. Every complete proof system has a theorem like `certificate_reaches`, an exhaustive search included. So the theorem shows that the method has no built-in ceiling. It does not show that the method is practical.
* **The real question is the least level.** Write $d_0$ for the smallest level of a certificate. The problem is decided at level $d_0$, and the cost of a level-$`d`$ test grows like the number of monomials of degree $d$ in 9801 variables. Symmetry of the system under relabelling the vertices reduces this, since a certificate can be averaged to a symmetric one. The [level tests](#level-tests) give $d_0>10$.
* **Running it.** A level-$`d`$ test is a linear system over $\mathbb Q$. Adam approved running such tests on 30 December 2026. The results are in the next section.

The completeness of certificates of this kind for 0/1 systems is a standard fact of proof complexity. No source for it was fetched, so none is cited, and no priority is claimed for the argument.

## Level tests

Adam approved these tests on 30 December 2026. They are computations outside Lean and prove nothing.

*Reduction.* Relabelling the vertices permutes the generators, so averaging a certificate of level $d$ over all relabellings gives an invariant one of the same level. Modulo $x^2-x$, $x_{ii}$ and $x_{ij}-x_{ji}$ every monomial becomes an edge set without a rise in degree. By linear duality there is no certificate of level $d$ exactly when some functional $L$ on graphs with at most $d$ edges has $L(\emptyset)=1$ and

$$\sum_jL(E\cup ij)=14\,L(E),\qquad\sum_lL(E\cup\{il,lj\})+L(E\cup ij)=2\,L(E)$$

for all vertices $i\ne j$ and all edge sets $E$ on $0,\dots,98$ with at most $d-1$ edges in the first equation and $d-2$ in the second. Here $L(H)$ plays the part of the probability that a fixed labelled copy of $H$ is present. [certificate_degrees.py](https://github.com/adambetka2/solved-conjectures/blob/fcdbcdca1660c17cc9eb6f1bb534a7588c537b8b/conjectures/partial/conway-99-graph/experiments/certificate_degrees.py) writes these equations for one representative of each isomorphism class and computes ranks modulo $2^{31}-1$ and $2147483629$. The two primes agreed in every run. A certificate is reported when the equations have full rank in the unknowns modulo a prime, and that implies full rank over $\mathbb Q$. That no certificate exists is decided only modulo the two primes.

*Checks.* For $(9,4,1,2)$ the true counts of the $3\times3$ grid satisfy all $291$ equations of level $6$ (command `control`). For $(99,14,1,3)$, where $k(k-\lambda-1)\ne\mu(v-k-1)$, a certificate appears at level $2$.

*Results for $`(99,14,1,2)`$.*

| Level | Graphs | Equations | Certificate | Free counts |
| ---: | ---: | ---: | --- | ---: |
| 1 | 2 | 1 | no | 0 |
| 2 | 4 | 4 | no | 0 |
| 3 | 9 | 12 | no | 0 |
| 4 | 20 | 35 | no | 0 |
| 5 | 46 | 101 | no | 0 |
| 6 | 114 | 295 | no | 1 |
| 7 | 291 | 889 | no | 1 |
| 8 | 788 | 2770 | no | 2 |
| 9 | 2264 | 8967 | no | 5 |
| 10 | 6877 | 30256 | no | 10 |

So $d_0>10$. Up to five edges every count is fixed. For instance $L=1/7$ for an edge, $13/679$ for a path with two edges, $1/679$ for a triangle (that is, $231$ triangles) and $0$ for two triangles on a common edge. A vertex of degree $1$ or $2$ is removed by one equation, whose term with the new vertex has the coefficient $99-|V|>0$. So every count is a combination of the counts of graphs with minimum degree at least $3$. With at most $d$ edges there are $1,1,2,5,10$ of these for $d=6,\dots,10$: $K_4$; the wheel with four spokes; $K_5$ minus an edge, $K_{3,3}$ and the prism; $K_5$ and four graphs on six vertices. These numbers are the free counts, so up to level $10$ the equations put no condition on these graphs.

*Calibration.*

| Parameters | Graph | First certificate |
| --- | --- | --- |
| $(57,14,1,4)$ | none, Wilbrink and Brouwer as cited in [structural notes §16](structural_notes.md#16-rooted-positivity-with-the-eigenspace-projections-lean-lemma-script) | none up to level 9 |
| $(28,9,0,4)$ | none: eigenvalue $-5$ of multiplicity $6$, and $28>6\cdot9/2$ | none up to level 9 |
| $(21,10,4,5)$ | none: a conference graph, and $21$ is not a sum of two squares | none up to level 9 |
| $(25,12,5,6)$, $(25,8,3,2)$, $(10,3,0,1)$ | Paley, $5\times5$ grid, Petersen | none up to level 9 |
| $(13,6,2,3)$ | Paley | none up to level 8 |
| $(9,4,1,2)$ | $3\times3$ grid | none up to level 10 |
| $(7,3,1,1)$, $(13,4,1,1)$ | none: one common neighbour for every pair (friendship theorem) | level 4, level 9 |
| $(7,3,0,2)$ | none: eigenvalues $-1\pm\sqrt2$ would need multiplicities $3$ and $3$, and the trace would be $-3$ | level 4 |

The reasons for the rows without a graph, apart from the first, are classical and were not checked against a source. For $(57,14,1,4)$, $(28,9,0,4)$, $(21,10,4,5)$, $(25,12,5,6)$ and $(25,8,3,2)$ the ranks and free counts agree with those of $(99,14,1,2)$ at every level up to 9, whether a graph exists or not. Certificates appeared only after edge sets stop fitting on the vertices. On $7$ vertices this is level $4$, the first level with four disjoint edges. On $13$ vertices the free counts are fixed from level $7$ on, the first level with seven disjoint edges, and the certificate follows at level $9$.

*Reading.* On $99$ vertices every equation of level at most $49$ has a positive coefficient $99-|V|$ on its new vertex, so the reduction above applies up to that level. Up to level $10$ it leaves the free counts without any condition. In every tested system with $k(k-\lambda-1)=\mu(v-k-1)$, certificates appeared only after the vertices ran out. If that persists, $d_0\ge50$. At level $50$ the free counts alone are the graphs with minimum degree at least $3$ and at most $50$ edges, far more than can be enumerated, and on $13$ vertices the first conditions past the limit only fixed free counts. This is an extrapolation from the tests, not a theorem. Low-level tests of the method in this linear form do not decide the problem.

*Why the linear form is blind.* The equations never use signs. Since $\lambda=1$, $K_4$ cannot occur. But for the graph $D$ made of two triangles on a common edge and one pendant edge at a vertex off that edge, the equations give only $`L(K_4)=-95\,L(D)`$, and $L(K_4)$ stays free. With $L\ge0$ both would vanish. The certificates that can use signs have the form $-1=\sum_rg_rf_r+\sum_ts_t^2$. They are sound, since a sum of squares is not negative at a graph, and complete, since they contain the certificates above. This form is not formalized. The counting programmes of [structural notes §16](structural_notes.md#16-rooted-positivity-with-the-eigenspace-projections-lean-lemma-script) are certificates of this kind on induced subgraphs. On eight vertices they exclude $(57,14,1,4)$, which the linear form does not exclude up to level 9, and for $(99,14,1,2)$ they found no contradiction at the sizes reached.

## The trace lineage is closed

The exact identity [`period_rank`](../../lean/Conway99/BalancedPeriods.lean) is $m+k=298+p$, with $k$ the edge kernel and $p$ the period space. Every lower bound in [spectral relations](spectral_relations.md), [edge gap](edge_gap.md) and the notes built on traces of opposite moves comes from an upper bound on $k$. That route stops at $m\ge298+(\text{what is known about }p)$. None of its tools produces a period, and the rook graph has $p=0$ under the same local rules by [`rook_periods`](../../lean/Conway99/RookPeriods.lean). The value 298 is where this method saturates. It says nothing about the graph. Raising 289 toward 298 cannot resolve the problem, so this lineage should not be continued.

## Verification

Run `lake build +Conway99.BooleanCertificates`. The five statements use only `propext`, `Classical.choice` and `Quot.sound`, and their joint export passed `leanchecker-paranoid --from-export`. A reader who had not seen the proofs checked every generator against the parameters and each statement against its intended meaning, and found no mismatch. That reader stressed the first point above. The level tests are reproduced by `uv run --no-project --with python-flint --with numpy --with scipy --with igraph python -B certificate_degrees.py test --degree 10` in `experiments`, with `--n`, `--k`, `--lam` and `--mu` for the other parameter sets and `control` for the grid.
