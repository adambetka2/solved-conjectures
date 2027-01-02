# The edge kernel has dimension at most eight

## Question on 30 December 2026

Keep the [locked statement](../lean/Conway99/MathlibStatement.lean), including graphs without symmetry. The [period identity](../lean/Conway99/BalancedPeriods.lean) $m=298+p-k$ turns every bound on the dimension $k$ of the [edge kernel](kernel_rows.md) into a lower bound for $m$. The [earlier bound](archive/spectral_relations.md#at-most-nine-dimensions) was $k\le9$.

| Theorem in [EdgeEight](../lean/Conway99/EdgeEight.lean) | Hypothesis | Conclusion |
| --- | --- | --- |
| `edge_eight` | none | $k\le8$ |
| `square_lower_eight` | none | $m\ge290$ |
| `grid_square_eight` | at least 30 induced $3\times3$ grids | $m\ge320$ |

All assume `G.IsSRGWith 99 14 1 2`. The [current interval](../PROOF.md#current-bounds) is $290\le m\le716$. The [conditions at 290](#conditions-at-290) give $m\ge320$ for some graphs with 29 grids. The general case at 29 grids remains open.

**Method.** The new part is a statement about vertex sets and a count of small configurations. It uses no traces. The last step puts that count into the trace inequality behind $k\le9$, together with one further quadratic inequality. So the final theorem does depend on the [older moment work](../lean/Conway99/EdgeNine.lean).

## Edges inside a vertex set

**Lemma** ([`set_edges`](../lean/Conway99/DenseSets.lean)). If $S$ is a set of $n$ vertices spanning $e$ edges then $14e\le2n^2-12n+198$.

*Proof.* Let $t_z$ be the number of neighbors of $z$ in $S$ and $y_z$ the indicator of $S$. Consecutive integers have a nonnegative product, so
```math
0\le\sum_z(t_z-1-3y_z)(t_z-2-3y_z)=2n^2-12n+198-14e .
```
The equality uses $A^2=12I-A+2J$. $\square$

For $n=16$ this gives $e\le37$, and if $e=37$ then every vertex of $S$ has four or five neighbors in $S$. The eigenvalue bound $e\le n(3+n/9)/2$ gives only 38. It already excludes the Clebsch graph, which has 16 vertices and 40 edges. The argument below needs 37 and the case of equality. The lemma improves the eigenvalue bound exactly for $10\le n\le17$.

## Five neighbors and their ten corners

Fix a vertex $x$. Two nonadjacent neighbors $i,k$ of $x$ have one further common neighbor, written $ik$. Take five pairwise nonadjacent neighbors. Together with $x$ and the ten corners they are 16 distinct vertices with 25 certain edges. The corners $ik$ and $jl$ may be adjacent when $i,k,j,l$ are distinct. These 15 possible edges form a Petersen graph, and all 15 would give the Clebsch graph.

By the lemma at least three are missing, and if exactly three are missing they are disjoint. For an edge between $ik$ and $jl$ and the fifth label $b$ let $r$ be the number of present edges among $`ik\,jb`$, $`ik\,lb`$, $`jl\,ib`$, $`jl\,kb`$. Put $\varphi(0),\dots,\varphi(4)=0,-3,-4,-2,4$.

**Lemma** ([`petersen_weights`](../lean/Conway99/PetersenWeights.lean)). The sum of $\varphi(r)$ over the present edges is at most zero.

*Proof.* Call a corner full if its three edges are present, and let $f$ be the number of full corners. The second eigenvalue of the Petersen graph is 1, so $s$ of its vertices span at most $(s+s^2/5)/2$ edges. All missing edges join corners that are not full. With four or more missing there are at least five such corners, and with three disjoint ones there are six. Hence $f\le5$.

If $f\le4$, the full corners span $a\le\tfrac34f$ edges, and the sum is at most $8a-6f\le0$. If $f=5$, the full corners span four or five edges. With four, all edges among the other corners are missing and one of those has exactly one present edge, which is enough. With five, equality in the eigenvalue bound shows that both halves are pentagons, and the sum is zero. $\square$

Summing over all choices of five neighbors gives [`frame_sum`](../lean/Conway99/NeighborFrames.lean).

## Counting coincidences

Two edges are opposite if they are opposite sides of a square. Let $h$ be the adjacency matrix of this relation on the 693 edges. Its fourth moment counts pairs of two-step walks with common ends. For an edge $xb$ and an edge joining the corners $ik$ and $jl$, the number of such walks is the number $r$ above. The lemma therefore limits the average of $r(r-1)$. Pairs of labels that are adjacent, and corners sharing a label, are counted separately in [CornerSums](../lean/Conway99/CornerSums.lean) and [SharedLabels](../lean/Conway99/SharedLabels.lean). The result is [`coincidence_fold`](../lean/Conway99/StepCoincidences.lean). In terms of edges,
```math
\mathop{\mathrm{tr}}h^4\le500\cdot693+\tfrac{14}3\mathop{\mathrm{tr}}h^3+\tfrac53\mathop{\mathrm{tr}}\tau h^3,
```
where $\tau$ joins edges of one triangle. The constant was 576 in [the edge gap](archive/edge_gap.md) and 552 on paper. The two correction terms are nonnegative, so 500 alone is not a bound.

## Bent steps

Carry an edge along two sides of one triangle by opposite moves, and let $N$ join it to the results. An edge weight $w$ in the kernel satisfies $hw=-11w$, and [`bent_form`](../lean/Conway99/BentSteps.lean) states
```math
\langle w,Nw\rangle\ge\tfrac{49}3|w|^2 .
```
It follows by expanding $\sum(w_a+w_b+\tfrac{11}6w_d)^2\ge0$ over consecutive edges $a,d,b$. The [earlier note](archive/spectral_relations.md#at-most-nine-dimensions) had this inequality on paper.

## The two tests

Write $\mu$ and $\theta$ for $\mathop{\mathrm{tr}}h^3/693$ and $\mathop{\mathrm{tr}}\tau h^3/693$. They count prisms and bent returns and satisfy $\mu+\theta\le12$. Rounded to three decimals the two tests are

| Theorem | Bound on $k$ | Strong when |
| --- | --- | --- |
| `first_test`, with $N$ and the new count | $8.030-0.069\mu+0.134\theta$ | $\theta$ is small |
| `second_test`, weighted by [relations of three edges](../lean/Conway99/WedgeRelations.lean) | $11.500+0.179\mu-0.350\theta$ | $\theta$ is large |

No pair $\mu,\theta\ge0$ with $\mu+\theta\le12$ allows $k\ge9$ in both. The largest value both allow is about $8.992$.

## Conditions at 290

Write $P$ for the number of prisms and $C$ for the [ordered coincidences](../lean/Conway99/CoincidenceDensity.lean), the sum of `met` over all ordered circuits. Put $S=5544-4P-C\ge0$. [`bend_coincidences`](../lean/Conway99/BentReturns.lean) identifies the wedge pairs of bent returns with the ordered circuits having a coincidence on the specified side. With [`return_mass_prisms`](../lean/Conway99/ThinMoments.lean) this gives
```math
B=\mathrm{bendMass}=4C,\qquad R=\mathrm{returnMass}=24P,\qquad 3B+2R\le66528.
```
In the units of the table, $\theta=B/2772$ and $\mu=R/2772$, so $\theta\le8-\tfrac23\mu$.

Let $n(a,b)$ count non-returning two-step [parallel walks](../lean/Conway99/DartSquares.lean) from dart $a$ to dart $b$. Write $W=\sum_{a,b} n(a,b)n(a,\bar b)$ for [`mobiusMass`](../lean/Conway99/ThinMoments.lean), where $\bar b$ reverses the second dart. Combining [`weighted_bent_test`](../lean/Conway99/EdgeEight.lean) with the two bounds [`coincidence_fold`](../lean/Conway99/StepCoincidences.lean) and [`fold_fourth_mobius`](../lean/Conway99/ThinMoments.lean) gives [`eight_obstruction`](../lean/Conway99/BentReturns.lean). If $k\ge8$, then all three inequalities hold.
```math
P\le594,\qquad C+\tfrac{13}5P>1707,\qquad W>113554+34P+12S.
```
At $m=290$, [`lower_endpoint`](../lean/Conway99/BentReturns.lean) also forces $k=8$, $p=0$ and zero grids. The [joint count](prism_profile.md#the-shared-counts) improves 594 to **571** here. [`prism_edge`](../lean/Conway99/PrismProfile.lean) gives $9P\le5144+19g$ when $k\ge8$ and $P\le824$ when $k\ge7$.

* [`bent_seven`](../lean/Conway99/BentReturns.lean) gives $k\le7$ and $m\ge291$ if any of the three inequalities fails. With at least 29 grids it also gives $m\ge320$.
* [`bent_six`](../lean/Conway99/BentReturns.lean) gives $k\le6$ and $m\ge292$ if $W\le41597+16P+8S$.
* The previous sufficient thresholds for $W$ were [76230 and 4158](../lean/Conway99/ThinMoments.lean). A universal estimate on $W$ remains open. See the [local obstruction](derivations/spectral_defect.md#2-local-möbius-ladder-obstruction-in-the-fourth-moment) and the [scalar witness](mixed_test.md#what-stops-the-method).

## What remains

| Grids | Bound on $k$ that would give $m\ge320$ |
| ---: | --- |
| 30 or more | proved |
| 29 | $k\le7$ |
| 28 | $k\le6$ |
| 22 | $k=0$ |
| 21 or fewer | none, by the [discussion of few grids](few_grids.md#how-far-each-case-is-from-320) |

The table allows for the one period that can be lost when $g\equiv3\pmod4$.

* **Large $`\theta`$** is the obstacle for these two tests. With $\mu=\theta=0$ the first test already gives about $8.03$, and other parameters give less. A better use of the three-edge relations at large $\theta$ would help most.
* **Three steps.** A test with $h^3$ needs an upper bound on $\mathop{\mathrm{tr}}h^6$. Equivalently, take the two ends of a two-step walk on edges and count the four-step walks between them. Call the average $Z$. The missing statement is $Z\le250$ or less for every graph. The Cauchy inequality gives only about 500. A floating-point forecast without prisms or bent returns puts the bound on $k$ near $7.5$ at $Z=250$ and near $4.8$ at $Z=150$, before the terms with $\tau$ are used. It is not a theorem.
* **Why the lemma does not give this.** Two edges that are opposite in two cubes have four common opposite edges. Together these six edges cover 12 vertices and span 22 edges, against a limit of 24. A third edge opposite to the same four would make 31 edges on 14 vertices, against a limit of 30, so it is excluded. Larger families in which the four common edges vary pass this count. On paper, a family of 19 edges that are pairwise opposite in two cubes is not excluded, and $Z$ near 320 remains possible. The next step is a rule that forbids such families.
* **Cubes.** Most coincidences come from edges that are opposite in two cubes at once. [`cube_limit`](../lean/Conway99/DoubleCubes.lean) allows two cubes at a pair of opposite corners in the generic case. A smaller number of cubes would lower the constant 500 and also the upper bound for $m$.

### Forecast for seven dimensions

**Correction, 31 December 2026.** Earlier versions of this section gave values down to $7.92$ and suggested that $k\le7$ was near. They counted two terms with $\theta$ at half their size and one term with $\mu$ at half its size. The formulas below reproduce the three coefficients of `first_test`. The theorems in Lean were never affected.

These are floating-point forecasts of the largest value of the bound on $k$, not theorems.

| Input | All graphs | At least 174 prisms |
| --- | ---: | ---: |
| The lemmas proved here, both tests tuned for each $\theta$ | 8.8 | 8.5 |
| Also at most two cubes at each pair and wider row weights | 8.6 | not computed |
| Joint test with row weights and the stronger bent form below | 8.4 | 8.3 |

**None of these gives $`k\le7`$, and the gap is about five percent.** The worst case has $\theta$ between 5 and 8. For $\theta=0$ the first test gives $7.5$. The second column concerns $g=29$. A grid contains six prisms and a prism lies in at most one grid, so 29 grids give at least 174 prisms and $\mu\ge\tfrac{116}{77}$.

A new input is needed. The candidates are the bound on $Z$ above, or an argument that large $\theta$ forces fewer coincidences of two-step walks.

### Facts found on the way

These are on paper and have not been reviewed. Fix a triangle $xkl$. For a neighbor $i$ of $x$ outside it, let $\eta(i)$ be the neighbor of $x$ for which the corners $ik$ and $\eta(i)l$ are adjacent. Then $\eta$ is a permutation of 12 vertices, and so is the map $\mu_x$ that exchanges the two other vertices of each triangle at $x$. The number $W_{kl}$ of [wedge relations](archive/spectral_relations.md#at-most-nine-dimensions) counts the $i$ with $\eta(i)=\mu_x(i)$.

* **Full load.** If $W_{kl}=12$ then every kernel weight vanishes on $kl$. The twelve relations and the zero sum of $w$ over the edges opposite $x$ give $\sum w_b=-10w_{kl}$ over the edges $b$ opposite $kl$, while $hw=-11w$ gives $-11w_{kl}$.
* **Possible loads.** $W_{kl}=11$ is impossible, and $W_{kl}=10$ forces two prisms on $xkl$.
* **Budget.** The sets counted at the three edges of a triangle overlap only in prisms. Hence $\theta\le8+\tfrac43\mu$.
* **Four edges at a bent return.** Suppose $\eta(i)=j=\mu_x(i)$. The edges $s_0=xi$, $s_1=k(ik)$, $s_2=l(jl)$, $s_3=xj$ satisfy $w(s_1)+w(s_2)=w_{ij}$ and $w(s_0)+w(s_3)=-w_{ij}$. Two of the terms squared in `bent_form` are $z_1=w(s_0)+w(s_2)+\tfrac{11}6w(s_1)$ and $z_2=w(s_1)+w(s_3)+\tfrac{11}6w(s_2)$. So $z_1+z_2=\tfrac{11}6w_{ij}$ and $z_1^2+z_2^2\ge\tfrac{121}{72}w_{ij}^2$.
* **Stronger bent form.** This gives $\langle w,Nw\rangle\ge\sum_a\bigl(\tfrac{49}3+\tfrac{121}{72}W_a\bigr)w_a^2$ for every graph. Two bent returns share a term only at a prism. The loss there is at most $\tfrac18(\tfrac{11}6)^2w_e^2$ for the prism edge $e$ joining the triangles, at most twice for each such edge, and the terms $\tfrac{25}{36}w_e^2$ at the two ends of $e$ cover it.
* **Row weights with bent steps.** Let row $a$ have weight $\beta_a$ and coefficient $p_a$ of $N$. If $\beta_ap_a$ is constant then `bent_form` applies unchanged.

### What the remaining cases ask for

No bound on $k$ settles fewer than 22 grids. There $m\ge320$ needs $p\ge22+k$, so it needs periods that do not come from grids. The project also has the open [target](archive/period_grids.md) $p\le g$ for graphs whose only automorphism is the identity. By [`grid_required`](../lean/Conway99/GridResidue.lean) the two together force $g\ge22+k$. For such a graph with at most 21 grids they contradict each other. **Proving both would exclude every such graph with few grids**, which is a large part of Conway's problem itself. At most one of the two can hold for a graph with few grids that exists.

## Verification

```sh
lake build +Conway99.JointBarrier
```

The [endpoint checks](../PROOF.md#verification) cover the updated tests. In the earlier `EdgeEight` verification, the statements in the table and `set_edges`, `petersen_weights`, `frame_sum`, `vertex_tally`, `coincidence_energy`, `coincidence_fold`, `bent_form`, `first_test` and `second_test` use only `propext`, `Classical.choice` and `Quot.sound`. Their joint export passed `leanchecker-paranoid --from-export`.

The patch inequality and the parameters of the two tests were first found with small floating-point programs, including one that ran through the subsets of the 15 edges of the Petersen graph. None of this enters the proof, which is deductive throughout.

Reviewers without access to the argument translated the statements. The first found that `edge_eight`, `square_lower_eight` and `grid_square_eight` match the readings above and pointed out the eigenvalue bound for $n=16$. It had seen the short closing lines of a few proofs by accident. The second had only the printed statements and definitions and found that these three and `set_edges` match.

A short web and arXiv search on 30 December 2026 found neither the lemma nor these bounds. It did not cover every source listed in the working rules, so priority is unchecked. The method of the lemma is standard for strongly regular graphs.
