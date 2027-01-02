# Rank with edge weights

## Statement on 29 December 2026

Keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) and the [locked statement](../../lean/Conway99/MathlibStatement.lean) unchanged. For every finite simple graph with Mathlib parameters $99,14,1,2$ and no symmetry assumption, let $m$ be the dimension over $\mathbb Q$ of the [square space](square_correspondence.md). The theorems [`prism_upper`](../../lean/Conway99/ExactMoment.lean), [`thin_upper`](../../lean/Conway99/ThinRank.lean), [`star_upper`](../../lean/Conway99/StarRank.lean), [`prism_star_upper`](../../lean/Conway99/PrismTrim.lean), [`tip_upper`](../../lean/Conway99/TipPairs.lean), [`cube_upper`](../../lean/Conway99/CubeLoss.lean) and [`layer_upper`](../../lean/Conway99/StarLayers.lean) give
```math
m\le861,\quad m\le790,\quad m\le766,\quad m\le760,\quad m\le754,\quad m\le750,\quad m\le741 .
```
The previous bound was [865](joint_trace.md). With the lower bound of [the edge gap](edge_gap.md) the interval is $288\le m\le741$. It is compatible with existence. By [the value of](square_value.md) $`m`$ a contradiction from this dimension needs $m\le286$, and no bound near 300 is proved here.

## Prisms in the second moment

Let $A$ be the adjacency matrix and $L(X)=AX+XA+X$. Let $P$ be the orthogonal projection, for the entrywise inner product, of all rational matrices onto the symmetric matrices that vanish on the diagonal and on edges and take opposite values on the two diagonals of every square. Put $Z(X)=P(A(PX)A)$ as in [the two-endpoint calculation](diagonal_moves.md). Traces are over the space of all rational $99\times99$ matrices. That calculation dropped two nonnegative terms at each ordered pair of opposite corners. One counts the tips over the two sides of the square that are not joined. The other is the same count with the square and its image exchanged, so both have the same total. A square with $\varepsilon$ prisms on it has $2-\varepsilon$ unjoined pairs of tips. Summing over the 8316 ordered nonedges gives
```math
\mathop{\mathrm{tr}}Z^2\le232848+3p\le235404
```
where $p\le852$ is the number of prisms. This is `prism_moment_bound`. The [joint rank test](joint_trace.md) with $(f,g,l,z)=(3,1,120,57)$ gives 861.

## Edge weights

The approach of [the edge extension](edge_extension.md) had been set aside before a bound was proved. It is completed here in a different form.

Call a symmetric matrix $B$ supported on edges thin if its row sums and its sums over triangles vanish. Thin matrices form a space of dimension 364. Let $W_B$ be the [section](../../lean/Conway99/EdgeSection.lean) and $S(B)=\partial W_B=[A,W_B]-B$. Let $K=f(Z+12P)+gT+lD$ be the operator of the joint test. It vanishes on the square space. Since $L([A,W_B])=0$ and $W_B\mathbf1=0$,
```math
K S(B)=-f\,P(ABA),\qquad \langle S(B),K S(C)\rangle=f\big(12\langle B,C\rangle+\langle B,ACA\rangle\big).
```
On thin weights $\langle B,ACA\rangle=\langle B,(H-1)C\rangle$, where $H$ sums over the twelve opposite edges. Thus $K$ is small on the image of $S$ compared with its average, and rescaling that image makes the rank estimate sharper.

For a self-adjoint $K$, any $S$ and $t\ge0$, the operator $`K(1+tSS^*)`$ is self-adjoint for the positive form $`\langle X,(1+tSS^*)Y\rangle`$ and its range lies in the range of $K$. The theorem [`weighted_rank`](../../lean/Conway99/EntryTrace.lean) is
```math
2z\big(\mathop{\mathrm{tr}}K+t\mathop{\mathrm{tr}}S^*KS\big)-\big(\mathop{\mathrm{tr}}K^2+2t\|KS\|^2+t^2\mathop{\mathrm{tr}}(S^*KS)^2\big)\le z^2\mathop{\mathrm{rank}}K .
```

## The three traces

The [projection onto thin weights](../../lean/Conway99/ThinProjection.lean) is $`\Theta=Q-Q\,e\,q\,\ell\,Q`$. Here $Q$ removes the average over each triangle, $\ell$ takes row sums, $e(g)_{ij}=g_i+g_j$ and $q=\tfrac3{11}E+\tfrac16F$. Its trace is $462-98=364$.

* For a square with impulse $d$, the entries of $AdA$ on edges have squares summing to at most 104. At most eight triangles carry two entries of opposite sign, and none carries two of the same sign. Hence $`\|Q(AdA)\|^2\le80`$ ([Lean](../../lean/Conway99/ImpulseTrim.lean)), which gives $`\|KS\|^2\le41580f^2`$.
* Removing triangle averages from the twelve opposite edges gives $`\|QH\|^2\le5544`$ ([Lean](../../lean/Conway99/OppositeTrace.lean)).
* For opposite edges $xy$ and $ab$ with third vertices $z$ and $c$, the matching entry of the vertex correction is at most $1/198$, with equality when $zc$ is an edge. There are $1386\cdot12$ ordered pairs, so $\mathop{\mathrm{tr}}(\Theta H)\ge-84$.

With $h=\mathop{\mathrm{tr}}(\Theta H)$ these give $\mathop{\mathrm{tr}}S^*KS=f(4004+h)$ and $\mathop{\mathrm{tr}}(S^*KS)^2\le f^2(49588+22h)$. Taking $(f,g,l,t,z)=(2,1,81,\tfrac{17}{20},42)$ forces $2079-m\ge1289$.

## Vertex stars

For a vector $f$ with $Af=-4f$ let $`S_f=Q\,e(f)`$, the trimmed edge weight of $f$, and let $B_f$ be its [potential](../../lean/Conway99/VertexAction.lean) in the image of $P$. The commutator of $A$ with the slope of $f$ is $B_f-\tfrac32S_f-18\mathop{\mathrm{diag}}f$, and this expresses $AB_fA$ through $AS_fA$. The [identities](../../lean/Conway99/StarPart.lean) are
```math
\langle S_f,AB_fA\rangle=954|f|^2+\tfrac32\langle S_f,HS_f\rangle,\qquad
\langle B_f,AB_fA\rangle=-19629|f|^2+\tfrac94\langle S_f,HS_f\rangle .
```
Summed over the columns of the projection onto the eigenspace of $-4$, the term with $H$ lies between $-1584$ and $-528$. Two estimates follow. The trace of $Z$ on the 44 negative directions is at most $-\tfrac{8008}5$ by [`layer_trace`](../../lean/Conway99/StarPart.lean). The part of $`\|KS\|^2`$ carried by the vertex correction $Qeq\ell Q$ is at least $5500f^2$ by [`starPart_norm`](../../lean/Conway99/StarRank.lean), so the thin part is at most $36080f^2$. With $(f,g,l,t,z)=(4,2,163,\tfrac{19}{20},83)$ this gives 766.

## Prisms against prisms

A prism having the square as a face joins two tips by an edge on which both diagonals act, and the two contributions cancel. Each such prism lowers the estimate of $`\|Q(AdA)\|^2`$ by $\tfrac83$. Summing over all squares gives $`\|QAPA\|^2\le41580-2p`$, which is [`sandwich_prism`](../../lean/Conway99/PrismTrim.lean). The second moment grows by $3p$. At the weight used here the gain is larger than the loss, so the worst case is $p=0$. With $(f,g,l,t,z)=(6,3,244,\tfrac{19}{20},\tfrac{622}5)$ this gives 760.

## Coincidences in pairs

The estimate of $`\|Q(AdA)\|^2`$ allowed eight extra coincidences on every square. A coincidence on one walk excludes one on a walk around a neighboring square. For a walk $c=(x,u,y,v)$ around a square let $r$ be the third vertex of the triangle on $uy$, and let $k$ be the second common neighbor of $v$ and $r$. The coincidence of $c$ is a neighbor $g\ne u$ of $x$ adjacent to $r$ and $k$. The walk $\rho c=(v,y,r,k)$ has a coincidence when the third vertex of the triangle on $xu$ is adjacent to $k$. If both occur then $x$ and $k$ have three common neighbors, which is impossible. The map $\rho$ is a bijection of the 16632 ordered walks around squares. So at most half of them have a coincidence. This is [`tip_pair` and `tip_total`](../../lean/Conway99/TipPairs.lean). Together with `sandwich_tips` it lowers $`\|QAPA\|^2`$ to at most $40194-2p$. With $(f,g,l,t,z)=(5,2,207,\tfrac{19}{20},\tfrac{205}2)$ the bound is 754.

If the third vertices on $uy$ and $xv$ are joined, neither $c$ nor $\rho c$ has a coincidence. With [`tip_prism_total`](../../lean/Conway99/CubeLoss.lean) this gives $40194-3p$. The known graphs with 9 and 243 vertices have no coincidences.

## Cubes on a square

The term of $\mathop{\mathrm{tr}}Z^2$ counting cubes admitted ten candidates on each square. Two of them, the neighbors of $x$ on the third vertices of $uy$ and $vy$, never close a cube. Two cases reduce this gain. If the third vertices of $uy$ and $xv$ are joined, the neighbor in question is not among the ten candidates, and similarly with $u$ and $v$ exchanged. The two neighbors can also be the same vertex, and that is again a coincidence of a walk. Summing gives
```math
\mathop{\mathrm{tr}}Z^2\le\tfrac{925155}4+\tfrac{33}8p
```
by [`square_blocked` and `square_moment`](../../lean/Conway99/CubeLoss.lean). With $(f,g,l,t,z)=(5,2,206,\tfrac{19}{20},\tfrac{511}5)$ the bound is 750.

## Both layers of the vertex stars

The section on vertex stars used only the eigenvalue $-4$. For any $f$ with $Af=\theta f$ the pairing of the star of $f$ with $`A\,B_f A`$ is a polynomial in $\theta$ times $`\|f\|^2`$, plus $\tfrac32$ of its pairing with the opposite-edge operator $O$. This is [`eigen_potential`](../../lean/Conway99/StarLayers.lean). Summed over the columns of $F$ and $E$ the pairings with $O$ are exactly
```math
\mp\left(528+\tfrac{16}{21}p\right)
```
by `negative_opposite` and `positive_opposite`. Two consequences follow. The trace on thin weights is an identity,
```math
\mathop{\mathrm{tr}}(\Theta O)=-28-\tfrac4{99}p ,
```
in place of the earlier lower bound $-84$ (`opposite_trace`). Testing the star part against the matrix $\tfrac{26}{45}F-\tfrac5{11}E$ gives
```math
\|\text{star part of }APA\|^2\ge\tfrac{34244}5-\tfrac{292}{495}p
```
in place of 5500 (`star_layers`). Hence $`\|\Theta APA\|^2\le\tfrac{166726}5-\tfrac{1193}{495}p`$. With $(f,g,l,t,z)=(5,2,206,\tfrac{51}{50},\tfrac{1031}{10})$ the bound is 741.

## Where this test stops

An earlier version of this note put the limit of the test near 768. That was wrong, since it used neither the cancellation above nor the exact size of $`\|KS\|^2`$ on thin weights. All numbers in this section are floating-point estimates outside Lean.

* With the estimates known here for the remaining losses the test should reach about 738.
* With every count of second order at its expected value it would give about 700 to 710. On thin weights $\Theta APA\Theta=\tfrac12(155+H-(H-1)^2-\Theta A\sigma A\Theta)$, where $\sigma$ exchanges the two diagonals of each square and $A$ acts on both sides. The trace is then near 26000 instead of 36080, but the known worst cases of the last term do not show this.
* Adding the square of the contact operator, or weighting $P L\Pi L P$ separately for the projection $\Pi$ onto matrices equal on diagonals, changes the result by about 1.
* These counts do not exclude $K^2=cK$ away from the edge and vertex directions, and that case alone allows a value near 700. Every further gain needs traces with three factors $\sigma$, the first being the number of closed chains of three squares. The bounds found for it are too weak by a large factor.
* Knowing the third-order count on the edge directions exactly would give about 635 and not less. A value near 450 needs the traces of $K^3$ and $K^4$. The [parity of squares](square_parity.md) suggests a different route.
* In a random model with the same dimensions, the exact traces up to order 4, 6 and 8 give about 572, 465 and 410. After eliminating the edge directions, the analogous values on the known graph with 243 vertices, scaled to 2079, are 654, 488, 427 and 413 at degrees 1 to 4, and its true value scales to 411.

## What the remaining case looks like

The following is on paper or numerical. It was worked out on 30 December 2026 to see whether the third trace can be reached.

**A relation between two involutions.** Put $R=(A+\tfrac12)/\tfrac72$, which squares to the identity on vectors with sum zero, and let $\rho(X)=RXR$. Then $\rho$ is $-1$ on the mixed space and $+1$ on its complement, and the square space consists of the $X$ with $\sigma X=\rho X=-X$. The traces of $(\sigma\rho)^j$ for $j\le2$ are the counts used in this note. The case they cannot exclude is $\sigma\rho\sigma=\rho\sigma\rho$ away from the edge and vertex directions. In matrix form, for a square $x,u,y,v$ let $T_{uv}$ be the matrix with entry 1 at $(p',q')$ when $p',q'$ are the other diagonal of a square with diagonal $pq$, $p\sim u$, $q\sim v$. The case is $`R\,T_{uv}R=T_{xy}`$ for every square. If this held exactly then $AT_{xy}-T_{uv}A=\tfrac12(T_{uv}-T_{xy})$, and integrality would force $T_{uv}=T_{xy}$. The same argument applied to approximate equality excludes only about 2 percent.

**The value of the third trace.** For the graph with 243 vertices, after removing the edge directions, two moments give 654 when scaled to 2079 squares. The exact third moment together with $K\le b$, where $b$ is the largest eigenvalue on the complement of the mixed space, gives 537, and the fourth gives 488. For the third moment a lower bound is enough. It would follow from an upper bound on the number of closed chains of three squares. Fixing three vertices and applying the Cauchy inequality across one edge gives again the excluded case and nothing better. Its strict gain comes from edge directions which are already removed.

**A one-sided condition on edges.** Let $\varrho$ be the ratio of the third to the second trace on thin weights. In the numerical model of this test the bound decreases as $\varrho$ grows beyond about 9. So a lower bound on $\varrho$ is sufficient. Heuristically $\varrho$ is about 12, which would give about 695 with the proved value of $`\|\Theta APA\|^2`$.

**Where the edge term loses.** The bound for $`\|\Theta APA\|^2`$ is near 33345, while about 28000 is expected. Most of the difference is in the stars of functions with $Af=3f$. In the graph with 243 vertices these have squared norm 315 in units where the present argument would prove 45, and for $Af=-4f$ the corresponding argument is exact. An improvement needs an upper bound for the number of squares $x,u,y,v$ with two triangles $caa'$, $cbb'$ such that $x\sim a$, $y\sim a'$, $u\sim b$, $v\sim b'$.

**Cubes against coincidences.** The neighbors of the ends of a nonedge form a union of cycles on 26 vertices. A cube with this pair as opposite corners uses a cycle of length 6, and a coincidence uses a cycle of length 5. This limits their number to 3 at each nonedge, while the estimates above allow $\tfrac{11}3$ on average. Using the limit would give 737. With no cubes and no coincidences at all the same test gives about 714.

**Order needed for 450.** For the graph with 243 vertices the exact third and fourth moments give 537 and 488 on this scale, and the true value is 411. So a bound near 450 by this method needs control of closed chains of more than four squares, while the count for three is already open.

**No product structure.** In the same graph the symmetric matrices commuting with $A$ and constant on square diagonals are not closed under the Jordan product or the entrywise product. The square space is not closed under triple products. In each case the distance to the space is more than 0.8 of the norm for random elements, close to the value for a random matrix. A bound from the classification of Jordan algebras or triple systems is therefore not available.

## Related graphs near the limit

[related_moments.py](https://github.com/adambetka2/solved-conjectures/blob/fcdbcdca1660c17cc9eb6f1bb534a7588c537b8b/conjectures/partial/conway-99-graph/experiments/related_moments.py) applies the same construction to other strongly regular graphs in which two nonadjacent vertices lie in one square. Here $m$ is computed with a rank modulo 1000003 and agrees with the floating-point spectrum.

| Graph | Parameters | Squares | $m$ | Ratio | Bound from two moments |
| --- | --- | --- | --- | --- | --- |
| rook | $9,4,1,2$ | 9 | 4 | 0.444 | 4 |
| Clebsch | $16,5,0,2$ | 40 | 15 | 0.375 | 16.1 |
| Gewirtz | $56,10,0,2$ | 630 | 225 | 0.357 | 243.6 |
| Berlekamp, van Lint, Seidel | $243,22,1,2$ | 13365 | 2640 | 0.198 | |

For the rook graph the estimate from two moments is an equality, and the other two graphs are within 9 percent of it. So the case which the trace test cannot exclude nearly occurs in actual graphs. The bound $741$ has ratio $0.356$ to $2079$, close to the value for the Gewirtz graph. The target 450 has ratio $0.216$. A proof of it has to use something that fails for the Gewirtz graph, such as the triangles, and also something that fails for the rook graph. No such argument is known here. These ratios are only a comparison and do not show that 450 is false for a graph with 99 vertices.

**Where the information sits.** For the graph with 243 vertices the ordered pairs of squares with a nonzero entry in $K$, $H$, $H^2$, $HK$ or $K^2$ were sorted into 70 types by these entries and by their common vertices and joining edges. Allowing a separate weight for every type gives the exact value 411. After removing the edge directions, weights on pairs of squares with a common vertex lower the numerical bound only from 758 to 754. The largest gains come from pairs whose diagonals are joined by two edges, about 18 to 30 for each of the first seven types, and no small group of types stands out. Each of these weights needs partial sums of the same counts of three and four squares.

## Verification

Run `lake build +Conway99.ThinRank` from the repository root. The theorem `thin_bounds` states $288\le m\le790$ and $57\le\dim P_c\le559$ for the [primitive space](square_correspondence.md#testing-lifts-from-edge-weights) of any triangle ordering $c$. The axiom lists of the twelve statements below contain only `propext`, `Classical.choice` and `Quot.sound`. Their joint export, together with the six statements of [SquareValue](../../lean/Conway99/SquareValue.lean), passed `leanchecker-paranoid --from-export`. A reader who had not seen the proofs translated `prism_moment_bound`, `prism_upper`, `thin_upper` and `weighted_rank` and found that they match the descriptions above.

```sh
roots=(prism_moment_bound prism_square_moment prism_upper weighted_rank thin_trace impulse_trim
  sandwich_trim opposite_norm thin_opposite thin_rank_test thin_upper thin_bounds)
export_path=$(mktemp)
lake env leanexport Conway99.ThinRank -- "${roots[@]/#/Conway99.Correspondence.}" > "$export_path"
lake env leanchecker-paranoid --from-export "$export_path"
```

For the later bounds run `lake build +Conway99.StarLayers`. The statements `layer_trace`, `starPart_norm`, `star_upper`, `prism_trim`, `sandwich_prism`, `edge_rank_test` and `prism_star_upper` use the same three axioms, and their joint export passed `leanchecker-paranoid --from-export`. A second reader who had not seen the proofs translated them, found that they match this description, and proved in Lean that membership in `squareSpace` is equivalent to the five conditions of its definition in words. The second identity above is stated in Lean for vectors with $\ell(B_f)=-135f$, which holds for the columns used.

The theorems of the sections on coincidences, cubes and both star layers were checked in the same two ways. A separate reader translated `layer_upper` and the statements it rests on and found that they match. A third reader translated the statements without seeing the proofs, found that they match, and derived the bound 750 in Lean for any space described by the five conditions in Mathlib terms. That reader's corrections to the wording are included.

The modules are [ExactMoment](../../lean/Conway99/ExactMoment.lean), [EntryTrace](../../lean/Conway99/EntryTrace.lean), [ThinProjection](../../lean/Conway99/ThinProjection.lean), [ImpulseTrim](../../lean/Conway99/ImpulseTrim.lean), [OppositeTrace](../../lean/Conway99/OppositeTrace.lean), [ThinRank](../../lean/Conway99/ThinRank.lean), [StarPart](../../lean/Conway99/StarPart.lean), [StarRank](../../lean/Conway99/StarRank.lean), [PrismTrim](../../lean/Conway99/PrismTrim.lean), [TipPairs](../../lean/Conway99/TipPairs.lean), [CubeLoss](../../lean/Conway99/CubeLoss.lean) and [StarLayers](../../lean/Conway99/StarLayers.lean). They are built through the `Conway99.+` glob and are not yet listed in [Conway99.lean](../../lean/Conway99.lean), [Audit.lean](../../lean/Conway99/Audit.lean) or [PROOF.md](../../PROOF.md), which other work was editing. A literature search on 30 December 2026 found no earlier bound on this dimension and no published theorem that gives a smaller one. It covered eigenvalue multiplicity, subgraph counts in strongly regular graphs, intersections of subspaces with few known traces, and the strong spectral property. The search was made by an assistant and is not exhaustive.
