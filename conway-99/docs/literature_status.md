# Conway's 99-graph: status and sources

## Before starting work

**1 January 2027. Existence remains open in the sources checked.** The target is [`Conway99Problem`](../lean/Conway99/Statement.lean), equivalently [Mathlib's `IsSRGWith 99 14 1 2`](../lean/Conway99/MathlibStatement.lean) on `Fin 99`. A disproof must include graphs whose only automorphism is the identity.

Before developing a lemma, write down its hypotheses, matrix or count, coefficient field and conclusion. Compare those with the strongest result in the relevant row below. Follow the sources to later revisions, including [Zhang's dated notes](https://github.com/mxym/math/tree/main/research/conway-99/progress) and the [Davis research catalog](https://github.com/1337isnot1337/conway-99/blob/main/CONTENTS.md). Record the comparison here with a date and a source link. Explain which remaining case the lemma would exclude or what further implication it needs. A new Lean proof of an existing theorem is a formalization. Unchecked external computations cannot serve as Lean premises. Use structural arguments under [rule 4.8](../../AGENTS.md).

### Existing work and local scope

| Topic | Public work | What this repository adds or still needs |
| --- | --- | --- |
| Automorphisms | Earlier papers together leave group orders 1, 2 and 3. [Djematene's synthesis](https://github.com/amazing-source/strongly-regular-graphs-research/blob/364592cf3bcbd4359d95a850780006211b028a35/papers/conway99_asymmetric/asymmetric.tex) reports asymmetry, relying in particular on a [computer-assisted exclusion of order two](https://github.com/amazing-source/strongly-regular-graphs-research/blob/364592cf3bcbd4359d95a850780006211b028a35/papers/conway99_order2/order2.tex). | [`orderOf_ne_three`](../lean/Conway99/NoOrderThree.lean) uses Djematene's discriminant argument. [`card_aut_dvd_two`](../lean/Conway99/GroupTwo.lean) leaves orders 1 and 2. The order-two computation has not been verified here. Repeating the exclusions cannot settle the asymmetric case. |
| Triangle lattices | [Rannou's two Lean developments](https://github.com/Math680/conway99-minimal-lean/blob/d7962a9d0086f60f41d2c9cfee7d56eaf75d0408/README.md) give the rank-44 lattice of determinant 49, its dual minimum and its root bound. | [Parts 21 and 26–32](../PROOF.md) include another formalization. The lattice parameters alone give no contradiction. |
| Prisms and grids | [Wu and Peng](https://github.com/zxcipo753/conway99-symmetry-free-exclusions/blob/main/README.md) study both counts without symmetry assumptions. [Zhang](https://github.com/mxym/math/blob/dbeb57e1a76de9fb370fa9bbc326389211f6bef1/research/conway-99/progress/2026-12-20-crossing-bound-1641/README.md) reports at most **839 prisms** and [a separate argument](https://github.com/mxym/math/blob/3d2ce621c392e47246540d39a83c8283016c5305/research/theory-2026-12-13/conway-99/grid-bound-63/README.md) gives at most **63 grids**. | [`prism_cap`](archive/grid_trade.md) gives 849. The proposed case at 849 is already covered by the reported stronger bound. See [what a smaller cap buys](#what-a-prism-bound-can-prove). |
| Reconstruction | [Buchanan and Codex, 28 December, reference 1](https://github.com/andrew-buchanan/Conway99/blob/d951b0000eff6ffeb146dd770370ba32f788965d/notes/rows69.html#L179) cite [this project's 26 December result](https://github.com/adambetka2/solved-conjectures/blob/a3953936d241932a4b55cde22dc21c99327ef215/conjectures/partial/conway-99-graph/docs/adjacency_rigidity.md) and give 69 rows up to a swap. | [`unique_completion` and `sharp_completion`](archive/adjacency_rigidity.md) give the sharp threshold of 74 arbitrary rows when every label must stay fixed. Uniqueness leaves existence undecided. |
| Square transport | [Davis and Codex](https://github.com/1337isnot1337/solved-conjectures/blob/7970586b576f2d8214fa9d7af6d5824345aa6a82/results/conway-99-transport/README.md) prove ordered-edge connectivity under opposite-side moves and characterize sparse commuting matrices. [Earlier work](https://github.com/YesterdaysLemon/conway-99-research/blob/85e705cc6c2a14d123120c93a847e30aaab1789e/agents/2026-07-22-wave6-opposite-edge-graph.md) defines the moves. | [`cut_bound` and `single_cut`](archive/transport_energy.md) give minimum cut 36 on the **triangle** multigraph. `reversal_bound` gives at least 36 disagreements for every cyclic orientation. [`odd_return`](archive/odd_walks.md) controls walk parity on **ordered edges**. |
| Incidence and Gram ranks | [Davis and Codex](https://github.com/1337isnot1337/solved-conjectures/blob/7970586b576f2d8214fa9d7af6d5824345aa6a82/results/conway-99-transport/binary-incidence/README.md) report binary incidence rank at least 89. [Wave 36](https://github.com/YesterdaysLemon/conway-99-research/blob/85e705cc6c2a14d123120c93a847e30aaab1789e/verification/wave36-ternary-polar-bound/audit.md) gives ternary triangle Gram rank at least 12 assuming no prisms. | [`incidence_rank`](archive/ternary_rank.md) gives 89 over the **ternary** field. [`rank_identity` and `gram_rank`](archive/line_rank.md) give ternary Gram rank at least **26**, with or without prisms. This excludes the rank-12 case studied in [Wave 39](https://github.com/YesterdaysLemon/conway-99-research/blob/85e705cc6c2a14d123120c93a847e30aaab1789e/attempts/wave39-cross-base-rank/README.md). |
| Ranks modulo seven | [ProofAtlas](https://www.proofatlas.ai/collaboration/conways-99-graph-conjecture/) tracks the line Gram and Seidel code. [Healy-Gardner](https://zenodo.org/records/25713418) reports nine axioms for the combined Lean restriction to ranks 38, 40 and 42. | [`square_rank_add_components`](archive/prism_kernel.md) computes the rank of the **square after deletion** from a partner graph. It does not exclude any of those global ranks. |

### Diagonal signs

Use the [current dimension bounds](../PROOF.md#current-bounds) for the rational square space. The [dated comparisons](archive/source_record.md#diagonal-signs) include earlier targets that have been superseded. Check the coefficient field and the diagonal convention before reusing a result.

**1 January 2027.** [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) still has a question mark in [Brouwer's table](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html). [The revised preprint](https://arxiv.org/abs/2610.16266v2) gives a necessary subgraph. Keep all finite simple graphs with Mathlib parameters $99,14,1,2$, including asymmetric ones. For $m=\dim_{\mathbb Q}\texttt{squareSpace}(G)$ the target remains $450\le m\le550$. A first exclusion is $m=716$, the endpoint of [the mixed test](mixed_test.md). Retain the squared difference of the two diagonal counts at vertices away from each square and count its contribution jointly with cubes and prisms. The note already mentions a paper argument for 715. [Zhang's 2908 bound](https://github.com/mxym/math/commit/3a1d96cb0beddf4b1028fb7b8f17da48f62b10b5) concerns induced cubes alone.

[PR 58](https://github.com/adambetka2/solved-conjectures/pull/58), [PR 60](https://github.com/adambetka2/solved-conjectures/pull/60) and [PR 61](https://github.com/adambetka2/solved-conjectures/pull/61) give rank tests, exact moment identities and residual inequalities. The [31 December release](https://github.com/openai/math/commit/a2bbc6fd79ca59f967fa6599169d1e688ca75185) includes [VII.B, “One intertwiner for all linear tests”](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/VII.B/paper.tex). Its use of simultaneous observations suggested keeping both diagonal counts until after projection. The mark calculation also retains the full error on a chosen subspace before taking the trace. This is an analogy. No theorem from that manuscript is assumed. The repository and external searches found no matching Lean bound. Access to Preprints.org and parts of the search services was limited. Priority is unchecked.

**Lower endpoint, 1 January 2027.** For the same graphs, [the current edge-kernel argument](dense_sets.md) stops at $k\le8$ over $\mathbb Q$. [PR 60](https://github.com/adambetka2/solved-conjectures/pull/60) gives $k\le7$ at Möbius mass at most $55\cdot1386$. Identify the bent returns with the ordered square coincidences, then apply their joint prism bound to the weighted fourth moment before estimating the twisted contribution. The goal is to force $k\le7$ in additional cases and so exclude $m=290$ there via $m+k=298+p$. The local example in [the obstruction note](derivations/spectral_defect.md#2-local-möbius-ladder-obstruction-in-the-fourth-moment) does not give a global mass bound. No matching identity was found in the additional searches for bent returns and Möbius mass.

**Testing the remaining gap, 1 January 2027.** For the same rational square space, test whether the two scalar inequalities alone allow both endpoints for all weights at fixed counts. Such a witness would describe a limitation of the estimates. To go beyond them, apply [PR 61's polynomial rank inequality](../lean/Conway99/CubicResidual.lean) to the sum of the rank-one operators from the three mixed marks. Bound $m$ together with the resulting correction from the second through fourth traces. A lower bound of $166$ on this correction would give $m\le550$. The PR uses the joint operator in its Conway specialization. The projected marks in [the present test](mixed_test.md) have a different range and dimension estimate.

**Matrix test, 1 January 2027.** For the same graphs, let $H$ be the zero-diagonal mixed subspace perpendicular to the mixed extended squares, with the rational entry pairing. Use the [mark operator and scale](mixed_test.md#higher-traces) $F,z$. Retain the full error of the polynomial rank test with the [rational orthogonal projection](../lean/Conway99/CommutatorLift.lean) onto $H$. Test whether $m=716$ requires $`\|X-zFX\|^2<(191/200)\|X\|^2`$ for every nonzero $X\in H$. A single violating matrix in every hypothetical graph would give 715. A lower bound for this error on a subspace would count its dimension toward 550. The [existing scalar calculation](derivations/higher_order_rank.md) uses other operators. The prior checks for projected marks found no such bound.

**Prisms and the square dimension, 1 January 2027.** Keep the same unrestricted [Problem 2](https://oeis.org/A248380/a248380.pdf), the rational dimension $m$ and the unordered prism count $P$ below. Determine for every $290\le m\le716$ which $P$ pass the grid, period and weighted moment inequalities together. The [crossing bound](https://github.com/mxym/math/blob/dbeb57e1a76de9fb370fa9bbc326389211f6bef1/research/conway-99/progress/2026-12-20-crossing-bound-1641/README.md) restricts $P$ alone. The local [grid trade](archive/grid_trade.md) allows 849 and the [endpoint tests](mixed_test.md) constrain $m=290,716$. Use the same coincidence count in [the grid estimate](../lean/Conway99/CoincidencePrisms.lean) and [the bent returns](../lean/Conway99/BentReturns.lean), then eliminate the period and edge dimensions. A bound below 839 throughout would improve the reported count. Conversely, construct simultaneous scalar witnesses to identify where further graph information is needed. The searches above and the follow-up search for prism counts and square-space ranks found no matching projection. The comparison gives no priority claim.

**Grid witnesses, 1 January 2027.** For the same graphs, [the detection rank](../lean/Conway99/BalancedWitnesses.lean) is at least $g-1$. Measure its complement inside the symmetric rational square tests after removing the basic tests. Let $q$ be the dimension of that complement. Test the identity $m+k=298+q+r$ for detection rank $r$ and the implication $P\ge839\Rightarrow 48\le r\le60$. This would specify the rank range left by the [grid and uncovered-square bounds](../lean/Conway99/PrismBounds.lean) and a necessary lower bound on $q$ for $m\ge450$. The comparison above found no such joint statement.

### Pairs and labels, 1 January 2027

[Pairs, squares and the integral face complex](face_complex.md) studies what changes when the endpoint operators retain the distinction between edges and nonedges and the two diagonals of a square. The main counting questions are the prism moment on triangle weights and the nullity on signed diagonals. For a finite simple graph with parameters $(n,d,1,2)$ the integral question asks which nonedge gradients occur as $[A,Y]$ for a symmetric hollow face matrix $Y$. At 99 the lifting question compares the signed and commuting square lattices at every power of two. No automorphism is required.

* [Audenaert, Godsil, Royle and Rudolph](https://arxiv.org/pdf/math/0507251#page=9) give cospectrality of the ordinary symmetric squares of strongly regular graphs with the same parameters. [Smith, Section 2.3](https://arxiv.org/pdf/1103.0262#page=4) places endpoint operators and coordinate permutations in the larger framework of extensions of cellular algebras. The [pair moment](face_complex.md#reading-prisms-without-finding-any-prisms) retains a degree mask between moves. The decomposition into vertex pairs and joint matrix operations already have a literature.
* The two polynomial factors occur in [the monogenic bimodule resolution, Theorem 2.1](https://arxiv.org/pdf/math/0702390#page=5). [Critical group work on strongly regular graphs](https://arxiv.org/pdf/1910.07686#page=2) concerns the graph Laplacian. This question concerns the elementary divisors of two different maps on square weights. [Kempton, Münch and Yau, Theorem 6.1](https://arxiv.org/pdf/1710.01264#page=12) compare path homology with cycles modulo triangles and squares in characteristic different from two. The [local binary calculation](archive/surface_cohomology.md) and [gradient argument](triple_defects.md) precede the present integral comparison.
* [Davis and Codex](https://itsdavis.com/solved-conjectures/results/conway-99-transport/holonomy/primitive/) define the cyclic transport used in the fixed-point counts. The [earlier flag moves](archive/flag_moves.md) and [matching calculation](derivations/triangle_columns.md#counting-the-longer-links-by-comparing-three-matchings) are also relevant. [Djematene's paper](https://github.com/amazing-source/strongly-regular-graphs-research/blob/main/papers/srg243_eight/srg243_eight.tex) gives eight graphs on 243 vertices and asks if every graph in the parameter family has a ternary affine realization. The [ternary square map](face_complex.md#ternary-labels-and-the-affine-question) sends a line label to the signed failure of the parallelogram equations. It does not construct a nonconstant line label.

**Identification of the algebra, 1 January 2027.** In characteristic zero the two endpoint moves and the three pair-type projections generate the [Jaeger algebra](face_complex.md#the-jaeger-algebra) $`\mathcal J_4`$ of the graph's association scheme. [Godsil, Section 23.3](https://www.math.uwaterloo.ca/~cgodsil/quagmire/linalg2/pdfs/LA2.pdf#page=255) and [Guo, Section 5.3.2](https://euclides.ugent.be/fgaf/resources2023/notes/FGaF2023-complete-lecture-notes.pdf#page=40) give the generators. [Smith, Section 5.5](https://dspacemainprd01.lib.uwaterloo.ca/server/api/core/bitstreams/0cf7c8db-05e5-4c54-bb18-b10d8cacbde0/content#page=101) studies the two-particle interpretation and [Section 5.5.4](https://dspacemainprd01.lib.uwaterloo.ca/server/api/core/bitstreams/0cf7c8db-05e5-4c54-bb18-b10d8cacbde0/content#page=115) reproduces a 1993 note by Jaeger. The [ordered-pair prism trace](face_complex.md#the-prism-trace-in-the-jaeger-algebra) is a paper calculation in that representation. The prior works checked here do not identify the particular signed integral map modulo nonedge gradients or its ternary recovery theorem. Priority for these statements remains unestablished.

Three comparisons refine the scope of the calculation.

* The [two fourth moments](face_complex.md#two-measurements-of-the-same-four-lines) are for square by triangle incidence and for the remaining triangles at the endpoints of a nonedge. Their weighted sum is fixed. The [vertex trace](face_complex.md#which-vertex-directions-carry-the-prism-count) reads the same $P$ after multiplying the first incidence by the triangle by vertex matrix. The two traces alone give one independent count.
* [`ternary_transport`](../lean/Conway99/TernaryTransport.lean) gives $[A,\partial z]=(d-4)\nabla_F z$ for every triangle label over $\mathbb F_3$. Among the five nontrivial parameter pairs listed in Djematene's introduction, the coefficient is nonzero only at $(99,14)$. The [converse there](face_complex.md#the-converse-test) requires the commutator equation. Whether $K\partial z=0$ alone gives a triangle label at 99 remains open.
* The [integral map on signed squares](face_complex.md#an-integral-test-for-all-three-primes) takes the two endpoint equations together and quotients the difference by nonedge gradients. [`signed_gradient_annihilator`](../lean/Conway99/SignedGradient.lean) gives $2(d-2)(4d-7)X=0$ over every commutative ring. Under the opposite-sign condition [`signed_exponent`](../lean/Conway99/SignedExponent.lean) gives $6(4d-7)X=0$. The Smith factor argument is on paper. At 99 the missing step for Djematene's first question is to force nonzero 3-primary torsion in this particular cokernel. A rank bound on one component alone leaves that step open.

The comparisons above identify existing constructions and the precise tests to check. The searches did not establish priority for the combined statements or resolve the affine question. The [period equality at 99](period_pairing.md) and the [upper endpoint](endpoint_rigidity.md) remain separate claims. At $m=716$ the new graph inequality excludes the previously allowed scalar value $P=451$.

### Jaeger algebras and Conway 99, 1 January 2027

**Containment question.** For every graph with parameters $(99,14,1,2)$, can an element of the Jaeger algebra in Godsil's definition agree with diagonal exchange on all symmetric nonedge arrays? The [cylindric relation](face_complex.md#the-jaeger-algebra) places this operation in the cellular 2-extension. That inclusion alone leaves the question open. A test is to restrict both operators to the symmetric nonedge arrays satisfying $AX=XA=3X$, where every Jaeger generator acts by a scalar. Separating them there would identify precisely which additional operation the signed square construction requires.

The converse construction asks whether one entrywise product of **operator matrices** suffices. For edge and nonedge masks $P_E,P_F$, form $B=P_F L P_E R P_F$ and its transpose on ordered pairs. Test $C=B\circ B^t$ and $8P_-=C^2-2C$ for the rational signed projection $P_-$. The entrywise product requires both orders of the two moves to pass through an edge. Compare with [Smith, Definition 6 and Lemmas 5–6](https://arxiv.org/pdf/1103.0262#page=4).

**Answer.** [`jaeger_exchange_separation_over`](../lean/Conway99/JaegerAlgebra.lean) rules out agreement even on the rational test space embedded in any field of characteristic zero. [`square_schur_transpose` and `square_schur_projection`](../lean/Conway99/SquareSchur.lean) give the one-product construction over the rationals. The [cellular closure](face_complex.md#the-cellular-closure) is known. [Godsil, Sections 31.4–31.5](https://www.math.uwaterloo.ca/~cgodsil/quagmire/algebras/working/coherent.pdf#page=9) describes the 2-extension and the Jaeger algebra side by side. The distinction here concerns which square operators already belong to the smaller algebra.

The prior-work comparison looks for the same operators even when authors use different terminology. It checks for left and right adjacency multiplication on the same pair arrays together with the three pair-type projections, the [prism trace](face_complex.md#the-prism-trace-in-the-jaeger-algebra) and the [signed map modulo gradients](face_complex.md#an-integral-test-for-all-three-primes). Searches by name and parameters on arXiv, journal sites, OpenAlex, Crossref and GitHub found no earlier identification of the full signed system with this extension or a separation for these parameters. This search does not establish priority.

| Source | Overlap and scope |
| --- | --- |
| [Natal and Al-saadi, version 2, Theorem 2](https://arxiv.org/pdf/2610.16266v2#page=4) and [Thakkar and Severini, Section 2.3](https://arxiv.org/abs/2608.11211) | Fix a vertex and study the 84 nonneighbors. The former gives the spectrum there. [Eriksson, Sections 2–3](https://zenodo.org/records/25660448/files/ARR-2026-5H6Y25BQY093MBNW-v1.pdf#page=4), a separate preprint on Zenodo, explicitly studies Terwilliger spaces and an association scheme on those 84 labels. |
| [Petro and Phillips, Discrete Mathematics](https://www.sciencedirect.com/science/article/pii/S0012365X25004704), [arXiv Lemma 3.14](https://arxiv.org/pdf/2502.17845#page=17) and [application](https://arxiv.org/pdf/2502.17845#page=28) | The vertex by triangle incidence is our $H^t$. It determines the spectrum of the 231-vertex triangle intersection graph. Our trace also inserts square by triangle incidence. |
| [Ducey et al., Journal of Combinatorial Theory A](https://www.sciencedirect.com/science/article/pii/S0097316521000236), [arXiv Example 3.2](https://arxiv.org/pdf/1910.07686#page=9) | The critical group uses the vertex Laplacian $14I-A$. Its 3-primary part is $(\mathbb Z/9)^{43}$. In contrast the [Smith argument for](face_complex.md#a-test-modulo-nine) $`\Psi`$ bounds the exponent of the signed cokernel's 3-primary part by three. This distinction is a paper deduction. |
| [Reimbayev, e-Journal of Analysis and Applied Mathematics](https://ejaam.org/articles/2024/10.62780-ejaam-2024-001.pdf), [six vertices](https://arxiv.org/abs/2508.03377) and [seven vertices](https://arxiv.org/abs/2608.19410) | Counts of small induced subgraphs for the parameter family. The six-vertex counts are especially relevant to prism comparisons. |
| [Makhnev and Minakova](https://www.mathnet.ru/eng/dm144), [Crnković and Maksimović](https://cdm.ucalgary.ca/article/download/62323/54015), [Cesarz and Woldar](https://alco.centre-mersenne.org/item/10.5802/alco.418.pdf) and [Ishida, Section 8.4](https://arxiv.org/pdf/2606.29183#page=25) | Automorphism restrictions, orbit structures and spectral tests. The [Behbahani and Lam paper](https://www.sciencedirect.com/science/article/pii/S0012365X10003924) was accessible only through publisher excerpts. |
| [Davis and Codex, ordered edge transport](https://itsdavis.com/solved-conjectures/results/conway-99-transport/directed/) | The supported commutator equation $AX=XA$ on edges and the diagonal is a direct use of part of the same operator framework. The signed equations instead use nonedges and allow $AX-XA$ to be a gradient there. |

The inspection included full-text searches for Jaeger, Terwilliger, two-particle formulations, Schur multiplication and commutators, followed by checks of the relevant definitions and results. The arXiv and journal versions of the same work count as one source of mathematical ideas. Additional search hits included [Keramatipour](https://arxiv.org/abs/2604.23037), [Baker](https://arxiv.org/abs/2610.22299) and [Osorio et al.](https://arxiv.org/abs/2610.30142). No computational searches in these papers were run. Some databases limited access, including Semantic Scholar and Zenodo search.

### Ternary fixed spaces, 1 January 2027

The [lattice graphs](https://aeb.win.tue.nl/drg/graphs/Hamming.html) and
the [folded 5-cube](https://aeb.win.tue.nl/drg/graphs/Clebsch.html) give
constructed comparisons outside $(\lambda,\mu)=(1,2)$. The
[fixed-space calculation](graph_families.md#fixed-vectors-outside-the-triangle-parameters)
uses $P_-[A,\cdot]^4P_-$ over $\mathbb F_3$ and tests separately whether
its fixed vectors satisfy $AX+XA+X=0$. The established constructions
supply fixed vectors. They supply no nonzero simultaneous solution of
these two equations. The [criterion for](graph_families.md#what-a-simultaneous-solution-would-require) $`\mu=2`$
assumes a graph with unique diagonal exchange and gives no existence
theorem. The derivations are on paper and the checks are outside Lean.

### Cubes and partial quadrangles, 1 January 2027

The [construction question](cube_algebras.md) concerns the actual
cellular 2-extension over $\mathbb C$, its distance-two exchange
operation, and the fixed space of the explicitly reduced operator
$P_-[A,\cdot]^4P_-$ over $\mathbb F_3$. Compare
[Smith, Definition 6 and Lemma 5](https://arxiv.org/pdf/1103.0262#page=4),
[Gijswijt, Mittelmann and Schrijver on the binary pair centralizer](https://arxiv.org/pdf/1005.4959#page=4)
and [Cai et al. on Hamming schemes and Cartesian products](https://arxiv.org/pdf/2411.02689#page=3).
The constructions of the graphs are classical. The comparison asks which
parts of the signed equations they realize. It changes no bound at 99.

**Folded 5-cube labels, 1 January 2027.**
[Natal and Al-saadi](https://arxiv.org/pdf/2610.16266#page=2) give the
189 required edges at a root and study the outer spectrum.
[Gavrilyuk and Koolen](https://arxiv.org/abs/1511.09435) use rank-one
differences for the bilinear forms graph. The [label comparison](cube_algebras.md#realizing-the-squares-at-one-root)
minimizes the number of longer required edges after quotienting by the
five column permutations. The [ternary coordinates](cube_algebras.md#two-sets-of-99-ternary-vectors)
and [rank of the block indicators and neighbour sums](cube_algebras.md#neighbour-sums-on-the-seven-blocks)
are paper calculations. The latter uses the integral block identities
from the graph parameters and applies to any choice of Fano labelling.
The comparison supplies no adjacency rule on the outer 84 vertices.
No priority claim is made.

**Outer triangles, 1 January 2027.** The [completion question](outer_triangles.md)
fixes the 189 edges and asks for 504 more satisfying the integral
common-neighbour identities. [Horton's index-two design](https://unbscholar.dspace.lib.unb.ca/server/api/core/bitstreams/70c32503-bd00-407c-b545-1aa2ee60a76b/content#page=2)
suggests assigning multiplicities to matchings of eight points.
[Gross and Tucker](https://www.sciencedirect.com/science/article/pii/0012365X77901315)
give the permutation-cover formalism. The [one-factorizations of six points](https://linear.pugetsound.edu/eagts/section-19.html)
control the returns when all pairs of axes give grids. For an equitable
partition into 21 cells, [Nebe's root lattice table](https://www.math.rwth-aachen.de/homes/Gabriele.Nebe/talks/lat1op.pdf#page=13)
and the [skew Room square of side seven](https://cpb-us-w2.wpmucdn.com/sites.udel.edu/dist/d/5653/files/2017/02/RamanujanChapterHFiniteFields-wog9la.pdf#page=82)
give a different approach to the sums over cells. The two fixed lifts
fail different individual equations. The exclusions are on paper,
with no claim of priority.

**Completion and the spectral Moore bound, 1 January 2027.**
[Thakkar and Severini, Section 2.3](https://arxiv.org/pdf/2608.11211#page=3)
give the two remaining common-neighbour conditions for the rooted
problem. [Natal and Al-saadi, equations (3) and (4)](https://arxiv.org/pdf/2610.16266#page=3)
write the quadratic and linear block equations.
[Baker, Sections 1.3–1.5](https://arxiv.org/pdf/2610.22299#page=4)
gives the split into 7, 84 and 140 triangles. The reduction and
the triangle counts have explicit precedents, independently of
the cellular 2-extension.

[Cioabă, Koolen, Mimura, Nozaki and Okuda, Theorem 6.3](https://arxiv.org/pdf/2009.03022#page=11)
give the general spectral bound and equality criterion for regular
uniform hypergraphs. [Specializing to seven triples per point](outer_triangles.md#the-spectral-moore-bound)
gives $h(7,3,3)\le99$, with equality equivalent to Conway existence.
For comparison, [Berlekamp, van Lint and Seidel](https://www.sciencedirect.com/science/article/pii/B9780121894207500128)
construct the 243-vertex example from the perfect ternary Golay code.
[Azarija and Marc](https://www.sciencedirect.com/science/article/pii/S0024379518303458)
establish nonexistence for $(75,32,10,16)$ using induced structures
and star complements, a different completion method. The
[quantitative gap on the 84 outer vertices](outer_triangles.md#a-gap-for-failed-completions)
is a paper calculation under the step 7 hypotheses. No priority claim
is made for the specialization or gap.

**Fermionic formulation, 1 January 2027.**
The [outer spectral projector](../lean/Conway99/SecondNeighborhood.lean#L337)
for an existing graph also defines a change of variables on real
step 7 solutions. [Gigena, Di Tullio and Rossignoli](https://arxiv.org/pdf/2001.03570#page=2)
give the Slater determinant occupation rule. [Equation (3) on ensemble
representability](https://arxiv.org/pdf/1603.04634#page=3) gives
the occupation interval. [Botero and Reznik](https://arxiv.org/pdf/quant-ph/0404176#page=2)
describe mode pairs in fermionic Gaussian states. [Google AI Quantum
and collaborators, Appendix E](https://arxiv.org/pdf/2004.04174#page=17)
give the idempotent approximation problem and McWeeny iteration.
[Crampé, Guo and Vinet](https://arxiv.org/pdf/2008.04925#page=7)
restrict correlation matrices to distance shells in a given graph.
[Free fermions on Hamming graphs](https://arxiv.org/abs/2212.09158)
give another forward construction of these correlations.
[Barg et al., Theorem 1.2](https://arxiv.org/pdf/1402.3521#page=2)
give a separate relation between tight frames and strongly regular
graphs. None of these results supplies the simultaneous [site
inequalities on the parent kernel](outer_triangles.md#a-reversible-change-of-variables).
The [weighted construction and its obstruction](outer_triangles.md#explicit-real-lift-with-prescribed-cell-sums)
are paper calculations. The source comparison establishes no priority.

**Rational planes, 1 January 2027.** At any root of the same graph,
study orthogonal splittings of the real kernel of the unsigned
parent incidence. The [Frontier Atlas calculation](https://github.com/piatra-institute/frontier-atlas/blob/main/mathematics/03_conway_99_graph/01_baseline/chat.md)
already gives the integral rank-40 projection scaled by 105 with
a prescribed alphabet. [Berget et al., Section 2](https://www-users.cse.umn.edu/~reiner/REU/line_crit.pdf#page=4)
relate primitive orthogonal complements to discriminant groups.
[Aka, Musso and Wieser](https://arxiv.org/abs/2103.05163) study
simultaneous distribution of rational subspaces and lattice shapes.
The [two-denominator test](outer_triangles.md#two-integral-projections)
asks for one splitting at a prescribed determinant.

In the OpenAI arithmetic tensor curve series, [Paper VII](https://github.com/openai/math/blob/main/preprints/The-arithmetic-tensor-curve-December-30-2026/VII/paper.tex)
concerns cuspidal automorphic representations. Its
[Lean statement](https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/Langlands/Challenges/GrandRiemannHypothesis.lean)
uses zeros of Euler products. The [height of a tensor in I](https://github.com/openai/math/blob/main/preprints/The-arithmetic-tensor-curve-December-30-2026/I/paper.tex#L1162-L1171)
and [line modifications in VII.A](https://github.com/openai/math/blob/main/preprints/The-arithmetic-tensor-curve-December-30-2026/VII.A/paper.tex#L1848-L1873)
give the operations used in the [index calculation](outer_triangles.md#a-modification-at-seven).
The [balance criterion](outer_triangles.md#independent-lifts-and-a-balance-test)
uses one common totally isotropic subspace over the field of seven
elements. The target is a choice for which the expected row totals
have range at most six. No Riemann hypothesis is a premise. The
spectral determinant estimate, Golay comparison, rounding and
lattice arguments are paper calculations without a priority claim.

**Seidel words, 1 January 2027.** The [order-99 row](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html)
still lists the problem as open. For the standard
[Seidel matrix](../lean/Conway99/PrismRank.lean#L23), the
[rank bound](../lean/Conway99/ResidueLattice.lean#L84) concerns its
image. The [centered dual calculation](outer_triangles.md#a-restriction-on-the-dual-code)
concerns the minimum Hamming weight in its kernel intersected with
the sum-zero subspace over $\mathbb F_7$. This differs from the
[norm bound for integral eigenvectors](../lean/Conway99/EigenVectors.lean#L235).
The [33 words](outer_triangles.md#a-partial-family-of-33-words)
use the [triangle decomposition](exterior_squares.md#setting) and
a one-factorization of six labels. The rejection of that pattern
does not exclude arbitrary wing incidences. These calculations are
unverified in Lean. No priority claim is made.

**Equiangular sign vectors, 1 January 2027.** The
[symmetric Seidel certificate](https://github.com/YesterdaysLemon/conway-99-research/blob/main/CONJECTURE.md)
gives the Gram identity with the opposite overall sign convention.
The [integer vector question](outer_triangles.md#equiangular-sign-vectors)
omits symmetry, the row sums and the signs of the inner products.
The aim is to bound the number of such vectors by 97. The argument
from 98 uses the signed maximal minors. The
[two-point calculation](outer_triangles.md#a-limit-of-the-two-point-bound)
uses Walsh characters on the shared coordinates. Compare the
[Krawtchouk inequalities of the Delsarte method](https://www-id.imag.fr/Laboratoire/Membres/Naddef_Denis/files/PourOlivier/Gijswijt.pdf#page=9)
for an ordinary code. The comparison with a [finite-field frame
of size 100](graph_families.md#the-comparison-on-100-vectors)
concerns a different vector system. These are paper arguments.

**Completion from sign vectors, 1 January 2027.** For the same
[unrestricted question](../lean/Conway99/MathlibStatement.lean#L95),
test whether 88 integer vectors of length 99 with one zero each,
all other entries signs and pairwise absolute dot products 49 already
force a graph. The [69-row theorem](https://github.com/andrew-buchanan/Conway99/blob/d951b0000eff6ffeb146dd770370ba32f788965d/notes/rows69.html)
bounds the number of completions of given labelled adjacency rows.
Here existence of a completion is the issue. Extend a symmetric partial
isometry over the rationals, then bound the support of the nonintegral
entries by counting contacts with its complement. The
[symmetric Seidel identity](https://github.com/YesterdaysLemon/conway-99-research/blob/main/CONJECTURE.md)
already gives the reverse implication. The [parameter table](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html)
still lists order 99 as undecided. The remaining target is to construct
such a family or exclude it without any automorphism hypothesis. No
priority claim is made.

**Short words, 1 January 2027.** [ProofAtlas, “Self-orthogonal Seidel code constraints”](https://www.proofatlas.ai/collaboration/conways-99-graph-conjecture/)
reports distance at least nine and stability under deleting eight
coordinates for the row code. For every hypothetical graph compare
the kernel of $S=I+2A-J$ over $\mathbb F_7$, its centered part, and
the row code contained in that part. The [paper calculation](outer_triangles.md#short-dependencies-over-seven)
uses exterior vertices with one or two contacts and the two integral
eigencomponents of a centered lift. It gives the grid and prism
descriptions for the two kernels and distance at least 14 for the
row code. These are necessary conditions. No incompatibility with
the global rank bounds has been established.

**Combining distance and completion, 1 January 2027.** Keep the
[unrestricted existence question](../lean/Conway99/MathlibStatement.lean#L95).
For $S=I+2A-J$ over $\mathbb F_7$, test whether the
[row distance argument](outer_triangles.md#the-row-code-has-minimum-distance-at-least-fourteen)
and the [rank ceiling](../lean/Conway99/ResidueLattice.lean#L84)
can force existence or a contradiction from a basis of sign columns.
The [reported deletion stability](https://www.proofatlas.ai/collaboration/conways-99-graph-conjecture/)
concerns a graph already satisfying every pair count. The
[88-column proof](outer_triangles.md#completion-from-88-vectors)
assumes the ordinary dot products. Here interpolate a symmetric
matrix over the finite field, then use the distance of differences
of its rows and an orthogonal projection over the reals to control
the integer counts that differ by multiples of seven.
The [87-vector completion proof](extension_87.md) has no modular
test on the missing columns. The
[interpolation proof](seidel_completion.md) has such a test. It gives
a gap between 693 and 945 positive pairs under the additional sign
and distance conditions. The [determinant proof](seidel_completion.md#a-determinant-criterion-on-44-columns)
uses the discriminant of the primitive lattice of a prescribed span.
None of these paper calculations decides the existence of the initial
columns or claims priority.

**Partial columns, 1 January 2027.** For the same
[unrestricted problem](../lean/Conway99/MathlibStatement.lean#L95),
let $M$ be the [maximum number of one-zero vectors](outer_triangles.md#equiangular-sign-vectors)
with pairwise absolute inner product 49. Determine whether the
[87-column threshold](extension_87.md) can be lowered and construct
larger families satisfying the distance condition over $\mathbb F_7$.
[Brouwer's table](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html)
lists the parameters as undecided. Try bordering an affine-plane
matrix and use [Brouwer and Schrijver's affine blocking theorem](https://ir.cwi.nl/pub/9858/9858D.pdf)
to bound the weight of each word. A nonextendible family would bound
how far any automatic completion argument can go.

The [51-column family](conference_columns.md) has
[distance at least 17](conference_distance.md) and is maximal under
inclusion. The [76-column criterion](column_weights.md#an-equivalent-construction-on-76-columns)
uses an integral span condition. Its triangular sufficient pattern
has the successive unique-neighbour rule of the
[AIM Minimum Rank Group, Definition 2.1](https://draganstevanovic.wordpress.com/wp-content/uploads/2012/09/published-version2.pdf#page=5).
Here the graph equations propagate whole columns and the process
needs to reach only 87 positions. No priority claim is made.
The [fractional row](fractional_rows.md) and
[modular interpolation](modular_signs.md) arguments leave the
unconditional threshold at 87.

**Construction from a grid, 1 January 2027.** The target is a real
$99\times76$ sign matrix with one zero per column, Gram matrix
$49(I+J)$, and eleven coordinate rows in the integral row span of
the normalized $76\times23$ incidence block. This would give the
[unrestricted graph](../lean/Conway99/MathlibStatement.lean#L95)
by the [76-column criterion](column_weights.md#an-equivalent-construction-on-76-columns).
[Brouwer's table](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html)
still lists order 99 as undecided. [Davis and Codex, Grids at a point](https://itsdavis.com/solved-conjectures/docs/conway-99-crossings/proof/)
use the unique grid neighbour of each exterior vertex. Here use
the nine sets of ten thus obtained, and factor the pair equations
inside each set by four spanning graphs of degree two. An obstruction
using this partition would need a separate argument for graphs
without a grid.

### Adjacency from the pair algebra, 2 January 2027

The [locked graph problem](../lean/Conway99/MathlibStatement.lean#L95)
is undecided in [Brouwer's table](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html).
For the [folded cube](cube_algebras.md#antipodal-folding), ask whether
its 99 basis relations can carry that adjacency by a rule invariant
under all relabellings preserving the multiplication table, or as an
operator generated by left and right multiplication with arbitrary
coefficients. Either construction would give a graph. To test them,
use conjugation by the coordinate exchange on ordered pairs and the
two-sided ideal annihilating the constant vectors on the fibres.
[Smith, Lemma 5](https://arxiv.org/pdf/1103.0262#page=4) gives the
cylindric relations. The [involution theorem](../lean/Conway99/Involutions.lean#L814)
controls the number of fixed vertices. The [previous label argument](cube_algebras.md#symmetry-of-the-99-labels)
counts the fixed multisets for one particular model. The issue here
is what the structure constants alone permit. No priority claim is
made. Searches were incomplete at Preprints.org, LeanSearch and DataCite.

[`folded_table`](../lean/Conway99/FoldedTable.lean#L288) excludes both
routes over the rationals. The [individual Schur masks](cube_algebras.md#adjacency-from-multiplication)
allow an arbitrary matrix to be encoded once its coefficients are supplied.

### Prior work on partial columns, 1 January 2027

The [85-column calculation](half_rows.md) concerns a nonintegral
rational completion with a connected graph of size-two supports.
**Both successful configurations on the fourteen omitted positions
already occur in public research notes.** To compare the matrices,
let $F$ be the rational block, $R=J/2-F$, and $y$ the balanced
sign vector on the omitted positions. In both cases $Dy=0$.
Extend $y$ by zero on the 85 prescribed positions. After changing
the eigenvalue on this line the vector has squared norm 14 and
is an integral eigenvector of the resulting graph.

* In the [even case](half_rows.md#the-seven-point-plane) the
  rational eigenvalue is $3$. The integral block $F-yy^t/2$ is
  the bipartite complement of the Fano incidence graph. The
  eigenvalue is now $-4$. [Davis, Short vectors and two maximum
  cocliques](https://github.com/1337isnot1337/conway-99/blob/586eca599579608bc98cd34aa9f94f818e124a9f/research/eigenlattices/shortest_vectors.md#L11-L15)
  identifies this configuration with two independent 22-sets
  intersecting in 15 points and obtains the same $2$-$`(15,3,2)`$
  design. [Baker, Table 1, row 7](https://arxiv.org/pdf/2610.22299#page=9)
  gives the $14+70+15$ partition and [Section 4](https://arxiv.org/pdf/2610.22299#page=19)
  proposes constructing the graph using that design. His
  [Section 3.5](https://arxiv.org/pdf/2610.22299#page=15) also
  gives the nine sets of ten surrounding a grid.
* In the [odd case](half_rows.md#two-triangles-on-each-side)
  the rational eigenvalue is $-4$. The block $F+yy^t/2$ has
  eigenvalue $3$. Within each seven-set it complements the
  positive edges of $E=R-I$, and the negative edge of $E$ becomes
  the sole edge between sets. In [Yongxian Zhang's seven-set
  description](https://github.com/mxym/math/blob/df03536644bd0987a10ad6db1171e9ac10716ef0/research/conway-99/progress/2026-12-31-three-seven-shores-double-edges/README.md)
  the complement on each side has triangles $136$ and $245$,
  edges $14,23$ and path $5,0,6$. This is precisely the positive
  part of $E$ on that side. [Zhang's subsequent count](https://github.com/mxym/math/blob/df03536644bd0987a10ad6db1171e9ac10716ef0/research/conway-99/progress/2027-01-01-black14-prism-bank/README.md)
  relates the number of these eigenvector lines to the number
  of prisms.

The [symmetric Seidel certificate](https://github.com/YesterdaysLemon/conway-99-research/blob/main/CONJECTURE.md#L83-L89)
assumes a full matrix. [Buchanan and Codex](https://github.com/andrew-buchanan/Conway99/blob/main/notes/rows69.html#L61-L65)
bound the number of completions of 69 prescribed adjacency rows,
allowing zero completions. [Zhang's four-row reconstruction](https://github.com/mxym/math/blob/df03536644bd0987a10ad6db1171e9ac10716ef0/research/conway-99/progress/2026-12-20-four-wing-row-seeds.md)
starts with fixed exterior and wing data. The sources checked
did not establish automatic extension of [87 arbitrary compatible
sign lines](extension_87.md), the [76-column integral row-span
criterion](column_weights.md#an-equivalent-construction-on-76-columns)
or the derivation of the two cases above from [connected size-two
supports](half_rows.md#connected-supports-of-size-two). This is
a comparison of statements, without a priority claim.

The separate [realization question](diamond_realization.md) asks for a
diamond-free graph with parameters
$`(1176,50,4,2)`$ ([source](https://aeb.win.tue.nl/graphs/srg/srgtab1151-1200.html)).
The parameter table has a question mark even without the diamond
restriction. The [partial quadrangle equivalence](https://arxiv.org/pdf/1303.0473#page=3)
turns this into an incidence problem. Test the group constructions from
the cube calculation and then retain the incidence constraints without
a group action. The statements in both notes are paper arguments.

### What a prism bound can prove

Let $N_m$ count unordered pairs of disjoint triangles joined by exactly $m$ edges. A prism contributes one pair to $P=N_3$. In the cited crossing notes $n$ or $n_3$ often means $`N_2`$. Use $N_2+3P=4158$ before comparing bounds. Zhang's [older result](https://github.com/mxym/math/blob/main/research/conway-99-involution/uncovered-squares/README.md) gives $N_2\ge1605$ ($P\le851$). The [20 December update](https://github.com/mxym/math/blob/dbeb57e1a76de9fb370fa9bbc326389211f6bef1/research/conway-99/progress/2026-12-20-crossing-bound-1641/README.md) gives $N_2\ge1641$ ($P\le839$). Its computational dependencies have not been independently replayed here.

Each prism contributes one partner to each of two triangles. Thus $\sum_L d_L=2P$ over 231 triangles. At $P\le808$ some $d_L\le6$ and at $P\le115$ some $d_L=0$. These are averaging consequences. Neither local condition has been shown impossible. At $P=0$ the partner sets are empty and the [deletion formula](archive/prism_kernel.md) reads $0=0$. The graph would have no grids and all 2079 squares would be uncovered, consistent with the [prism moment inequalities](archive/prism_moments.md).

**Limit of the current proof.** [`Conway99.Cells.prism_range`](archive/grid_trade.md#exact-range-of-the-three-inequalities) shows that the three inequalities used in `prism_cap` allow integer counts for every $P$ from 0 through 849. The [joint projection](prism_profile.md#exact-scope-of-the-converse) adds period dimensions, the shared coincidences and both weighted tests. [`prism_rectangle`](../lean/Conway99/PrismProjection.lean) gives the same full interval for exactly $344\le m\le714$. These witnesses do not construct graphs.

No positive general lower bound on $P$ was found in this review. [The C1 project](https://github.com/amazing-source/conway99-c1/blob/18d4c08187065dbde2c0707c5364734ee64c67de/notes/99_VERROU_BOULES_DE_DROITES.md) describes why its local tests leave zero possible. [Zhang's cube inequality](https://github.com/mxym/math/blob/3d2ce621c392e47246540d39a83c8283016c5305/research/conway-99/progress/2026-12-27-cube-prism/README.md) imposes an additional restriction there. Before pursuing another upper bound $P\le b$, identify an independent reason forcing $P>b$ or a contradiction that covers the whole interval including zero.

### What the transfer results leave open

[Spanning](archive/crossing_span.md) allows the orientation to vary. [Simultaneous crossings](archive/simultaneous_crossings.md) give at least 27 separate single-triangle changes from one orientation, without guaranteeing that those triangles form a basis. [Weighted transfer](archive/weighted_basis.md) achieves independent inputs on a chosen basis when the outside weights are sufficiently small. It does not establish this at unit weights. Even there, 54 outputs in a space of dimension 44 must satisfy at least ten relations. [Independence on any three pairs](archive/forest_transfer.md) restricts their support but does not prevent longer relations.

The search found no exact match for the quantitative transport, [binary basis and forest](archive/binary_bases.md), weighted transfer or prism deletion statements. Priority remains unverified. This comparison used the linked sources, repository histories, arXiv, Zenodo, HAL, DataCite, Figshare and citing-paper searches on OpenAlex and Semantic Scholar. Preprints.org denied direct access. The comparison reflects the sources accessible on the date above.

## Source record

The [full comparison](archive/source_record.md) keeps the primary references, search dates, unrefereed claims and formal statements. This is a dated literature record. Refresh it before claiming priority or starting a new proof under the [repository rules](../../AGENTS.md).

### Commuting pairs, 30 December 2026

The [local calculation W1–W2](derivations/commuting_pairs.md) concerns every root of every graph in the locked problem. For the rational fixed space of [squareChannel](../lean/Conway99/ChannelSpace.lean), restrict to matrices vanishing on the closed neighborhood columns. The target is dimension at least $2m-1011$ and injectivity of any exterior diagonal selection by reduction modulo two. The approach counts the row and column constraints on the allowed boundary positions. The sparse commuting matrices in the Davis comparison above have different support. A dimension ceiling of 90 at one root is still needed for $m\le550$. This is a local formalization project. Some searches were incomplete, including rate limits at Zenodo and Semantic Scholar and denied access at Preprints.org.

**One-root target, 30 December 2026.** For every finite graph with Mathlib parameters $99,14,1,2$, find some root $x$ with $w_x=\dim_{\mathbb Q}\mathcal W_x\le90$ in [W1](derivations/commuting_pairs.md). This would give $m\le550$ even in the asymmetric case. [Brouwer's table](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html) still lists existence as open. W1 and exterior injectivity are in Lean. W2 leaves the rank hypothesis open. Analyze residues of the supported differences modulo powers of two, retaining the zero columns at every level. The [triangle lift](diagonal_lifts.md) uses other supports. The [Davis catalog](https://github.com/1337isnot1337/conway-99/blob/main/CONTENTS.md) and [Zhang directory](https://github.com/mxym/math/tree/main/research/conway-99/progress) yielded no matching statement in the searches. Access gaps include Semantic Scholar, Preprints.org, LeanSearch and Hexagon. No priority claim.

### Seidel signs, 2 January 2027

[Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) remains open in
[Brouwer's table](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html) and
[Prove2Me](https://prove2.me/theorems/7bc34ad9-a7f2-480e-ac84-4cfe4cd5042a).
The [finite-field identity](https://prove2.me/theorems/52256ae4-b362-4273-8348-bc537fea493f)
uses the opposite Seidel sign and gives square zero.
[ProofAtlas](https://www.proofatlas.ai/collaboration/conways-99-graph-conjecture/)
compares rank and distance restrictions. The [Davis catalog](https://github.com/1337isnot1337/conway-99/blob/main/CONTENTS.md)
and [Zhang's progress files](https://github.com/mxym/math/tree/df03536644bd0987a10ad6db1171e9ac10716ef0/research/conway-99/progress)
were checked for related short-vector work. The local notes on binary kernel words and
the centered lattice precede this work. The [one-zero condition](seidel_lifts.md) concerns
the entire kernel modulo seven, even with no prescribed coordinate sum.
An exclusion would still require an extra sign vector or another contradiction.

The repository's preprint, citation, problem and formalization searches
did not locate a resolution. Coverage was limited by rate limits or access
failures at Zenodo, Preprints.org, Erdős Problems, conjectures.io and parts
of Semantic Scholar. OpenAlex indexed follow-ups to related papers.
No priority claim is made.
