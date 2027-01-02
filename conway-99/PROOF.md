# Conway's 99-graph

**Open problem.** See the [prior-work comparison](docs/literature_status.md#before-starting-work) first. It separates existing results from local formalizations and records the remaining gaps in the [prism](docs/literature_status.md#what-a-prism-bound-can-prove) and [transfer](docs/literature_status.md#what-the-transfer-results-leave-open) arguments.

Problem 2 of Conway's [Five \$1,000 Problems (Update 2017)](https://oeis.org/A248380/a248380.pdf) asks whether there is a strongly regular graph with parameters $\mathrm{srg}(99,14,1,2)$: a $14$-regular graph on $99$ vertices in which every edge lies in exactly one triangle and every two non-adjacent vertices have exactly two common neighbours.

## Current bounds

**31 December 2026 · Open.** The repository gives $290\le m\le716$ for every hypothetical graph, including one with trivial automorphism group. Our next objective is $450\le m\le550$. Even that interval would leave existence open. A disproof by this route requires a lower bound strictly greater than an upper bound on the **same** dimension.

[Where to work](#where-to-work) · [Limits of the methods](#limits-of-the-methods) · [Paper arguments](#paper-arguments) · [Verification](#verification) · [File guide](docs/file_guide.md) · [Other results](#other-results) · [Detailed proofs](docs/archive/earlier_results.md#proof)

Let $A$ be adjacency. Assign one rational number to each of the 2,079 squares. Put that number on one diagonal and its negative on the other, symmetrically in a matrix $X$. Set the diagonal of $X$ and its entries on graph edges to zero. Every nonedge is a diagonal of exactly one square. We count the independent assignments satisfying one further equation.

$$
m=\dim_{\mathbb Q}\{X\text{ of this form}\mid AX+XA+X=0\}.
$$

See [squareSpace](lean/Conway99/ShiftTrace.lean). The 693 edges partition into 231 triangles. Each triangle supplies a rotation, and [these rotations are independent](lean/Conway99/SquareSplit.lean). Subtracting 231 measures the freedom left after removing them. The balanced space uses different equations.

| Space | Dimension | Source |
|---|---:|---|
| Mixed square matrices $m$ | $290\le m\le716$ | [`square_lower_eight`](lean/Conway99/EdgeEight.lean) and [`tip_ceiling`](lean/Conway99/TipCeiling.lean) ([note](docs/mixed_test.md)) |
| Primitive matrices for any triangle ordering | $59\le m-231\le485$ | [`tip_ceiling_bounds`](lean/Conway99/TipCeiling.lean) |
| Periods $p$ | $0\le p\le426$ | [`tip_ceiling_periods`](lean/Conway99/TipCeiling.lean) |
| Balanced square matrices $b$ | $51\le b\le856$ | Arithmetic consequence of [`balanced_periods`](lean/Conway99/BalancedPeriods.lean), [`distant_upper`](lean/Conway99/DistantRank.lean), [`boundary_kernel`](lean/Conway99/BoundaryRank.lean) and [`edge_eight`](lean/Conway99/EdgeEight.lean) |

The [period identity](lean/Conway99/BalancedPeriods.lean) $m+k=298+p$ makes the two targets equivalent to $152+k\le p\le252+k$. Here $k$ is the [edge kernel dimension](docs/dense_sets.md), with $0\le k\le8$. For comparison, the balanced identity is $b=67+p+p_0+\kappa-2k$, where $p_0$ measures the period radical and $\kappa$ the silent space. The estimates give $51+\kappa\le b\le848+\kappa$ with $0\le\kappa\le k$.

## Where to work

The priorities below reflect which missing results would change the bounds. Each proposed estimate must hold for every graph in the [locked problem](lean/Conway99/MathlibStatement.lean). A local test can use a different triangle or vertex set in each graph. No symmetry permits us to assume all choices are equivalent.

### 1. Force independent periods

**First milestone.** Prove $p>k$ to pass 298. For 450, construct at least $152+k$ independent period classes or prove an equivalent rank lower bound. Count independence after quotienting out the known relations.

- [Grid periods](lean/Conway99/GridPeriods.lean) give $p\ge g-1$ for $g$ grids. The [residue analysis](docs/few_grids.md) sometimes recovers the lost dimension. With $k\le8$ it gives [$m\ge320$ for at least 30 grids](docs/dense_sets.md). It leaves the case of few grids. Seek a source that is forced even when $g=0$. Do not assume grids span the periods or that a tight set exists.
- [Triangle stars](docs/line_stars.md) measure the period loads and then the closed periods in their kernel. [lineStar_lower](lean/Conway99/LineStarBounds.lean) gives $m\ge450$ if the two ranks sum to at least $152+k$. Prove a rank contribution independent of the loads. In the other direction, [lineStar_eleven and lineStar_three](lean/Conway99/LineStarBounds.lean) give $m+k\le550$ or $m+k\le438$ from injectivity on at most eleven or three vertices respectively. The rank and injectivity hypotheses remain open.
- [Period restrictions](docs/derivations/restricted_periods.md#removing-columns-of-periods) give a paper estimate $298+q-k\le m\le301+q-k$ for two triangles sharing a vertex. The next step is to bound the surviving dimension $q$ between $152+k$ and $249+k$. This $q$ differs from the quiet period dimension in [period splitting](docs/archive/period_split.md).

### 2. Bound binary dependencies at one triangle

The [binary identity](lean/Conway99/BoundaryTurnBalance.lean) is $2m+2\delta+\operatorname{rank}_{\mathbb F_2}T=1968$. Here $T$ measures the turning equations on squares and $\delta=m_2-m\ge0$ is the excess dimension in characteristic two. High binary rank gives a rational upper bound. A rational lower bound from this formula also needs control of $\delta$.

Fix a triangle. Its 36 exterior neighbors and the remaining 60 vertices determine the [active squares](docs/boundary_turns.md#a-graph-at-a-triangle). Let $K$ consist of binary dependencies supported there, with **all** turning equations imposed. Let $P$ consist of perimeters from edge weights supported on edges meeting the triangle or its 36 neighbors, with zero perimeter on inactive squares.

**Already in Lean.** [boundaryTurn_active_perimeters and boundaryTurn_quotient_bound](lean/Conway99/BoundaryTurnPerimeters.lean) give
$$
\dim P\le92,\qquad 2m+2\delta\le800+\dim(K/P).
$$
**Missing.** Bound the quotient at one triangle. The 92 controls only the specified image $P$. It gives no cap of 92 on $K$ or $K/P$. Try to recover the remaining classes from [exterior square readings](docs/boundary_turns.md#reading-only-exterior-squares), accounting for both the rank of the readings and their kernel.

Each row below is an independent sufficient condition. Lean proves the implications. The dimension estimates in the two right columns remain open. A dash means no threshold is being used here.

| Quantity to bound from above | For $m\le550$ | For $m<450$ |
|---|---:|---:|
| [Active dependencies before quotienting](lean/Conway99/BoundaryTurnSamples.lean) | $393+2\delta$ | $191+2\delta$ |
| [Classes modulo the specified perimeters](lean/Conway99/BoundaryTurnPerimeters.lean) | $301+2\delta$ | $99+2\delta$ |
| [Kernel after all 360 incidence readings](lean/Conway99/BoundaryTurnDependencies.lean) | $34+2\delta$ | — |
| [Kernel after one list of 120 readings](lean/Conway99/BoundaryTurnSamples.lean) | — | $71+2\delta$ |
| [Extra dependencies on 31 vertices spanning at most 56 edges](lean/Conway99/BoundaryTurnClasses.lean) | $309$ | $107$ |

A separate [exterior test](lean/Conway99/BoundaryTurnExterior.lean) gives $16m+16\delta+7r\le7464+8z$. Here $z$ counts dependencies with zero exterior readings **before** quotienting, and $r$ counts ordered adjacent pairs of fringe neighbors summed over the 60 outer vertices. It suffices to show $z\le168$ at one triangle for 550, or $8z+265\le7r+16\delta$ for a strict bound below 450.

The last row of the table uses a different support. The existence of such a sparse set is proved by `boundaryTurn_choice`. Its extra dependencies still need a bound. Combining **any** proof of $m<450$ with the lower target would rule out the graph. The present lower bound alone would require $m\le288$.

[Diagonal lifts](docs/diagonal_lifts.md) test which binary solutions lift to modulus $2n$. Let $d_n$ be the binary dimension of the residues of the **sum** of the two matrices in the lift system. With all exterior tests, [diagonalLift_uniform](lean/Conway99/DiagonalLiftTargets.lean) gives $m\le550$ if $d_n\le124$. With only $e$ selected tests, [diagonalLift_crossing](lean/Conway99/DiagonalLiftTargets.lean) gives $m<450$ if $2(e+d_n)\le295+r$. Bound the residual dimension for the same selection. Omitting tests can enlarge the kernel.

### 3. Recover the dimension from local data

| Route | What is available | What would move the bound |
|---|---|---|
| [Pair cuts](docs/pair_cuts.md) | [pairCut_dimension](lean/Conway99/PairCutRank.lean) gives $m=231+\dim\mathrm{pairCutFiber}(G,33)$. | Bound this constrained eigenspace between 219 and 319. Keep the extra linear constraints when using the cut matrix. |
| [Matched neighbor pairs](docs/neighbor_modes.md) | [neighborMode_axes_upper](lean/Conway99/NeighborModeTests.lean) tests the two adjacency eigenvalues separately. | For one root show that the dimension left after five pairs at eigenvalue 3 is at most 5, or after four pairs at $-4$ at most 24. Either gives $m\le550$. |
| [Three independent columns](docs/triple_columns.md) | On paper, two choices of third vertex give $296-d-d_u\le m\le292-d+h_c$. | Prove $h_c+d_u\le3$ independently. The common deficiency $d$ cancels. [Edge corrections](docs/triple_defects.md) must preserve the columns and square signs. |
| [Remainder modulo 2](docs/binary_remainder.md) | [binary_ceiling](lean/Conway99/BinaryRemainder.lean) gives $m\le648+q$ without traces. Here $q\ge1$ is the dimension of a space of binary matrices. | Prove $q\le67$ to improve 716. The law $X^2=X$ on that space would give $m\le675$ by [idempotent_ceiling](lean/Conway99/BinaryRemainder.lean). |
| [39 vertices](docs/outer_test.md) | The paper estimate is $h-15\le m\le h$ with additional scalar and column tests. | Establish $465\le h\le550$ for that exact system. The nullity of the bare 39 columns is a different quantity. |
| [Cubic relations](docs/square_syzygies.md#a-single-root-defect) | [squareSyzygy_free_balance](lean/Conway99/SquareSyzygyReducedFlat.lean) gives $99m+L_V=49896+D+C_V$ on 139986 triples. [squareSyzygy_flat_ceiling](lean/Conway99/SquareSyzygySavingTotal.lean) gives $D\le3863$. [squareSyzygy_defect_ceiling](lean/Conway99/SquareSyzygyDefectCeiling.lean) gives $99m+L_V\le54524+e$. On [70686 exterior triples](docs/square_syzygies.md#sampling-the-exterior-fields), [squareSyzygy_exterior_probes](lean/Conway99/SquareSyzygyExteriorProbe.lean) gives $99m+L_o\le41923+tm+\eta(w)$ for $t$ weighted sums. | Prove $L_V\le5444+D+C_V$ for $450$. For $550$ it suffices to bound the root defect $e\le24+L_V$ or find [one weight](lean/Conway99/SquareSyzygySavingTarget.lean) with $n+\eta_r\le250+L_V$. For $\lvert H\rvert=93$ [the exchange test](lean/Conway99/SquareSyzygyExchangeBounds.lean) gives $m<450$ if $\dim T_H+\rho_H\le2913+L_H$. Alternatively, [five exterior weights](lean/Conway99/SquareSyzygyExteriorLimits.lean) with $\eta(w)\le376+L_o$ suffice for $m<450$. |

The [three-column correction argument](docs/triple_defects.md#consequence-at-the-selected-third-vertex) gives a further warning on paper. Rotations alone miss at least nine dimensions at the selected third vertex. To reach the crossing target, find at least $6+h_c$ independent directions beyond those rotations.

## Limits of the methods

### Proved limits

Even eliminating the edge kernel only raises the lower bound to $298$. The wider of the two trace tests below cannot lower the upper bound past $450$. The bounds cannot cross by these means.

| Method | Proved limit |
|---|---|
| Improve only the cap $k\le K$ for $0\le K\le9$ | [`kernel_floor_iff`](lean/Conway99/KernelBarrier.lean) gives exactly $m\ge298-K$ as the strongest lower bound from the listed dimension constraints, even with both families of upper tests imposed simultaneously. |
| Refine ring counts and optimize the weights in [`gap_ceiling`](lean/Conway99/RunTotal.lean) | [`ring_limit` and `ring_threshold`](lean/Conway99/RankBarrier.lean) show that the smallest integer ceiling in the relaxed formula is $715$. |
| Better weights in [`mixed_test`](lean/Conway99/MixedTest.lean) with the counts now in Lean | On paper the best value is $716.95$, so [a new count is needed](docs/mixed_test.md#what-stops-the-method) for $715$. |
| Allow better cube and edge estimates under the [specified trace inequalities](docs/rank_barrier.md) | [`core_limit`](lean/Conway99/RankBarrier.lean) rules out any ceiling below $450$ from this formula. |

The [endpoint witness](lean/Conway99/KernelBarrier.lean) takes $k=K$, $p=p_0=\kappa=0$, $m=298-K$ and $b=67-2K$. These numbers satisfy all the tests above. They do not establish that a graph realizes them. To raise the lower bound above $298$ one must force $p>k$. To continue pursuing a contradiction in $m$, seek a structural constraint that excludes the witness or an upper argument outside the [two tested families](docs/rank_barrier.md).

**Changing the observation alone cannot close the gap.** For every linear observation, [observation_budget](lean/Conway99/ObservationBudget.lean) fixes the sum of hidden classes and observation loss at $m-231$. More columns can move dimensions between the two terms. To improve the total, prove an independent constraint on them. In particular, [rigidity_iff_nonexistence](docs/archive/observation_budget.md#what-each-route-requires) shows that forcing at most ten hidden classes at some edge in every graph is already equivalent to nonexistence.

### Open premises and failed shortcuts

| Tempting conclusion | What is missing |
|---|---|
| $m\le398$ from one triangle | [Missed periods](docs/archive/missed_periods.md) gives $m+k\le398+d_T$. Control the kernel $d_T$ of the observations before dropping it. |
| A large span of products forces a large square space | [Norton products](docs/archive/norton_products.md) leaves two intersection dimensions. The comparison examples show why the span alone is insufficient. |
| Binary solutions supply rational periods | The reduction may gain dimension. Control the loss or construct rational lifts. Keep [parity](docs/archive/parity_defect.md) and rational dimensions separate. |
| A local configuration or symmetry restriction settles existence | Read the [prism](docs/literature_status.md#what-a-prism-bound-can-prove) and [transfer](docs/literature_status.md#what-the-transfer-results-leave-open) gaps. A proof must cover asymmetric graphs. |

These gaps are open. Only the specified scalar methods above have the stated impossibility results. Follow the [working rules](AGENTS.md). Use structural deductions, avoid exhaustive search and keep comparison experiments separate from proofs.

### Trace estimates still needed

For a thin matrix $B$, the [Schur calculation](docs/derivations/higher_moments.md) controls the combined energy of the two nonedge projections of $ABA$. A bound on their sum does not bound the opposed part sharply without a lower bound on the equal-diagonal part. Another loss comes from discarding the off-diagonal block. For an orthogonal projector $P$ and a self-adjoint operator $K$,
$$
\|PK(I-P)\|_F^2=\operatorname{tr}(PK^2)-\operatorname{tr}((PKP)^2).
$$
Both off-diagonal blocks contribute twice this quantity in total.

The [fourth-moment calculation](docs/derivations/spectral_defect.md) separates parallel walks arriving at a dart and its reverse. The product of the two counts needs separate control. In the [cubic calculation](docs/derivations/higher_order_rank.md), [`hm_cubic_identity`](lean/Conway99/TauCubicSplit.lean) rewrites a cubic trace using the averaged reflection and a correction term. The identity alone gives no upper estimate on that trace. The numerical examples in the linked derivations are diagnostics outside Lean.

## Paper arguments

The [rank classification](docs/derivations/minimum_rank.md#classification-at-rank-two) holds even if the only eigenblock equation on signed square matrices is $P_E X P_E=0$, with $E$ the eigenspace at three. The nonzero matrices of ordinary rank at most four are exactly 231 lines of triangle rotations, even over $\mathbb C$. Each is [isolated to first order](docs/derivations/minimum_rank.md#first-order-deformations). These arguments use no trace or moment estimates. They are outside Lean and leave both numerical targets open.

| Assumption | Necessary consequence |
|---|---|
| $m\ge551$ | At [one triangle](docs/derivations/triangle_columns.md#three-zero-columns-at-once) at least 268 independent classes modulo rotations have representatives with three zero columns. One [real representative](docs/derivations/triangle_columns.md#when-the-witness-can-be-real) of a nonzero class has mixed block rank between 3 and 29. At [one square](docs/derivations/square_columns.md#a-square-and-its-four-triangles) at least three independent classes have representatives vanishing on all eight columns of its side triangles. |
| $m\le449$ | At the same choice of triangle, at least four independent [negative blocks](docs/derivations/restricted_periods.md#a-test-for-the-lower-bound-at-the-same-triangle) $P_F X P_F$ arise from signed square matrices with $P_E X P_E=0$. Both $X$ and its negative block vanish on the three columns. |

The [edge circulation construction](docs/derivations/edge_circulations.md#removing-columns-by-edge-circulations) allows edge entries in representatives of the same quotient. Every class then admits a representative vanishing on any prescribed triangle. If $m\ge551$, at least 312 independent classes admit representatives vanishing on any two triangles through one vertex. A nonzero class has a representative of [real mixed block rank at most 26](docs/derivations/edge_circulations.md#consequences-for-real-representatives) with those zeros. [Rank one is impossible](docs/derivations/edge_circulations.md#a-lower-limit-on-rank-with-free-edge-entries). In the other direction, $m\le449$ forces at least $134+g$ independent [negative blocks](docs/derivations/restricted_periods.md#five-zero-columns-of-the-lift) with extended lifts vanishing on the five columns, where $g$ counts grids.

The [period calculation](docs/derivations/restricted_periods.md#removing-columns-of-periods) gives a separate test on **any** two triangles through one vertex. Write $q$ for the dimension of period classes admitting a representative with those columns zero after adding centered shifts supported initially on the diagonal and edges. Then
$$
 298+q-k\le m\le301+q-k .
$$
Thus $152+k\le q\le249+k$ would suffice for the target interval. Both inequalities on $q$ remain open.

At **every root**, [the 1008 squares that meet its closed neighborhood](docs/derivations/root_compression.md#testing-only-at-the-boundary) give at least 808 independent equations even on a restricted space of forms. The full rank target is $1529$ to $1629$.

**Verified in Lean.** At every root $x$, [`commuting_bound`](lean/Conway99/CommutingPairs.lean) gives $2m\le1011+w_x$. Here $w_x$ counts independent pairs with zero root columns and equal neighbor columns. Reading the difference on [one diagonal per exterior square](lean/Conway99/ExteriorReading.lean) determines the pair. The [one-root target](lean/Conway99/CommutingLimit.lean) $w_x\le90$ remains open. [`commuting_defect_iff`](lean/Conway99/CommutingDefects.lean) makes it equivalent at that root to a combined rank of at least 981 on the 1071 exterior variables at some power of two. See the [exact lifting criterion](docs/derivations/commuting_pairs.md#exact-lifting-criterion).

Write $Z=\sigma W$ for the matrix obtained by exchanging the two diagonals of every square in $W$. If $m\ge551$, [`mirror_survivors`](lean/Conway99/MirrorPairs.lean) gives at least five independent rational $W$ with $Ze_p=0$ and $AZe_q=3Ze_q$ at every root and every pair of exterior sites $p,q$. A dimension bound of four at one choice would suffice for $m\le550$. The [support condition on the second column](lean/Conway99/MirrorSupport.lean) alone admits at least ten dimensions of $3$-eigenvectors.

Separately, $m\le449$ requires at least 13 independent negative blocks missed by the [tests on any seven neighbors](docs/derivations/neighbor_tests.md#how-the-tests-bear-on-the-two-bounds).

The [binary test](docs/derivations/binary_tests.md#seventy-one-equations-at-a-vertex) gives $2m+r_x\le1897$ for the rank $r_x$ of all parity equations on the 1071 exterior variables. Rank 796 at one root would suffice. If $m\ge551$, at least 276 independent binary solutions survive at every root. [At most 43](docs/derivations/binary_perimeters.md#binary-perimeters-outside-a-neighborhood) come from adding edge weights around each square, leaving at least 233 independent classes. One can separately force [22 zero vertex columns](docs/derivations/binary_tests.md#a-square-and-three-of-its-tips) on a nonzero binary solution. A lift to rational matrices is not asserted.

For any triangle let $a$ be the rank of reading the 36 neighbor columns and $c$ the number of components on those 36 vertices. The [column support theorem](docs/derivations/outer_support.md#matrices-supported-outside-a-triangle) gives $a\le m\le a+16+3c\le a+34$ on paper, with an error at most 19 for a connected neighborhood. The [uniform bound in Lean](lean/Conway99/OuterGram.lean) is 45.

A [test on 39 vertices](docs/derivations/fringe_equations.md#testing-the-equations-on-39-vertices) starts with 2079 independent signed square variables. Impose $LX=0$ on the columns at a triangle and its 36 neighbors, then 153 scalar equations and $c-1\le5$ additional columns chosen as in (O2). If $h$ is the resulting nullity, then $h-15\le m\le h$ on paper. In particular $465\le h\le550$ would suffice. These bounds on $h$ remain open.

A [shorter test](docs/derivations/positive_forms.md#a-smaller-set-of-scalar-checks) keeps 62 of the 153 scalar checks and has error at most 98. A [structural restriction](docs/derivations/positive_forms.md#low-ranks-on-the-positive-eigenspace) used here says that a nonzero symmetric form of rank at most three supported outside the triangle neighborhood, zero on the diagonal and edges and with image in $E$, requires at least three pairwise anticomplete prisms with the same three tips.

## Other results

For $S=I+2A-J$ over $\mathbb F_7$, [`seidel_signs_kernel_iff`](lean/Conway99/SeidelSigns.lean) determines every integral vector with one zero and 98 signs whose reduction lies in $\ker S$. With zero at $i$ it must equal the signed row at $i$ or its negative. Equivalently, [`seidel_minimal_sum`](lean/Conway99/SeidelSigns.lean) shows that the 98 terms $S_{ij}S_{\bullet j}$ for $j\ne i$ sum to zero and no proper nonempty subset does. The [lift estimates and verification](docs/seidel_lifts.md) leave open whether the rank bound and the simultaneous conditions force an additional relation.

At $(99,14,1,2)$, for every edge $xy$, [`Wing.kernel_iff`](lean/Conway99/WingKernel.lean) gives exactly the multiples of $(A+I)(e_x-e_y)$ as the elements of $\ker_{\mathbb F_3} A$ supported on $N(x)\cup N(y)$. The generator is $1$ and $-1$ on the two wings and vanishes on the central triangle. Removing one wing vertex gives independent columns. See the [statement and checks](docs/seidel_lifts.md#two-adjacent-neighbourhoods).

| Scope | Result and source |
|---|---|
| Statement | [Mathlib equivalence](lean/Conway99/MathlibStatement.lean) translates the [locked question](lean/Conway99/Statement.lean) to existence on `Fin 99`. The [local and finite formulations](docs/archive/earlier_results.md#equivalent-statements) are equivalent. |
| Symmetry | [card_graphAut_dvd_two](lean/Conway99/MathlibGroupTwo.lean) gives group order dividing two. The [involution equations](lean/Conway99/MathlibInvolution.lean) address the nontrivial case. The asymmetric case remains. |
| Prisms | [prism_cap and prism_range](lean/Conway99/GridTrade.lean) give at most 849 prisms. The three scalar inequalities admit counts for every integer from 0 to 849. These counts do not construct graphs. |
| Transport | [cut_bound and reversal_bound](lean/Conway99/TransportBound.lean) give at least 36 crossing links in a nontrivial triangle cut and at least 36 disagreements for cyclic orientations. |
| Incidence | [incidence_rank and gram_rank](lean/Conway99/LabelDimension.lean) give ternary ranks at least 89 and 26 respectively. |
| Thin moments | [`degree2_thin_barrier`](lean/Conway99/ThinSchur.lean) limits the quadratic estimate. The higher-moment thresholds require additional trace bounds. |
| Spectral defect | [`three_fifty_period_barrier`](lean/Conway99/SpectralDefect.lean) gives $m\le349$ if $\dim P\le51+\dim K$ for the period space $P$ and edge kernel $K$. Thus $m\ge350$ requires $\dim P-\dim K\ge52$. |
| Square swap | [`hm_plus_one_dim` and `hm_residual_bound`](lean/Conway99/TauCubicSplit.lean) give dimension $2m+66$ for the symmetric fixed space of the averaged reflection and a trace bound on its complement. |

Two further sufficient conditions remain open. [rank_ceiling](lean/Conway99/RankCeiling.lean) gives $m\le530$ if every nonzero complex primitive block has rank at least 32. [spread_threshold](lean/Conway99/MassSpread.lean) gives $m\le550$ if $378X_{ij}^2\le25\sum_{x,y}X_{xy}^2$ for every square-space matrix and every nonedge.

The [earlier record](docs/archive/earlier_results.md) contains the numbered statements, their proofs, attribution, lattice results and module list. Historical estimates there describe individual stages of the argument.

## Verification

On 30 December 2026 the following eight Lake targets built successfully in the working tree. All 33 declarations below reported only `propext`, `Classical.choice` and `Quot.sound`. This check covers the listed results, including the conditional tests. It does not certify their missing premises, the paper arguments or the entire library. See the [binary verification records](docs/boundary_turns.md#verification) and [perimeter review](docs/boundary_turns.md#verification-of-the-perimeter-bound) for independent checks.

<details>
<summary>Reproduce the targeted build and axiom checks from the repository root</summary>

```sh
lake build +Conway99.EdgeEight +Conway99.RunTotal +Conway99.KernelBarrier +Conway99.PairCutRank +Conway99.NeighborModeTests +Conway99.BoundaryTurnPerimeters +Conway99.BoundaryTurnExterior +Conway99.LineStarBounds +Conway99.DiagonalLiftTargets
lake env lean --stdin <<'LEAN'
import Conway99.EdgeEight
import Conway99.RunTotal
import Conway99.TipCeiling
import Conway99.DiagonalCeiling
import Conway99.KernelBarrier
import Conway99.PairCutRank
import Conway99.NeighborModeTests
import Conway99.BoundaryTurnPerimeters
import Conway99.BoundaryTurnExterior
import Conway99.LineStarBounds
import Conway99.DiagonalLiftTargets
open Conway99.Correspondence
#print axioms square_lower_eight
#print axioms edge_eight
#print axioms grid_square_eight
#print axioms gap_ceiling
#print axioms tip_ceiling
#print axioms tip_ceiling_bounds
#print axioms tip_ceiling_periods
#print axioms diagonal_ceiling
#print axioms gap_bounds
#print axioms period_ceiling
#print axioms period_rank
#print axioms balanced_periods
#print axioms kernel_floor_iff
#print axioms ring_limit
#print axioms ring_threshold
#print axioms core_limit
#print axioms pairCut_dimension
#print axioms neighborMode_axes_upper
#print axioms neighborMode_axes_cross
#print axioms boundaryTurn_balance
#print axioms boundaryTurn_choice
#print axioms boundaryTurn_classes
#print axioms boundaryTurn_class_upper
#print axioms boundaryTurn_class_below
#print axioms boundaryTurn_active_test
#print axioms boundaryTurn_active_perimeters
#print axioms boundaryTurn_quotient_bound
#print axioms boundaryTurn_quotient_targets
#print axioms boundaryTurn_residual_upper
#print axioms boundaryTurn_sample_below
#print axioms boundaryTurn_exterior_bound
#print axioms boundaryTurn_exterior_targets
#print axioms lineStar_lower
#print axioms lineStar_cap
#print axioms lineStar_eleven
#print axioms lineStar_three
#print axioms diagonalLift_uniform
#print axioms diagonalLift_crossing
LEAN
```

</details>
