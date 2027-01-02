# Conway's 99-graph

**Open problem.** See the [prior-work comparison](docs/literature_status.md#before-starting-work) first. It separates existing results from local formalizations and records the remaining gaps in the [prism](docs/literature_status.md#what-a-prism-bound-can-prove) and [transfer](docs/literature_status.md#what-the-transfer-results-leave-open) arguments.

Problem 2 of Conway's [Five \$1,000 Problems (Update 2017)](https://oeis.org/A248380/a248380.pdf) asks whether there is a strongly regular graph with parameters $\mathrm{srg}(99,14,1,2)$: a $14$-regular graph on $99$ vertices in which every edge lies in exactly one triangle and every two non-adjacent vertices have exactly two common neighbours.

**Adam's view, 1 January 2027.** I now think the Conway 99-graph exists. My reason is that known graphs satisfy the [cellular 2-extension criteria](docs/graph_families.md#the-relation-in-the-cellular-2-extension) and exhibit [nonzero ternary fixed spaces](docs/graph_families.md#fixed-vectors-outside-the-triangle-parameters). This is a conjectural judgment. The examples do not establish existence at order 99.

The [construction on ordered pairs](docs/cube_algebras.md) treats the Hamming graphs, the folded 5-cube and the dimension formulas for ordinary and folded cubes. The identification of the orbital algebra with the generated cellular 2-extension and the [diamond-free realization attempt](docs/diamond_realization.md) at $(1176,50,4,2)$ are paper arguments.

[`FoldedTable.folded_table`](lean/Conway99/FoldedTable.lean#L288) constructs the rational [folded 5-cube orbital table](docs/cube_algebras.md#adjacency-from-multiplication) on 99 labels and excludes two direct constructions of a Conway adjacency on them. The [general theorem](lean/Conway99/PairTable.lean#L261) separates invariance under table relabellings from generation by arbitrary left and right multiplications and transpose.

The [99 folded-cube relations](docs/cube_algebras.md#binary-rank-on-the-99-relations) admit an explicit assignment of the 189 required edges at one root. For every hypothetical graph and every Fano labelling at a root, the [seven block indicators and their outer neighbour sums](docs/cube_algebras.md#neighbour-sums-on-the-seven-blocks) together have rank 13 over both $\mathbb Q$ and $\mathbb F_3$ by a paper argument.

The [two-plane construction](docs/outer_triangles.md#two-fano-planes-give-steps-4-to-7) specifies all 504 outer edges. It passes the parent counts but two nonadjacent outer vertices have six common neighbours. The [Room square construction](docs/outer_triangles.md#a-lift-passing-the-126-within-cell-tests) gives the correct counts within each four-vertex cell but fails other counts. A [paper argument excluding 21 grids at a root](docs/outer_triangles.md#excluding-21-grids-at-a-root) uses no symmetry assumption.

A [count of marked cells](docs/outer_triangles.md#obstruction-for-the-cyclic-room-square) gives an obstruction to every lift of the specified cyclic Room square. A [variance identity for arbitrary roots](docs/outer_triangles.md#cell-totals-without-equitability) extends the obstruction to every realization with the same aggregate cell counts. Other counts remain open. These [fixed checks](experiments/outer_triangles.py) and paper arguments are outside the Lean verification record. Existence remains open.

The [spectral Moore bound](docs/outer_triangles.md#the-spectral-moore-bound) gives $h(7,3,3)\le99$. Equality is equivalent to existence. A [homomorphism obstruction](docs/outer_triangles.md#obstruction-to-using-golay-adjacency) rules out retaining the ternary Golay adjacency. For the binary rooted construction through step 7, a [determinant argument](docs/outer_triangles.md#a-determinant-bound-on-the-residual-image) gives either $\lambda_2(C)=3$ and a completion, or $\lambda_2(C)>43/14$. These are paper arguments.

The [one-particle formulation](docs/outer_triangles.md#fermionic-one-particle-matrices) asks for a real rank-30 orthogonal projector on the 70-dimensional parent kernel. With the prescribed diagonal, a [total violation at most $`3/8`$ per row](docs/outer_triangles.md#a-row-tolerance-of-three-eighths) suffices for rounding. The [explicit weighted solution](docs/outer_triangles.md#explicit-real-lift-with-prescribed-cell-sums) has average negative mass at least two per row.

The [Grassmannian criterion](docs/outer_triangles.md#two-integral-projections) requires complementary projections whose least denominators are 56 and 105. A [lattice modification at seven](docs/outer_triangles.md#recovering-the-graph-from-a-modified-lattice) converts this into separation of discriminant primes in an orthogonal decomposition. An alternative [balance test](docs/outer_triangles.md#independent-lifts-and-a-balance-test) allows fractional choices of columns for one common isotropic subspace. The [99-coordinate formulation](docs/outer_triangles.md#a-certificate-on-all-99-coordinates) uses the Seidel code directly. No successful subspace is known here. These calculations are outside the Lean verification record.

The [triangle construction](docs/outer_triangles.md#a-partial-family-of-33-words) gives 33 mutually orthogonal words over $\mathbb F_7$ with the required signs. The first 27 already force an [impossible incidence pattern](docs/outer_triangles.md#the-matching-is-forced). The [centered dual code](docs/outer_triangles.md#a-restriction-on-the-dual-code) of any successful certificate must have minimum distance at least 12. This helps exclude the [two tensor constructions](docs/outer_triangles.md#a-tensor-construction-on-nine-by-eleven-coordinates). These are paper arguments with a [fixed-example diagnostic](experiments/outer_triangles.py).

The [sign-vector formulation](docs/outer_triangles.md#equiangular-sign-vectors) asks for vectors of length 99 with one zero and 98 signs, with pairwise absolute dot product 49. The [paper argument for completion from 87 vectors](docs/extension_87.md) gives a maximum of at most 86 or exactly 99. The completing lines are unique. This uses the [88-vector argument](docs/outer_triangles.md#completion-from-88-vectors). The [two-point semidefinite bound](docs/outer_triangles.md#a-limit-of-the-two-point-bound) is 99. The choice between the alternatives remains open.

The [conference construction](docs/conference_columns.md) gives **51** columns, with [rank 18 and minimum distance at least 17](docs/conference_distance.md) over $\mathbb F_7$. This particular family admits no further column. Thus the paper bounds are $51\le M\le86$ or $M=99$. The [fixed construction](experiments/outer_triangles.py) returns the matrix as `conference_columns()`. The earlier [27 prescribed triangle columns](docs/sign_design.md) have extension maximum exactly 33.

At [76 columns](docs/column_weights.md), normalization forces degree 14 and symmetry. A Conway graph exists exactly when some such family has [eleven coordinate vectors in the integral row span](docs/column_weights.md#an-equivalent-construction-on-76-columns) of its $76\times23$ incidence block. The test only uses the 76 columns. It remains open whether every family of 86 columns completes. The [thirteen-row argument](docs/fractional_rows.md) restricts a possible failure to a cyclic group of fractional parts of order at least seven. These are paper arguments outside the Lean verification record.

The [grid incidence matrix](docs/grid_columns.md#an-integer-left-inverse) has an explicit integer left inverse, so it supplies all 23 coordinate rows. [Every possible prescribed block](docs/grid_columns.md#what-the-incidence-matrix-forces) for this matrix would force 29 fixed columns. The [mate equations](docs/grid_mates.md#the-unique-extra-column) then admit at most one column in a ten-vertex set. Hence this particular incidence matrix cannot work. The [grid generator](experiments/grid_columns.py) includes the compatible 30 columns and the failed trial on 76 positions. Independently, the [changed triangle construction](docs/wing_columns.md) gives [36 compatible columns](experiments/wing_columns.py), with an obstruction to completion already among the first 27.

A [reconstruction from an induced graph](docs/modular_columns.md) uses only a 76-vertex graph as input. For some choice of 76 vertices in every solution the omitted block of incidences has eleven distinct coordinate vectors as actual rows. The [automatic completion argument](docs/automatic_completion.md) gives further restrictions on thirteen fractional rows. At 85 columns, if the missing block is nonintegral and the size-two supports connect the fourteen missing positions, [completion is equivalent to bisecting the row supports](docs/half_rows.md#completion-by-a-sign-vector) with a balanced two-colouring. The corresponding matrices are described by [the seven-point plane](docs/half_rows.md#the-seven-point-plane) or [two triangles on each side](docs/half_rows.md#two-triangles-on-each-side). These are paper arguments outside the Lean verification record. There is no successful 76-column construction here.

Over $\mathbb F_7$, the [short dependencies](docs/outer_triangles.md#short-dependencies-over-seven) among Seidel columns through weight 11 come from grids. In the centered kernel the first possible weight is 12, from two disjoint prisms without edges between them. The [Seidel row code](docs/outer_triangles.md#the-row-code-has-minimum-distance-at-least-fourteen) has minimum distance at least 14 by a paper argument. These calculations are outside the Lean verification record.

The [interpolation criterion](docs/seidel_completion.md) uses at most 42 independent columns over $\mathbb F_7$. After interpolation the matrix must be hollow with signs elsewhere and no two columns at Hamming distance twelve. The [number of positive unordered pairs](docs/modular_signs.md#the-gap-in-the-number-of-positive-pairs) is then 693 or at least 952. The first case gives the graph, as do [44 degrees equal to 14](docs/modular_signs.md#completion-from-44-low-degrees). A separate [44-column criterion](docs/seidel_completion.md#a-determinant-criterion-on-44-columns) requires a lattice determinant. For [86 prescribed lines](docs/seidel_completion.md#exactly-one-test-column-at-86), a rank comparison and a test at one missing position decide extendibility. No successful input is known here. These are paper arguments.

## Current bounds

**1 January 2027 · Open.** The repository gives $290\le m\le716$ for every hypothetical graph, including one with trivial automorphism group. Our next objective is $450\le m\le550$. Even that interval would leave existence open. A disproof by this route requires a lower bound strictly greater than an upper bound on the **same** dimension.

[Where to work](#where-to-work) · [Limits of the methods](#limits-of-the-methods) · [Paper arguments](#paper-arguments) · [Verification](#verification) · [File guide](docs/file_guide.md) · [Other results](#other-results) · [Detailed proofs](docs/archive/earlier_results.md#proof)

Let $A$ be adjacency. Assign one rational number to each of the 2,079 squares. Put that number on one diagonal and its negative on the other, symmetrically in a matrix $X$. Set the diagonal of $X$ and its entries on graph edges to zero. Every nonedge is a diagonal of exactly one square. We count the independent assignments satisfying one further equation.

$$
m=\dim_{\mathbb Q}\{X\text{ of this form}\mid AX+XA+X=0\}.
$$

See [squareSpace](lean/Conway99/ShiftTrace.lean). The 693 edges partition into 231 triangles. Each triangle supplies a rotation, and [these rotations are independent](lean/Conway99/SquareSplit.lean). Subtracting 231 measures the freedom left after removing them. The balanced space uses different equations.

| Space | Dimension | Source |
|---|---:|---|
| Mixed square matrices $m$ | $290\le m\le716$ | [`square_lower_eight`](lean/Conway99/EdgeEight.lean) and [`tip_ceiling`](lean/Conway99/TipCeiling.lean) ([note](docs/mixed_test.md)) |
| Same space with at least 451 prisms | $m\le715$ | [`endpoint_exclusion`](lean/Conway99/EndpointRigidity.lean) |
| Same space with at least 572 prisms | $291\le m\le715$ | [`prism_ranks`](lean/Conway99/PrismProjection.lean) |
| Same space with at least 811 prisms | $m\le714$ | Contrapositive of [`upper_prisms`](lean/Conway99/EndpointRigidity.lean) |
| Same space with at least 838 prisms | $341\le m\le714$ and $k\le6$ | [`prism_window`](lean/Conway99/PrismProfile.lean) |
| Primitive matrices for any triangle ordering | $59\le m-231\le485$ | [`tip_ceiling_bounds`](lean/Conway99/TipCeiling.lean) |
| Periods $p$ | $0\le p\le426$ | [`tip_ceiling_periods`](lean/Conway99/TipCeiling.lean) |
| Balanced square matrices $b$ | $51\le b\le856$ | Arithmetic consequence of [`balanced_periods`](lean/Conway99/BalancedPeriods.lean), [`distant_upper`](lean/Conway99/DistantRank.lean), [`boundary_kernel`](lean/Conway99/BoundaryRank.lean) and [`edge_eight`](lean/Conway99/EdgeEight.lean) |

The [period identity](lean/Conway99/BalancedPeriods.lean) $m+k=298+p$ makes the two targets equivalent to $152+k\le p\le252+k$. Here $k$ is the [edge kernel dimension](docs/dense_sets.md), with $0\le k\le8$. For comparison, the balanced identity is $b=67+p+p_0+\kappa-2k$, where $p_0$ measures the period radical and $\kappa$ the silent space. The estimates give $51+\kappa\le b\le848+\kappa$ with $0\le\kappa\le k$.

Count $P$ as unordered pairs of disjoint triangles with three joining edges. [`prism_profile`](lean/Conway99/PrismProfile.lean) gives a [scalar bound for every $`m`$](docs/prism_profile.md#the-interval), including $P\le571$ at $m=290$. For graphs, [`upper_prisms` and `endpoint_prisms`](lean/Conway99/EndpointRigidity.lean) give $P\le810$ at $m=715$ and $P\le450$ at $m=716$. The [additional count restrictions](docs/endpoint_rigidity.md) exclude pairs that pass the scalar bounds of 819 and 451 respectively. The bounds fall below [Zhang's reported 839](docs/literature_status.md#what-a-prism-bound-can-prove) for $m\le340$ and $m\ge715$. Both endpoints of the dimension interval remain open.

At $m=290$, [`lower_endpoint`](lean/Conway99/BentReturns.lean) also requires $k=8$, $p=0$, no grids and [large coincidence and Möbius counts](docs/dense_sets.md#conditions-at-290). At $m=716$, [`joint_endpoint`](lean/Conway99/JointCeiling.lean) imposes [two additional inequalities on cube mass and the diagonal counts](docs/mixed_test.md#conditions-at-716).

Let $Q$ count eight-vertex subsets inducing a cube, equivalently $K_{4,4}$ with a perfect matching removed. [`cube_support_iff`, `cube_spacing_bound` and `endpoint_spacing`](lean/Conway99/EndpointRigidity.lean) give $Q\le2702$ for every such graph and $2304\le Q\le2691$ if $m=716$.

## Where to work

The priorities below reflect which missing results would change the bounds. Each proposed estimate must hold for every graph in the [locked problem](lean/Conway99/MathlibStatement.lean). A local test can use a different triangle or vertex set in each graph. No symmetry permits us to assume all choices are equivalent.

### 1. Force independent periods

**First milestone.** Prove $p>k$ to pass 298. For 450, construct at least $152+k$ independent period classes or prove an equivalent rank lower bound. Count independence after quotienting out the known relations.

- [Grid periods](lean/Conway99/GridPeriods.lean) give $p\ge g-1$ for $g$ grids. The [residue analysis](docs/few_grids.md) sometimes recovers the lost dimension. With $k\le8$ it gives [$`m\ge320`$ for at least 30 grids](docs/dense_sets.md). It leaves the case of few grids. Seek a source that is forced even when $g=0$. Do not assume grids span the periods or that a tight set exists.
- [Grid measurements](docs/prism_profile.md#a-rank-to-control) have rank $r$ with $m+k=298+r+q$, where $q$ is the dimension left in their kernel perpendicular to the basic tests. [`crossing_rank`](lean/Conway99/PrismRemainder.lean) restricts $r$ to $48,\ldots,60$ if $P\ge839$. In this case $m\ge450$ requires $q\ge92+k$. Proving $r$ outside this range or proving both $m\ge450$ and $q\le91+k$ would give $P\le838$ by [`prism_improvement`](lean/Conway99/PrismRemainder.lean).
- [Triangle stars](docs/line_stars.md) measure the period loads and then the closed periods in their kernel. [lineStar_lower](lean/Conway99/LineStarBounds.lean) gives $m\ge450$ if the two ranks sum to at least $152+k$. Prove a rank contribution independent of the loads. In the other direction, [lineStar_eleven and lineStar_three](lean/Conway99/LineStarBounds.lean) give $m+k\le550$ or $m+k\le438$ from injectivity on at most eleven or three vertices respectively. The rank and injectivity hypotheses remain open.
- [Period restrictions](docs/derivations/restricted_periods.md#removing-columns-of-periods) give a paper estimate $298+q-k\le m\le301+q-k$ for two triangles sharing a vertex. The next step is to bound the surviving dimension $q$ between $152+k$ and $249+k$. This $q$ differs from the quiet period dimension in [period splitting](docs/archive/period_split.md).

### 2. Bound binary dependencies at one triangle

The [binary identity](lean/Conway99/BoundaryTurnBalance.lean) is $2m+2\delta+\mathop{\mathrm{rank}}\nolimits_{\mathbb F_2}T=1968$. Here $T$ measures the turning equations on squares and $\delta=m_2-m\ge0$ is the excess dimension in characteristic two. High binary rank gives a rational upper bound. A rational lower bound from this formula also needs control of $\delta$.

Fix a triangle. Its 36 exterior neighbors and the remaining 60 vertices determine the [active squares](docs/boundary_turns.md#a-graph-at-a-triangle). Let $K$ consist of binary dependencies supported there, with **all** turning equations imposed. Let $P$ consist of perimeters from edge weights supported on edges meeting the triangle or its 36 neighbors, with zero perimeter on inactive squares.

**Already in Lean.** [boundaryTurn_active_perimeters and boundaryTurn_quotient_bound](lean/Conway99/BoundaryTurnPerimeters.lean) give
```math
\dim P\le92,\qquad 2m+2\delta\le800+\dim(K/P).
```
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

The last row of the table uses a different support. The existence of such a sparse set is proved by `boundaryTurn_choice`. Its extra dependencies still need a bound. Combining **any** proof of $m<450$ with the lower target would rule out the graph. With the present lower bound $m\ge290$, it would suffice to prove $m\le289$.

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
| Derive adjacency from the 99 folded-cube relations | [`no_invariant`](lean/Conway99/PairTable.lean#L108) excludes any adjacency fixed by all multiplication-preserving relabellings. [`no_products`](lean/Conway99/PairTable.lean#L240) excludes even arbitrary rational linear combinations of compositions of left multiplication, right multiplication, transpose and identity. With individual Schur masks, [`masks_universal`](lean/Conway99/PairTable.lean) encodes every supplied rational matrix. |
| Improve only the cap $k\le K$ for $0\le K\le9$ | [`kernel_floor_iff`](lean/Conway99/KernelBarrier.lean) gives exactly $m\ge298-K$ as the strongest lower bound from the listed dimension constraints, even with both families of upper tests imposed simultaneously. |
| Refine ring counts and optimize the weights in [`gap_ceiling`](lean/Conway99/RunTotal.lean) | [`ring_limit` and `ring_threshold`](lean/Conway99/RankBarrier.lean) show that the smallest integer ceiling in the relaxed formula is $715$. |
| Vary the weights in the mixed and bent tests under the [listed count constraints](docs/mixed_test.md#what-stops-the-method) | [`joint_barrier`](lean/Conway99/JointBarrier.lean) gives one tuple of numbers allowing $m=716$ in the upper test and $k=8$ in the lower test for all rational weights. |
| Combine the [period, grid and weighted count constraints](docs/prism_profile.md#exact-scope-of-the-converse) | [`prism_projection` and `prism_rectangle`](lean/Conway99/PrismProjection.lean) give the exact scalar region. Every $0\le P\le849$ passes for every $344\le m\le714$. |
| Pair periods and edge matrices using [the eight specified operators](docs/period_pairing.md) | [`period_pair_vanish`](lean/Conway99/PeriodPairing.lean) gives $\langle TX,UY\rangle=0$ for every edge kernel element $X$, period $Y$ and $T,U$ in the generated rational algebra. [`period_edge_iff`](lean/Conway99/PeriodPairing.lean) gives $p=k\iff m=298$. The equality remains open. |
| Allow better cube and edge estimates under the [specified trace inequalities](docs/rank_barrier.md) | [`core_limit`](lean/Conway99/RankBarrier.lean) rules out any ceiling below $450$ from this formula. |

The [endpoint witness](lean/Conway99/KernelBarrier.lean) takes $k=K$, $p=p_0=\kappa=0$, $m=298-K$ and $b=67-2K$. These numbers satisfy the constraints in `kernel_floor_iff`. They do not establish that a graph realizes them. To raise the lower bound above $298$ one must force $p>k$. To continue pursuing a contradiction in $m$, seek a structural constraint that excludes the witness or an upper argument outside the [two tested families](docs/rank_barrier.md).

**Changing the observation alone cannot close the gap.** For every linear observation, [observation_budget](lean/Conway99/ObservationBudget.lean) fixes the sum of hidden classes and observation loss at $m-231$. More columns can move dimensions between the two terms. To improve the total, prove an independent constraint on them. In particular, [rigidity_iff_nonexistence](docs/archive/observation_budget.md#what-each-route-requires) shows that forcing at most ten hidden classes at some edge in every graph is already equivalent to nonexistence.

### Open premises and failed shortcuts

| Tempting conclusion | What is missing |
|---|---|
| $m\le398$ from one triangle | [Missed periods](docs/archive/missed_periods.md) gives $m+k\le398+d_T$. Control the kernel $d_T$ of the observations before dropping it. |
| A large span of products forces a large square space | [Norton products](docs/archive/norton_products.md) leaves two intersection dimensions. The comparison examples show why the span alone is insufficient. |
| Binary solutions supply rational periods | [`period_two_losses`](lean/Conway99/SquareReduction.lean) separates the [two losses](#integral-lifts) for squares and edges. Control them or construct lifts. Even when the square dimension at modulus four is 298, [`period_four_iff`](lean/Conway99/SquareReduction.lean) requires each surviving binary class to lift to an integral solution for $p=k$. |
| A local configuration or symmetry restriction settles existence | Read the [prism](docs/literature_status.md#what-a-prism-bound-can-prove) and [transfer](docs/literature_status.md#what-the-transfer-results-leave-open) gaps. A proof must cover asymmetric graphs. |

These gaps are open. Only the specified scalar methods above have the stated impossibility results. Follow the [working rules](AGENTS.md). Use structural deductions, avoid exhaustive search and keep comparison experiments separate from proofs.

### Trace estimates still needed

For the [weighted sum of projected square, triangle and tip operators](docs/mixed_test.md#higher-traces) $F$, put $\Delta=(2573/4900000)\mathop{\mathrm{tr}}(F^3)-\mathop{\mathrm{tr}}(F^2)$ and $T=\mathop{\mathrm{tr}}(F^4)$. [`tip_fourth_pos`, `residual_endpoint` and `residual_target`](lean/Conway99/MarkResidual.lean) give $T>0$, require $\Delta^2/T<191/200$ at $m=716$ and give $m\le550$ if $\Delta^2/T\ge166$. No such uniform lower bound on the ratio has been proved.

[`mark_endpoint`](lean/Conway99/MarkResidual.lean) gives a test on a single matrix. Write $H$ for the [zero-diagonal mixed subspace perpendicular to mixed extended squares](docs/mixed_test.md#tests-on-subspaces). If $m=716$ then every nonzero $X\in H$ satisfies $`\|X-(2573/4900000)FX\|^2<(191/200)\|X\|^2`$. A violating matrix in every hypothetical graph would give 715. [`mark_subspace`](lean/Conway99/MarkResidual.lean) gives a dimension bound from the same error on a subspace.

For a thin matrix $B$, the [Schur calculation](docs/derivations/higher_moments.md) controls the combined energy of the two nonedge projections of $ABA$. A bound on their sum does not bound the opposed part sharply without a lower bound on the equal-diagonal part. Another loss comes from discarding the off-diagonal block. For an orthogonal projector $P$ and a self-adjoint operator $K$,
```math
\|PK(I-P)\|_F^2=\mathop{\mathrm{tr}}(PK^2)-\mathop{\mathrm{tr}}((PKP)^2).
```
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
```math
 298+q-k\le m\le301+q-k .
```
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
| Prisms | [`prism_cap` and `prism_range`](lean/Conway99/GridTrade.lean) give 849 from three inequalities. [`prism_inverse`](lean/Conway99/PrismProjection.lean) determines which dimensions pass the [specified scalar constraints](docs/prism_profile.md#exact-scope-of-the-converse) for each $P$. The numerical witnesses do not construct graphs. |
| Jaeger algebra | No element agrees with [diagonal exchange](#diagonal-exchange) on all symmetric nonedge matrices, even when tested only on rational matrices satisfying $AX=XA=3X$. |
| Prism moments | [Two Gram matrices](#prism-moments) give traces of their squares equal to $374220+12P$ and $15276492-72P$. |
| Induced cubes | [`cube_mass_partitions` and `cube_mass_supports`](lean/Conway99/EndpointRigidity.lean) give $K=16Q$ whether cubes are counted by unordered bipartitions or vertex sets. [`cube_support_budget` and `separated_cubes`](lean/Conway99/EndpointRigidity.lean) give $K+C+48g\le44352$ and $K+2B\le38808+8P+C$, where $C$ counts ordered meetings, $g$ counts induced grids and $B$ counts ordered nonedges with two prism directions. |
| Additional counts | [`meetings_four` and `cube_budget_parity`](lean/Conway99/EndpointRigidity.lean) give $C\in4\mathbb N$ and $K+2C+12P+4(P\bmod2)\le49896$ for the [meeting count and cube mass](docs/endpoint_rigidity.md). [`hex_uncovered` and `uncovered_ceiling`](lean/Conway99/EndpointRigidity.lean) retain the uncovered square count in the face estimate and mixed bound. |
| Edge operators | [`edge_penalty_iff` and `square_algebra_action`](lean/Conway99/PeriodPairing.lean) identify the edge kernel as the fixed space of `edgePenalty`. Each operator in `squareAlgebra` and its adjoint act on the edge kernel by the same scalar. |
| Transport | [cut_bound and reversal_bound](lean/Conway99/TransportBound.lean) give at least 36 crossing links in a nontrivial triangle cut and at least 36 disagreements for cyclic orientations. |
| Incidence | [incidence_rank and gram_rank](lean/Conway99/LabelDimension.lean) give ternary ranks at least 89 and 26 respectively. |
| Thin moments | [`degree2_thin_barrier`](lean/Conway99/ThinSchur.lean) limits the quadratic estimate. The higher-moment thresholds require additional trace bounds. |
| Spectral defect | [`three_fifty_period_barrier`](lean/Conway99/SpectralDefect.lean) gives $m\le349$ if $\dim P\le51+\dim K$ for the period space $P$ and edge kernel $K$. Thus $m\ge350$ requires $\dim P-\dim K\ge52$. |
| Square swap | [`hm_plus_one_dim` and `hm_residual_bound`](lean/Conway99/TauCubicSplit.lean) give dimension $2m+66$ for the symmetric fixed space of the averaged reflection and a trace bound on its complement. |

Two further sufficient conditions remain open. [rank_ceiling](lean/Conway99/RankCeiling.lean) gives $m\le530$ if every nonzero complex primitive block has rank at least 32. [spread_threshold](lean/Conway99/MassSpread.lean) gives $m\le550$ if $378X_{ij}^2\le25\sum_{x,y}X_{xy}^2$ for every square-space matrix and every nonedge.

The [earlier record](docs/archive/earlier_results.md) contains the numbered statements, their proofs, attribution, lattice results and module list. Historical estimates there describe individual stages of the argument.

### Integral lifts

For each [integral system](docs/period_pairing.md) $D$, take all integral pairs with $Dx=nz$. Write $U_n$ for the space of binary reductions of $x$ and $R_n$ for those of $z$. The input dimension loss $\dim U_2-\dim U_0$ is $\delta_S$ for the signed square equations and $\delta_E$ for the edge equations. By [`square_reduction_integral` and `edge_reduction_integral`](lean/Conway99/SquareReduction.lean), $\dim U_0$ equals $m$ and $k$ respectively. [`period_two_losses`](lean/Conway99/SquareReduction.lean) gives

$$
p+\delta_S+\delta_E=53+\dim_{\mathbb F_2}(\mathrm{secondClasses}\ G).
$$

For squares, [`period_stable_iff` and `period_rank_test`](lean/Conway99/SquareReduction.lean) give two equivalent tests for $p=k$. The dimension of $U_{2^s}$ must equal 298 for every sufficiently large $s$, or equivalently $\max_{s\ge0}\dim R_{2^s}=9503$. [`period_joint_test`](lean/Conway99/SquareReduction.lean) gives $p=k=0$ exactly when, at a common exponent $s$, the output dimensions for squares and edges are at least 9503 and 9801 respectively. The tests leave the ranks undetermined.

### Face matrices

The following [face identities](docs/face_complex.md#the-integral-face-complex) apply to every finite simple graph with parameters $(n,d,1,2)$. Over a commutative ring $R$, a face matrix is symmetric with zero diagonal, equal entries on opposite square diagonals and equal entries on the three sides of each triangle. Write $(\nabla f)_{ij}=f_j-f_i$, $\nabla_F f$ for this matrix with edge entries set to zero, and $r(Y)$ for the row sums.

For any $Y$, [`face_shift_iff`](lean/Conway99/FaceGradient.lean) gives $[A,Y]=\nabla f$ exactly when $[A,Y-AD-DA]=-\nabla_Ff$, where $D=\mathop{\mathrm{diag}}(f)$. Adding the vertex weights on each triangle and square gives a face matrix $Y_f$ by [`face_lift_entries`](lean/Conway99/FaceComplex.lean). Then $[A,Y_f]=\nabla_F((dI+A)f)$ by [`face_lift_commute`](lean/Conway99/FaceGradient.lean).

For any symmetric $Y$ with $AY-YA=\nabla_F g$, [`face_obstruction`](lean/Conway99/FaceGradient.lean) gives $\nabla((A+(d-1)I)g)=2\nabla r(Y)$. If $b\in R$ satisfies $b((d-1)^2+1)=2$, [`face_gradient_iff`](lean/Conway99/FaceComplex.lean) gives the converse in the following form.

$$
\exists\,Y\text{ a face matrix},\ AY-YA=\nabla_Fg
\quad\Longleftrightarrow\quad
\exists\,s\in R^V,\ \nabla((A+(d-1)I)g)=2\nabla s .
$$

At $d=14$ the coefficient condition is $170b=2$. Over $\mathbb F_2$, [`face_binary`](lean/Conway99/FaceComplex.lean) reduces the right side to $\nabla((dI+A)g)=\nabla g$.

For any symmetric $W$, [`face_perimeter_closed`](lean/Conway99/FaceGradient.lean) gives $AY-YA=\nabla_F(2r(W))$ for $Y=AW+WA+W-2\mathop{\mathrm{diag}}(r(W))$. When $W$ vanishes off the edges, [`face_complex`](lean/Conway99/FaceComplex.lean) also gives the face conditions on $Y$.

For $(99,14,1,2)$ restrict to binary face matrices that vanish on edges and commute with $A$. [`face_balance_section`, `face_row_range` and `face_row_rank`](lean/Conway99/FaceBalance.lean) give a section of the row sum map onto $`\{f:Af=0,\ \sum_i f_i=0\}`$, a space of dimension 44. The subspace with zero row sums has dimension $m_2+67$ by [`face_centered_rank`](lean/Conway99/FaceBalance.lean), where $m_2$ is the binary dimension of the signed square equations.

For every $s\ge0$, [`face_rows_power`](lean/Conway99/FaceReduction.lean) determines the row sums of commuting face matrices vanishing on edges over $\mathbb Z/2^{s+1}$. A vector $g$ occurs exactly when

$$
g_i=4c+2^s f_i\quad\text{for all }i,\qquad
c\in\mathbb Z/2^{s+1},\quad f\in\mathbb F_2^V,\quad Af=0,\quad\sum_i f_i=0.
$$

Here $2^s f_i$ uses the additive embedding of $\mathbb F_2$ into $\mathbb Z/2^{s+1}$ from [`face_top_cast` and `face_top_injective`](lean/Conway99/FaceReduction.lean). By [`face_residue_centered` and `face_four_centered`](lean/Conway99/FaceReduction.lean), every binary class admitting a lift modulo four has zero row sums and admits a lift with zero row sums modulo four. [`face_residue_integral` and `face_residue_losses`](lean/Conway99/FaceReduction.lean) give dimension $m+67$ for the reductions of integral solutions, of codimension $m_2-m$ inside the binary subspace with zero row sums. Whether all classes in that subspace lift modulo four remains open.

### Diagonal exchange

For $(99,14,1,2)$ let $\sigma$ exchange the diagonal values of each square on symmetric matrices supported on nonedges. By [`exchange_entry`](lean/Conway99/BalancedExchange.lean), $`(\sigma X)_{ij}=X_{uv}`$ on every square $iujv$. The sign projection is $P_-=(1-\sigma)/2$ on this domain. The [rational test space](lean/Conway99/BalancedExchange.lean) is

$$
W_3=\{X\in\mathbb Q^{V\times V}:X=X^\top,\ X_{ii}=0,\ X_{ij}=0\text{ on edges},\ AX=XA=3X\}.
$$

Its dimension is $792+k$ by [`positive_far_rank`](lean/Conway99/BalancedPositive.lean). If $P_-X=cX$ on a rational subspace of $W_3$ for a fixed scalar $c$, [`sign_scalar_bound` and `sign_fixed_bound`](lean/Conway99/SquareScalar.lean) bound its dimension by 783, and by 582 when $c=1$. Thus [`sign_not_scalar`](lean/Conway99/SquareScalar.lean) rules out a single scalar on $W_3$.

Over a field $K$ of characteristic zero, [`jaegerOver`](lean/Conway99/JaegerAlgebra.lean) acts on all ordered pair matrices. Its generators are left, right and entrywise multiplication by each of $I,A,J-I-A$. Over $\mathbb C$ this gives the [Jaeger algebra](docs/face_complex.md#the-jaeger-algebra) of [Godsil, Section 23.3](https://www.math.uwaterloo.ca/~cgodsil/quagmire/linalg2/pdfs/LA2.pdf#page=255), since the three relation matrices are self-adjoint and span the Bose–Mesner algebra.

By [`jaeger_scalar_over`](lean/Conway99/JaegerAlgebra.lean), each algebra element acts by one scalar on the entrywise images of $W_3$ in $K^{V\times V}$. The theorems [`jaeger_exchange_separation_over` and `jaeger_sign_separation_over`](lean/Conway99/JaegerAlgebra.lean) exclude agreement with $\sigma$ or $P_-$ on all these inputs. Over $\mathbb Q$, [`exchange_not_jaeger` and `sign_not_jaeger`](lean/Conway99/JaegerAlgebra.lean) also give nonmembership of the two operators on the full matrix space.

One [entrywise product of operator matrices](docs/face_complex.md#recovering-the-sign-projection) recovers the projection. Write $L,R$ for left and right adjacency multiplication, $P_E,P_F$ for the edge and nonedge masks. On rational arrays set

$$
B=P_F L P_E R P_F,\qquad
B^\top=P_F R P_E L P_F,\qquad
C=B\circ B^\top .
$$

The coefficient in row $(i,j)$ and column $(u,v)$ of $B$ is $`(B(E_{uv}))_{ij}`$ for the matrix unit $`E_{uv}`$. Both factors belong to the Jaeger algebra by [`square_words`](lean/Conway99/SquareSchur.lean). The [`square_schur_transpose` and `square_opposite_entry`](lean/Conway99/SquareSchur.lean) identities give $C_{ij,uv}=1$ exactly when $iujv$ is a square, with zero elsewhere. Thus [`square_opposite_value`](lean/Conway99/SquareSchur.lean) gives $`(CX)_{ij}=X_{uv}+X_{vu}`$ on that square. In particular $C=2\sigma$ on symmetric nonedge arrays.

On all rational arrays, [`square_schur_projection` and `square_schur_closure`](lean/Conway99/SquareSchur.lean) give $8P_-=C^2-2C$, $C\notin\mathcal J_4(\mathbb Q)$ and $P_-,1-2P_-\in\mathbb Q[C]$.

### Prism moments

For $(99,14,1,2)$ let $M$ be the [incidence matrix of squares against triangles](docs/face_complex.md#reading-prisms-without-finding-any-prisms) over $\mathbb Q$, with $M_{F,L}=1$ if $F$ and $L$ share two vertices and zero otherwise. Let $N$ have rows indexed by unordered nonedges. Its entry at $`\{i,j\},L`$ is one if one endpoint lies on $L$ and the other has no neighbor in $L$, and zero otherwise.

The integer matrices $T,W$ have rows indexed by ordered pairs. They vanish on the diagonal and edges. For a nonedge with one endpoint on $L$, $T$ records whether the other endpoint has a neighbor in $L$ and $W$ records whether it has none. Both are zero when neither endpoint lies on $L$. By [`incidence_gram`](lean/Conway99/PairMoment.lean) and [`nonedge_gram`](lean/Conway99/ComplementMoment.lean),

$$
R=M^\top M=T^\top T/4,\qquad S=N^\top N=W^\top W/2 .
$$

[`nonedge_values`](lean/Conway99/ComplementMoment.lean) gives $S_{LL}=180$, $S_{LL'}=40$ for distinct intersecting triangles and $S_{LL'}=(3-j)^2$ for disjoint triangles with $j$ joining edges. By [`incidence_moment` and `pair_moment`](lean/Conway99/PairMoment.lean) and [`nonedge_moment` and `nonedge_joint`](lean/Conway99/ComplementMoment.lean),

$$
\begin{aligned}
\mathop{\mathrm{tr}}(R^2)&=374220+12P,\\
\mathop{\mathrm{tr}}(S^2)&=15276492-72P,\\
\mathop{\mathrm{tr}}(S^2)+6\mathop{\mathrm{tr}}(R^2)&=17521812 .
\end{aligned}
$$

Let $H$ record the incidence of triangles with vertices over $\mathbb Q$. For $Z=MH$, [`vertex_trace` and `vertex_adjacency`](lean/Conway99/VertexMoment.lean) give

$$
\mathop{\mathrm{tr}}(Z^\top Z)=20\cdot2079,\qquad
\mathop{\mathrm{tr}}(AZ^\top Z)=64\cdot2079+6P.
$$

### Ternary labels

Let $G$ have parameters $(n,d,1,2)$ and let $f$ be any ternary vertex label. Define $X_f^0$ by setting the diagonal and edge entries to zero and taking $(X_f^0)_{ij}=f_i+f_j-f_u-f_v$ on each square $iujv$. The matrix is symmetric with opposite signs on opposite diagonals by [`ternary_transport_entries` and `ternary_transport_value`](lean/Conway99/TernaryTransport.lean). If $f$ sums to zero on every triangle, [`ternary_transport`](lean/Conway99/TernaryTransport.lean) gives

$$
AX_f^0+X_f^0A+X_f^0=0,\qquad [A,X_f^0]=(d-4)\nabla_F f\quad \text{over }\mathbb F_3 .
$$

The coefficient is one at $(99,14,1,2)$ and zero at $(243,22,1,2)$ by [`ternary_gradient` and `ternary_commuting`](lean/Conway99/TernaryTransport.lean).

For $(99,14,1,2)$ let $f:V\to\mathbb F_3$, $D_f=\mathop{\mathrm{diag}}(f)$ and $X_f=(f_i+f_j)_{ij}-AD_fA+AD_f+D_fA$. For arbitrary labels, [`ternary_square_kernel` and `ternary_square_injective`](lean/Conway99/TernarySquares.lean) give $X_f=X_g$ exactly when $f-g$ is constant.

If $f$ sums to zero on every triangle, [`ternary_square_entries`, `ternary_square_value` and `ternary_square_equation`](lean/Conway99/TernarySquares.lean) give a symmetric matrix vanishing on the diagonal and edges, with $`(X_f)_{ij}=f_i+f_j-f_u-f_v=-(X_f)_{uv}`$ around each square $iujv$ and $AX_f+X_fA+X_f=0$. Thus the [vertex labels satisfying the triangle equations](docs/face_complex.md#a-map-from-the-line-equations-to-the-square-equations), modulo constants, inject into the signed square solutions over $\mathbb F_3$.

For these labels, [`ternary_square_radical` and `ternary_square_image`](lean/Conway99/TernarySquares.lean) give $\mathop{\mathrm{tr}}(X_fY)=0$ for every ternary matrix $Y$ vanishing on edges and satisfying $AY+YA+Y=0$. Let $B$ be the [incidence matrix of triangles against vertices](lean/Conway99/TernaryRank.lean) and $r$ the dimension of the image of $\ker B$ under $f\mapsto X_f$. With $J$ the all-ones matrix, [`ternary_square_rank`](lean/Conway99/TernarySquares.lean) gives

$$
r+1=\dim\ker B,\qquad
r+\mathop{\mathrm{rank}} B=98,\qquad
2r+\mathop{\mathrm{rank}}(J-BAB^\top)=44.
$$

For $f\in\ker B$, [`ternary_square_split` and `ternary_square_gradient`](lean/Conway99/TernarySquares.lean) relate the signed matrix to the face lift $Y_f$. One has $X_f=Y_f+(A+I)D_f(A+I)=-(AY_f+Y_fA)$ and $[A,X_f]=\nabla_F f$. Thus [`ternary_square_recovery`](lean/Conway99/TernarySquares.lean) recovers $f_j-f_i$ on each nonedge $ij$. With $\Pi=J-A$ on vertices, [`ternary_square_projector`](lean/Conway99/TernarySquares.lean) gives $X_f=2\Pi D_f\Pi-\Pi D_f-D_f\Pi$ and $[\Pi,X_f]=[D_f,\Pi]$.

For arbitrary $f$, let $b=Bf$, $\ell=B^\top b$ and $\mathcal K(X)=AX+XA+X$. Then [`ternary_point_load` and `ternary_diagonal_decomposition`](lean/Conway99/TernaryMomentBridge.lean) give $\ell=(I+A)f$ and $X_f^0=X_f+B^\top\mathop{\mathrm{diag}}(b)B$. Reducing the [ordered pair matrices](#prism-moments) modulo three, [`ternary_complement_bridge` and `ternary_moment_bridge`](lean/Conway99/TernaryMomentBridge.lean) give

$$
\mathcal K(X_f^0)_{ij}=-(Wb)_{(i,j)}=
\begin{cases}
0 & i=j\text{ or }i\sim j,\\
(Tb)_{(i,j)}-\ell_i-\ell_j & \text{otherwise}.
\end{cases}
$$

By [`ternary_diagonal_rows`, `ternary_complement_iff` and `ternary_mixed_plane`](lean/Conway99/TernaryMomentBridge.lean),

$$
X_f^0\mathbf 1=\Pi f-f,\qquad WBf=0\iff\mathcal K(X_f^0)=0,\qquad
\mathcal K(X_f^0)=0\implies\Pi f=f.
$$

In particular, [`ternary_complement_rank`](lean/Conway99/TernaryMomentBridge.lean) gives $\mathop{\mathrm{rank}}\nolimits_{\mathbb F_3}(WB)\ge54$.

For every ternary matrix $X$ with $\mathcal K(X)=0$, [`ternary_mixed_inverse`](lean/Conway99/TernaryMomentBridge.lean) gives $[A,[A,X]]=X$. For every $f$ and every ternary matrix $X$, [`ternary_recovery`](lean/Conway99/TernaryMomentBridge.lean) gives

$$
\bigl(X\text{ vanishes on edges},\ \mathcal K(X)=0,\ [A,X]=\nabla_F f\bigr)
\iff
\bigl(Bf=0,\ X=X_f\bigr).
$$

Symmetry, zero diagonal and opposite signs on square diagonals follow from the three conditions on the left.

### Gradients over commutative rings

For $(n,d,1,2)$ let $X$ be a matrix over any commutative ring and $z$ a vertex function over that ring. Assume $AX+XA+X=0$ and $[A,X]=\nabla_F z$. Then [`signed_gradient_constant`](lean/Conway99/SignedGradient.lean) gives $((d-1)I+A)z$ constant. With zero diagonal, [`signed_gradient_square`](lean/Conway99/SignedGradient.lean) gives $[A,\nabla_F z]=(4d-7)X$. If $X$ also vanishes on edges, [`signed_gradient_potential` and `signed_gradient_annihilator`](lean/Conway99/SignedGradient.lean) give

$$
2(d-2)z\text{ constant},\qquad 2(d-2)(4d-7)X=0.
$$

These identities hold without symmetry or sign assumptions on $X$. If in addition $X_{ij}=-X_{uv}$ around every square $iujv$, [`signed_exponent`](lean/Conway99/SignedExponent.lean) gives $6(4d-7)X=0$. At degree 14 this gives $294X=0$. The [integral test](docs/face_complex.md#an-integral-test-for-all-three-primes) deduces consequences for the Smith factors on paper.

## Verification

On 2 January 2027 the two [folded table](docs/cube_algebras.md#adjacency-from-multiplication) modules built in the working tree. A fresh reader checked the statements and definitions against the stated problems without seeing the proofs. The 18 declarations from `PairTable.reversal` through `FoldedTable.folded_table` in [Audit](lean/Conway99/Audit.lean) reported only `propext`, `Classical.choice` and `Quot.sound`. The joint export passed `leanchecker-paranoid`. This check covers the selected declarations.

<details>
<summary>Reproduce the folded table checks from the repository root</summary>

```sh
(
  set -e
  lake build +Conway99.FoldedTable
  set -- $(sed -n '/^#print axioms Conway99.PairTable.reversal$/,/^#print axioms Conway99.FoldedTable.folded_table$/s/^#print axioms //p' conway-99/lean/Conway99/Audit.lean)
  test "$#" -eq 18
  {
    printf '%s\n' 'import Conway99.FoldedTable' 'open Conway99.PairTable Conway99.FoldedTable'
    printf '%s\n' '#print FoldedTarget' '#print Orbital' '#print columns' '#print Table' '#print Invariant' '#print Generated' '#print MaskTarget' '#print encode' '#print unitMap'
    printf '#check %s\n' "$@"
    printf '#print axioms %s\n' "$@"
  } | lake env lean --stdin
  out=$(mktemp)
  trap 'rm "$out"' EXIT
  lake env leanexport Conway99.FoldedTable -- "$@" > "$out"
  lake env leanchecker-paranoid --from-export "$out"
)
```
</details>

On 1 January 2027 the three [diagonal exchange](#diagonal-exchange) modules built in the working tree. A fresh reader checked the compiled statements and definitions against the stated problems without seeing the proofs. All 26 declarations from `sign_fixed_bound` through `square_schur_closure` in [Audit](lean/Conway99/Audit.lean) reported only `propext`, `Classical.choice` and `Quot.sound`. The joint export passed `leanchecker-paranoid`. This check covers the selected declarations.

<details>
<summary>Reproduce the diagonal exchange checks from the repository root</summary>

```sh
(
  set -e
  lake build +Conway99.SquareSchur
  set -- $(sed -n '/^#print axioms Conway99.Correspondence.sign_fixed_bound$/,/^#print axioms Conway99.Correspondence.square_schur_closure$/s/^#print axioms //p' conway-99/lean/Conway99/Audit.lean)
  test "$#" -eq 26
  {
    printf '%s\n' 'import Conway99.SquareSchur' 'open Conway99.Correspondence'
    printf '%s\n' '#print jaegerOver' '#print orderedCoefficients' '#check far_mode_iff' '#check exchange_entry' '#check positive_far_rank'
    printf '#check %s\n' "$@"
    printf '#print axioms %s\n' "$@"
  } | lake env lean --stdin
  out=$(mktemp)
  trap 'rm "$out"' EXIT
  lake env leanexport Conway99.SquareSchur -- "$@" > "$out"
  lake env leanchecker-paranoid --from-export "$out"
)
```

</details>

On 1 January 2027 the targeted modules and their dependencies built in the working tree. A fresh reader checked the compiled statements and definitions against the stated problems without seeing the proofs. All 200 declarations from `meetings_four` through `signed_exponent` in [Audit](lean/Conway99/Audit.lean) reported only `propext`, `Classical.choice` and `Quot.sound`. The joint export passed `leanchecker-paranoid`. This check covers the selected declarations.

<details>
<summary>Reproduce the face, period and counting checks from the repository root</summary>

```sh
(
  set -e
  lake build +Conway99.EndpointRigidity +Conway99.FaceReduction \
    +Conway99.VertexMoment +Conway99.TernaryTransport +Conway99.SignedExponent
  set -- $(sed -n '/^#print axioms Conway99.Correspondence.meetings_four$/,/^#print axioms Conway99.Correspondence.signed_exponent$/s/^#print axioms //p' conway-99/lean/Conway99/Audit.lean)
  test "$#" -eq 200
  {
    printf 'import %s\n' Conway99.EndpointRigidity Conway99.FaceReduction \
      Conway99.VertexMoment Conway99.TernaryTransport Conway99.SignedExponent
    printf '#check %s\n' "$@"
    printf '#print axioms %s\n' "$@"
  } | lake env lean --stdin
  out=$(mktemp)
  trap 'rm "$out"' EXIT
  lake env leanexport Conway99.EndpointRigidity Conway99.FaceReduction \
    Conway99.VertexMoment Conway99.TernaryTransport Conway99.SignedExponent -- "$@" > "$out"
  lake env leanchecker-paranoid --from-export "$out"
)
```

</details>

On 1 January 2027 the four [prism profile](docs/prism_profile.md) modules built in the working tree. All 35 declarations from `prism_weights` through `prism_improvement` in [Audit](lean/Conway99/Audit.lean) reported only `propext`, `Classical.choice` and `Quot.sound`. A fresh reader checked the compiled statements and definitions against the problem and the scalar system without seeing the proofs. The targeted export passed `leanchecker-paranoid`.

<details>
<summary>Reproduce the prism profile checks from the repository root</summary>

```sh
(
  set -e
  lake build +Conway99.PrismRemainder
  set -- $(sed -n '/^#print axioms Conway99.Correspondence.prism_weights$/,/^#print axioms Conway99.Correspondence.prism_improvement$/s/^#print axioms //p' conway-99/lean/Conway99/Audit.lean)
  test "$#" -eq 35
  {
    printf '%s\n' 'import Conway99.PrismRemainder'
    printf '#check %s\n' "$@"
    printf '#print axioms %s\n' "$@"
  } | lake env lean --stdin
  out=$(mktemp)
  trap 'rm "$out"' EXIT
  lake env leanexport Conway99.PrismRemainder -- "$@" > "$out"
  lake env leanchecker-paranoid --from-export "$out"
)
```

</details>

On 1 January 2027 the six targets below built, including the dependencies for both endpoints. Independent readers translated the compiled statements for the endpoint, trace and subspace results and checked the definitions without seeing the proofs. The 53 declarations in the joint export reported only `propext`, `Classical.choice` and `Quot.sound`. The export passed `leanchecker-paranoid`. This check covers the selected declarations. The graph conversion lemmas now live in [GraphConversion](lean/Conway99/GraphConversion.lean) so the dimension proofs can build independently of the older automorphism searches.

<details>
<summary>Reproduce the endpoint and trace checks from the repository root</summary>

```sh
lake build +Conway99.JointBarrier +Conway99.MarkResidual +Conway99.DiagonalCeiling +Conway99.TauCubicSplit +Conway99.ResidueLattice +Conway99.GraphConversion
(
  set -e
  set -- \
    Conway99.Correspondence.diagonal_gap_nonneg Conway99.Correspondence.apex_bound Conway99.Correspondence.apex_row \
    Conway99.Correspondence.square_tips_gap Conway99.Correspondence.square_tips Conway99.Correspondence.cube_budget \
    Conway99.Correspondence.weighted_ceiling Conway99.Correspondence.tip_ceiling Conway99.Correspondence.tip_ceiling_bounds \
    Conway99.Correspondence.tip_ceiling_periods Conway99.Correspondence.weighted_step_fold Conway99.Correspondence.weighted_mixed_fold \
    Conway99.Correspondence.step_fold Conway99.Correspondence.mixed_fold Conway99.Correspondence.weighted_bent_test \
    Conway99.Correspondence.first_test Conway99.Correspondence.edge_eight Conway99.Correspondence.square_lower_eight \
    Conway99.Correspondence.joint_cube_bound Conway99.Correspondence.joint_endpoint Conway99.Correspondence.joint_ceiling \
    Conway99.Correspondence.joint_cube_ceiling Conway99.Correspondence.endpoint_trace Conway99.Correspondence.bend_coincidences \
    Conway99.Correspondence.bend_prisms Conway99.Correspondence.eight_obstruction Conway99.Correspondence.lower_endpoint \
    Conway99.Correspondence.bent_seven Conway99.Correspondence.bent_six Conway99.Correspondence.prism_interval \
    Conway99.Correspondence.mixed_frame_dual Conway99.Correspondence.mixed_gram_residual Conway99.Correspondence.mixed_family_residual \
    Conway99.Correspondence.mixed_residual Conway99.Correspondence.mixed_gram Conway99.Correspondence.mixed_family \
    Conway99.Correspondence.mixed_test Conway99.Correspondence.weighted_residual Conway99.Correspondence.mixed_barrier \
    Conway99.Correspondence.bent_barrier Conway99.Correspondence.joint_barrier Conway99.Correspondence.tip_fourth_pos \
    Conway99.Correspondence.tip_residual Conway99.Correspondence.residual_ceiling Conway99.Correspondence.residual_target \
    Conway99.Correspondence.residual_endpoint \
    Conway99.Correspondence.frame_credit_zero Conway99.Correspondence.frame_fit Conway99.Correspondence.tip_credit \
    Conway99.Correspondence.subspace_error Conway99.Correspondence.mark_subspace Conway99.Correspondence.mark_endpoint \
    Conway99.Correspondence.mark_target
  {
    printf '%s\n' 'import Conway99.JointBarrier' 'import Conway99.MarkResidual'
    printf '#print axioms %s\n' "$@"
  } | lake env lean --stdin
  out=$(mktemp)
  trap 'rm -f "$out"' EXIT
  lake env leanexport Conway99.JointBarrier Conway99.MarkResidual -- "$@" > "$out"
  lake env leanchecker-paranoid --from-export "$out"
)
```

</details>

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
