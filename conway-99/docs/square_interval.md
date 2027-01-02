# The square dimension

[Current results](../PROOF.md) · [Rank of the 36 columns](fringe_rank.md) · [39-vertex formalization](outer_test.md)

## Derivations by question

Read one section at a time. These paper arguments retain the original notation, order and equation labels. A link to a Lean lemma inside a calculation establishes only that step.

- [Small rank after prescribing columns](derivations/column_rank.md#small-rank-after-prescribing-columns)
- [Three zero columns at once](derivations/triangle_columns.md#three-zero-columns-at-once) · [When the witness can be real](derivations/triangle_columns.md#when-the-witness-can-be-real)
- [Classification at rank two](derivations/minimum_rank.md#classification-at-rank-two)
- [The positive pair cut space](derivations/pair_products.md#the-positive-pair-cut-space) · [The commuting space at rank four](derivations/pair_products.md#the-commuting-space-at-rank-four) · [Products on squares](derivations/pair_products.md#products-on-squares)
- [Removing columns by edge circulations](derivations/edge_circulations.md#removing-columns-by-edge-circulations)
- [Removing columns of periods](derivations/restricted_periods.md#removing-columns-of-periods) · [A test for the lower bound at the same triangle](derivations/restricted_periods.md#a-test-for-the-lower-bound-at-the-same-triangle)
- [Tests using the neighbors of one vertex](derivations/neighbor_tests.md#tests-using-the-neighbors-of-one-vertex)
- [Vanishing on several triangles through a vertex](derivations/triangle_vanishing.md#vanishing-on-several-triangles-through-a-vertex) · [Extension from eight labels](derivations/triangle_vanishing.md#extension-from-eight-labels)
- [Compression onto the 84 sites](derivations/root_compression.md#compression-onto-the-84-sites) · [The 1008 squares near a root](derivations/root_compression.md#the-1008-squares-near-a-root)
- [Comparing the two spaces on the same columns](derivations/commuting_pairs.md#comparing-the-two-spaces-on-the-same-columns)
- [A binary test after removing 22 vertices](derivations/binary_tests.md#a-binary-test-after-removing-22-vertices) · [Binary equations on a triangle](derivations/binary_tests.md#binary-equations-on-a-triangle)
- [Binary perimeters outside a neighborhood](derivations/binary_perimeters.md#binary-perimeters-outside-a-neighborhood) · [Binary edge weights at a triangle](derivations/binary_perimeters.md#binary-edge-weights-at-a-triangle)
- [Eight zero columns with no exterior triangle](derivations/square_columns.md#eight-zero-columns-with-no-exterior-triangle) · [A square and its four triangles](derivations/square_columns.md#a-square-and-its-four-triangles)
- [The full neighborhood of a triangle](derivations/outer_support.md#the-full-neighborhood-of-a-triangle) · [Matrices supported outside a triangle](derivations/outer_support.md#matrices-supported-outside-a-triangle)
- [Testing the equations on 39 vertices](derivations/fringe_equations.md#testing-the-equations-on-39-vertices)
- [Low ranks on the positive eigenspace](derivations/positive_forms.md#low-ranks-on-the-positive-eigenspace)
- [Shortening on a set of vertices](derivations/local_systems.md#shortening-on-a-set-of-vertices) · [Compression of the full space](derivations/local_systems.md#compression-of-the-full-space) · [A local system on nonedges](derivations/local_systems.md#a-local-system-on-nonedges)
- [Families indexed by vertices](derivations/vertex_families.md#families-indexed-by-vertices) · [Projected columns at a vertex](derivations/vertex_families.md#projected-columns-at-a-vertex)
- [Relations independent of the local rules](derivations/tensor_relations.md#relations-independent-of-the-local-rules) · [What must change](derivations/tensor_relations.md#what-must-change)
- [A signed form on the periods](derivations/period_signs.md#a-signed-form-on-the-periods) · [Two projections and their signs](derivations/period_signs.md#two-projections-and-their-signs) · [What grids can supply](derivations/period_signs.md#what-grids-can-supply)

## Question on 30 December 2026

[Conway's Problem 2](https://oeis.org/A248380/a248380.pdf#page=1) is the existence question in the [locked statement](../lean/Conway99/MathlibStatement.lean). [Brouwer's table](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html) lists the parameter set as undecided. This note asks, for **every** finite simple graph with parameters $(99,14,1,2)$, including a graph with trivial automorphism group, whether
```math
450\le m\le550,\qquad
m=\dim_{\mathbb Q}\{X\in D:AX+XA+X=0\}.
```
Here $A$ is adjacency, and $D$ consists of symmetric matrices supported on distinct nonadjacent pairs with opposite entries on the two diagonals of each square. This is [`squareSpace`](../lean/Conway99/ShiftTrace.lean) in the repository notation. The [lower estimate](../lean/Conway99/EdgeNine.lean) and [upper estimate](../lean/Conway99/RunTotal.lean) at the start of this analysis give $289\le m\le723$. The [balanced space](archive/balanced_dimension.md) has dimension $b$ and uses different equations. The proposed interval for $m$ would still leave existence open. Contradictory bounds on the same dimension would answer the question negatively.

The question is which linear dependencies can be constructed and which can be excluded directly from the incidence geometry. The work here is on paper. Following Adam's direction of 30 December, this project has stopped using trace and moment estimates on either bound.


**Status.** The interval remains open. The [triangle theorem](derivations/triangle_columns.md#three-zero-columns-at-once) gives one triangle $T$ at which prescribing three zero columns costs at most 52 dimensions modulo rotations. It yields the following tests for the same $T$.

| Assumption | Consequence on paper |
|---|---|
| The existing $m\ge289$ | At least six independent classes have representatives with these columns zero. |
| $m\ge450$ | At least 167 independent classes have such representatives. |
| $m\ge551$ | At least 268 independent classes have such representatives. On any linear choice of these representatives, some nonzero [real member](derivations/triangle_columns.md#when-the-witness-can-be-real) has mixed block rank at most 29. |

At **every root**, [the 1008 squares that meet its closed neighborhood](derivations/root_compression.md#testing-only-at-the-boundary) give at least 808 independent equations even on a restricted space of forms. The full rank target is $1529$ to $1629$. A [comparison with commuting matrices](derivations/commuting_pairs.md#comparing-the-two-spaces-on-the-same-columns) gives $2m\le1011+w_x$. Here $w_x$ counts independent pairs agreeing on the neighborhood columns. A choice of one diagonal on each of the 1071 exterior squares determines the pair from its difference. If $m\ge551$, at least 91 pairs are required at every root.

Separately, $m\le449$ requires at least 13 independent negative blocks missed by the [tests on any seven neighbors](derivations/neighbor_tests.md#how-the-tests-bear-on-the-two-bounds).

The [binary test](derivations/binary_tests.md#seventy-one-equations-at-a-vertex) gives $2m+r_x\le1897$ for the rank $r_x$ of all parity equations on the 1071 exterior variables. Rank 796 at one root would suffice. If $m\ge551$, at least 276 independent binary solutions survive at every root. [At most 43](derivations/binary_perimeters.md#binary-perimeters-outside-a-neighborhood) come from adding edge weights around each square, leaving at least 233 independent classes. One can separately force [22 zero vertex columns](derivations/binary_tests.md#a-square-and-three-of-its-tips) on a nonzero binary solution. A lift to rational matrices is not asserted.

The [equations on small sets](derivations/binary_tests.md#binary-equations-on-a-triangle) have ranks 71 at a vertex, 131 at the two ends of an edge and between 172 and 180 at a triangle. The last estimate uses [a bound for a space of binary functions on triples](derivations/binary_tests.md#a-bound-for-the-binary-triple-assignments). These ranks cannot be added without controlling their overlap.

The [compression to 84 sites](derivations/root_compression.md#compression-onto-the-84-sites) restricts the mixed block to eigenvectors vanishing on the root and its neighbors. Its kernel has dimension at most 309. The [neighbor tests](derivations/neighbor_tests.md#tests-using-the-neighbors-of-one-vertex) give at least 592 independent square equations on two smaller families via a [restriction on signed triples of axes](derivations/neighbor_tests.md#why-the-negative-kernel-needs-all-seven-axes). If $m\ge551$, at least 18 compressed classes modulo rotations and [at least 219 classes of positive forms](derivations/neighbor_tests.md#how-the-tests-bear-on-the-two-bounds) admitting a local correction are required.

**A three-unit interval from a restriction of periods.** The [symmetric construction](derivations/restricted_periods.md#removing-columns-of-periods) gives $298+q-k\le m\le301+q-k$ for **any** two triangles sharing a vertex. Here $q$ counts period classes with a choice of representative vanishing on those five columns, in the enlarged space defined there. It remains to estimate $q$. The loss estimate holds separately for each pair of triangles.

**Allowing edge entries.** The [edge circulation construction](derivations/edge_circulations.md#removing-columns-by-edge-circulations) identifies the same quotient with one in which every class has a representative vanishing on any given triangle. For every two triangles through one vertex, at most eight dimensions are lost. Thus $m\ge551$ forces at least 312 independent classes on each such five-set. A [real representative](derivations/edge_circulations.md#consequences-for-real-representatives) can then be chosen with mixed block rank at most 26. The zero columns apply to the extended representative. Requiring all edge entries to vanish again could change them.

**The first possible rank.** For $X\ne0$ in the square space the block $P_F X P_E$ has rank at least two. The [classification at equality](derivations/minimum_rank.md#classification-at-rank-two) below gives exactly the 231 lines of single triangle rotations, even over $\mathbb C$. Thus the real witness in the last row has rank between three and 29. The classification does not exclude that range.

For the [lower-bound test](derivations/restricted_periods.md#a-test-for-the-lower-bound-at-the-same-triangle), impose just $P_E X P_E=0$ on the signed square matrices. Let $\nu_T$ be the dimension of their remaining negative blocks $P_F X P_F$ when both $X$ and that block vanish on the chosen three columns. Then $m\ge453-\nu_T$. Failure of the lower target would require at least four independent such blocks. Their exclusion is open.

There is also a [vanishing result for several triangles](derivations/triangle_vanishing.md#vanishing-on-several-triangles-through-a-vertex). At $m\ge551$, for any vertex of the selected triangle we can add two more triangles through that vertex. At least fourteen independent classes survive simultaneous vanishing on all seven vertices and on a projected neighborhood block. At $m\ge450$ the analogous count with one more triangle is at least seventeen.

The [completed square theorem](derivations/square_columns.md#a-square-and-its-four-triangles) gives one square whose four side triangles together cost at most 317 dimensions modulo rotations. It reduces $m\le550$ to an upper bound of **two** on the dimension of classes admitting eight vanishing columns at the selected square. The [eight-column count at a root](derivations/square_columns.md#eight-zero-columns-with-no-exterior-triangle) concerns another set and excludes only short combinations of rotations.

For any triangle let $a$ be the rank of reading the 36 neighbor columns and $c$ the number of components on those 36 vertices. The [column support theorem](derivations/outer_support.md#matrices-supported-outside-a-triangle) gives $a\le m\le a+16+3c\le a+34$ on paper, with an error at most 19 for a connected neighborhood. The [uniform bound in Lean](../lean/Conway99/OuterGram.lean) is 45. It would suffice to show $450\le a\le534-3c$ at one triangle. These bounds on $a$ are open.

A [test on 39 vertices](derivations/fringe_equations.md#testing-the-equations-on-39-vertices) starts with 2079 independent signed square variables. Impose $LX=0$ on the columns at a triangle and its 36 neighbors, then 153 scalar equations and $c-1\le5$ additional columns chosen as in (O2). If $h$ is the resulting nullity, then $h-15\le m\le h$ on paper. In particular $465\le h\le550$ would suffice. These bounds on $h$ remain open. A [shorter test](derivations/positive_forms.md#a-smaller-set-of-scalar-checks) keeps 62 of the 153 scalar checks and has error at most 98. A [structural restriction](derivations/positive_forms.md#low-ranks-on-the-positive-eigenspace) used here says that a nonzero symmetric form of rank at most three supported outside the triangle neighborhood, zero on the diagonal and edges and with image in $E$, requires at least three pairwise anticomplete prisms with the same three tips. On the lower side $m\le449$ would force at least $134+g$ independent [negative blocks with five-column lifts](derivations/restricted_periods.md#five-zero-columns-of-the-lift), where $g$ counts grids.

The [neighborhood calculation](derivations/outer_support.md#the-full-neighborhood-of-a-triangle) identifies a separate obstruction on sixty vertices. It remains to exclude such representatives at the selected triangle or establish the stated comparison of neighborhood ranks. Other sections study [solutions supported near a set](derivations/local_systems.md#shortening-on-a-set-of-vertices), [linear families of solutions](derivations/vertex_families.md#families-indexed-by-vertices), and [how many periods grids can supply](derivations/period_signs.md#what-grids-can-supply).

## Linear algebra used throughout

Write $M$ for the square space. The adjacency relation is $A^2=12I-A+2J$ with $J$ the all-ones matrix. In addition to constants the vertex space has eigenspaces $E,F$ at $3,-4$, of dimensions $54,44$. Their projections are
```math
 P_E=(4I+A-2J/11)/7,\qquad P_F=(3I-A+J/9)/7.
```
The mixed equation $AX+XA+X=0$ on symmetric matrices holds exactly when $X=B+B^t$ with $B=P_F X P_E$. This follows by restriction to the eigenblocks. Such matrices kill constants. For any set $S$, write $E_S,F_S$ for vectors in the respective eigenspaces vanishing on $S$. We work over the rationals unless another field is specified.

The neighborhoods are matchings of seven edges. Thus the 693 edges lie in 231 triangles and every nonedge determines its unique square. A triangle rotation is $[A,K]=AK-KA$ for a skew matrix with unit cyclic weights on that triangle and zero elsewhere. Its row sums vanish. The quadratic relation makes the commutator mixed, and the skew weights cancel at edges, on the diagonal and in the sum of the two opposite entries. These 231 matrices are [independent](../lean/Conway99/SquareSplit.lean). Write $R$ for their span.
