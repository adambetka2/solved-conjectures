# Signed transport

28 December 2026. Target the negation of [Conway99Problem](../../lean/Conway99/Statement.lean), using the [source and scope](../literature_status.md) already recorded. [Brouwer's table](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html) marks these parameters undecided. The graph could be asymmetric. An obstruction for every orientation would settle existence only if the graph also forces an orientation violating it.

The question here is whether the negative-loop obstruction from [square transport](../square_transport.md) persists after allowing errors on a proper set of vertices. Compare three-step walks at two unaffected endpoints, sum their imbalance on the second neighbourhood of one endpoint and charge the excess to edges between defective vertices.

## Local obstruction

Let B be the adjacency matrix of a cyclic orientation, one directed cycle on each triangle. Write W for its transpose. Both have row sum seven. A good vertex sees parallel opposite sides on every incident square. Let S comprise the remaining vertices. The bound is $|S|\ge27$ for every cyclic orientation. The [directed transport argument of Cinna Davis and OpenAI Codex](https://itsdavis.com/solved-conjectures/results/conway-99-transport/directed/) rules out $S=\varnothing$. Their argument with three-step walks is the starting point here. The question is quantitative, and no priority claim is intended.

## Statements

Let $G$ be any finite simple graph with parameters $(99,14,1,2)$. Write $e(S)$ for the number of unordered edges induced by S. The namespace is `Conway99.Transport`.

* [`square_mass` and `square_defects`](../../lean/Conway99/ParallelSquares.lean). For every cyclic orientation and every S containing all vertices on squares with a nonparallel pair of opposite sides,
```math
 546|S|+30e(S)\ge16632,\qquad |S|\ge27.
```
  In particular a set of size 27 must induce at least 63 edges. The bound counts distinct vertices, which need not lie on the same square.
* [`reversal_of_mass` and `forced_reversal`](../../lean/Conway99/ParallelSquares.lean). Fix S satisfying $546|S|+30e(S)<16632$, or just $|S|\le26$. Remove the square moves for squares contained in S. Some ordered edge can still be carried to its reverse. The moves allow rotations of a directed edge around a triangle and transport to the parallel opposite edge of a retained square. Moves can be followed in either direction. All triangle rotations remain available. The theorem leaves the edge and length unspecified.
* [`parallel_defects`](../../lean/Conway99/ParallelSquares.lean) is the corresponding bound in terms of rows of the two-step walk matrices.

These are restrictions on any putative graph, including an asymmetric one. [Davis and Codex](https://itsdavis.com/solved-conjectures/results/conway-99-transport/) obtain connectivity of all ordered edges using just square moves when none are removed. Here a reversal survives removal of a specified family of squares with triangle rotations available.

## Equations

Put $W=B^t$. Each edge belongs to one triangle, so the seven triangles through any vertex give seven outgoing and seven incoming edges. At a good root x, let P consist of the vertices reached from x by two directed paths of length two, and Q the corresponding set for W. The square condition gives the row identities
```math
 (B^2)_{x,*}=W_{x,*}+2\mathbf1_P^t,\qquad
 (W^2)_{x,*}=B_{x,*}+2\mathbf1_Q^t,\qquad
 (BW)_{x,*}=(WB)_{x,*}.
```
For a nonneighbor the two paths around the square run either both forward, both backward, or through one common source and one common sink. Adjacent pairs use the unique triangle. Summing gives $|P|=|Q|=21$.

Fix $y\in P$. Write i and o for the numbers of incoming and outgoing edges at y within P, and j and k for those from and to Q. The entries at $(x,y)$ of $B^3,B^2 W,W^2 B,W^3$ are $2i,2o,2+2j,2k$. Write $t=(BWB)_{xy}$ and $u=(BWW)_{xy}$. In a three-step word the first two letters commute at x. Using $A=B+W$ and $A^2=12I-A+2J$, expand $BA^2, WA^2,A^2W$ at $(x,y)$ to obtain
```math
 2i+2o+t+u=12,\quad 2k+2+2j+t+u=14,\quad 2k+2o+2u=14.
```
Since $W^2\ge B$ entrywise, $u\ge 2$. Therefore $i+o=j+k$ and $o+k\le5$. If y is also good, the last two letters commute at y. Thus $t=2o$ and $u=2+2j$, giving
```math
 i+2o+j=5,\qquad o+2j+k=5.
```

At two good endpoints, both i and k are zero or at least three. Here is the count for i. The directed three-step walks from x to y have two middle layers, each of size i. Each vertex of either layer is joined to two in the other by the two-step identities, since the endpoints have no common source or sink. Two first-layer vertices cannot share two second-layer neighbours because x would be a third common neighbour. Equivalently, if U consists of i neighbours of y, at most $i(i-1)/2$ other vertices can see two members of U. This is [`fan_bound`](../../lean/Conway99/SignedTransport.lean), proved by the [adjacency moment identity](../../lean/Conway99/AdjacencyRigidity.lean). Reversing the orientation gives the bound for k.

[SignedTransport.lean](../../lean/Conway99/SignedTransport.lean) combines these implications. At good y one has $4+4j\le2(i-o)$. At exceptional y the unconditional inequalities give $2(o-i)\le5+j$. Sum over P, then reverse all arrows and sum over Q. The internal differences cancel. A cross edge from Q to P contributes positively only when both ends are exceptional. Thus, writing $k_x=|(P\cup Q)\cap S|$ and $e_x$ for the number of directed edges from $Q\cap S$ to $P\cap S$,
```math
 168\le9k_x+2e_x.
```
A fixed exceptional vertex can occur in P for at most 21 roots, and likewise in Q, by the fan bound with seven neighbours. A fixed directed edge $z\to y$ counted by $e_x$ leaves just six out-neighbours of z available as the two intermediates from z to x, since y is nonadjacent to x. The fan bound gives at most 15 roots. Summing over the $99-|S|$ good roots proves the weighted inequality.

For $s=|S|$, the second moment of $d(v)=|N(v)\cap S|$ is $12s+2s^2-2e(S)$. Apply $d^2\ge11d-30$ inside S and $d^2\ge5d-6$ outside, valid for integer d. This gives
```math
 14 e(S)\le2s^2-34s+594.
```
Combined with the weighted inequality this excludes $s\le26$.

## From directions to a loop

On ordered edges take the equivalence relation generated by the permitted moves and their simultaneous reversals. If no ordered edge reaches its reverse, assign a distinct number to each class. Orient each edge in the direction with lower class number. Both the class and its reverse are preserved by transport, so this orientation cycles on every triangle and is parallel outside S. The weighted inequality rules it out. Lean uses a quotient representative and a finite embedding for the class ordering. There is no search over orientations.

## Removing triangle rotations

[`square_reversal` and `square_reversal_small`](../../lean/Conway99/SquareReversal.lean) require S to induce a triangle-free graph, in addition to the respective numerical conditions. They obtain the reversal with square moves alone. Here is why the extra hypothesis works.

If no reversal occurs, ordering the classes of directed edges as above gives an orientation parallel on every retained square. We must now deduce cyclicity. Adapt the [Davis and Codex divergence argument](https://itsdavis.com/solved-conjectures/results/conway-99-transport/directed/) to missing squares. Write $r_x$ for outdegree minus indegree and $r_x^L$ for the same difference inside a triangle L containing x. Each L has a vertex x outside S. For each of its two sides xy through x the other twelve neighbours of x correspond bijectively to the other twelve neighbours of y, by opposite edges of retained squares. The external contributions agree, so
```math
 r_x-r_x^L=r_y-r_y^L.
```
Using both sides at x proves equality at all three vertices, even along the third side. The three local differences sum to zero. Summing the resulting identities over the seven triangles through each vertex yields
```math
 (14I-A)r=3r.
```
Hence $Ar=11r$. Applying the adjacency identity gives $120r=2Jr$, so r is constant and thus zero. Every triangle has equal local differences, hence zero local differences, and therefore cycles. The weighted bound again gives a contradiction.

## What remains

A disproof by this route requires a reason, independent of the above argument, that every putative graph admits a cyclic orientation with $546|S|+30e(S)<16632$ for some allowed exceptional set S. Equivalently for that set one would need a consistent separation of each ordered edge from its reverse under the retained moves. Simply choosing signs on a spanning tree fails because the omitted links may reverse them. The real right inverse from the unsigned calculation controls additive changes in triangle measurements. It imposes no such sign consistency.

## Scope of the analogy

The first-order calculation in [square transport](../square_transport.md) and the sign change along a loop were motivated by Gromov 42 and 3.A. The Lean arguments here use the graph axioms. The smooth-manifold theorems are not hypotheses. A signed commutator can vanish on both diagonals of an individual directed square where both opposite pairs fail parallelism. This is why the local proof tracks the two-step matrices separately.

## Verification

Run from the repository root.

```sh
lake build +Conway99.SquareReversal
lake env lean --stdin <<'LEAN'
import Conway99.SquareReversal
#print axioms Conway99.Transport.parallel_defects
#print axioms Conway99.Transport.square_mass
#print axioms Conway99.Transport.square_defects
#print axioms Conway99.Transport.reversal_of_mass
#print axioms Conway99.Transport.forced_reversal
#print axioms Conway99.Transport.square_reversal
#print axioms Conway99.Transport.square_reversal_small
LEAN
```

A fresh statement reviewer checked the definitions and quantifiers without opening the proofs. A local export of these seven roots passed `leanchecker-paranoid --from-export`. All seven axiom reports gave only `propext`, `Classical.choice` and `Quot.sound`. The three modules are covered by the Conway99 library glob in [Lake](../../../../../lakefile.toml).

## Seven signs and small witnesses

This section is an informal deduction for further investigation. The Lean checks above do not include it.

Call a set R of roots feasible if one cyclic orientation of the whole graph is parallel at every root in R. No requirement is imposed at the other vertices. A candidate local-to-global statement is that every infeasible R contains an infeasible subset of at most 15 roots. This bounds the number of roots carrying constraints, not the number of graph vertices involved.

**One root.** Fix x. Its fourteen neighbours come in seven pairs. Let the sign at a neighbour a record whether the edge points out of x. Join mates in a graph H on the fourteen neighbours. For each a, its twelve neighbours off the triangle through x are labelled by the other parent b at x. These labels run bijectively through the twelve neighbours of x off that triangle, by the two common neighbours of a nonadjacent pair. Each of the six remaining triangles at a pairs two such labels b,c. Add an edge bc to H for each pairing, keeping multiplicities. At a, parallelism forces the two edges to the labelled points to have the signs of b and c. Cyclicity requires these signs to be opposite. Conversely these opposite signs determine a cyclic orientation on each of the six triangles. No external triangle is assigned by two distinct neighbours of x, since adjacent neighbours of x have x as their unique common neighbour.

Thus x is feasible exactly when H is bipartite. Each label occurs once for each of twelve choices of a and once in its mate pair, giving degree 13. For adjacency M, the quadratic form of 13I+M is the sum of squared endpoint sums over the edges. Feasibility requires a kernel vector nonzero on every coordinate. Singularity alone detects at least one bipartite component.

**Transport between roots.** Fix an anchor x in R. Choose a reference cycle on each of the 231 triangles. The seven triangles through x have seven unknown orientation signs. The patch at y consists of every triangle containing y or one of its neighbours. For each y in R fix a path from x to y of length at most two. Across an edge ab, knowing the orientations of the seven triangles through a determines the seven through b whenever a or b is required good. The shared triangle is already assigned. For each other triangle at b, choose one of its other vertices u. The nonadjacent pair a,u has a common neighbour besides b, giving a square and forcing the sign of the edge bu. This is a signed copy of a known sign. Any disagreement from the other choice of u will be tested below.

On a two-edge path x,p,y the first step uses x and the second uses y. There is no assumption at p. One more step out from y predicts every orientation in its patch. Each prediction is a signed copy of a single anchor variable and uses at most three square moves. Fix the choices separately for each patch, independent of all other roots.

**Exact equations.** Test parallelism on every square at y using the predicted patch signs. Equate the predictions for every triangle in any two patches. These are necessary, and sufficient because matching patch assignments glue and untouched triangles can be oriented arbitrarily. Each equation uses the anchor and at most two additional roots. In bits every equation has the form
```math
 t_i+t_j=b\quad\text{over }\mathbb F_2.
```
This includes constant contradictions when i=j. Common reversal leaves the equations unchanged, so their coefficient vectors span a space of dimension at most six. Select a basis of the coefficient rows. If the full system is inconsistent, at least one other row has a right side different from that predicted by its linear combination of the basis. These at most seven equations already contradict one another. Retain the anchor and the at most two roots per equation. Their derivations remain necessary with only those roots required good, proving the proposed bound $1+2\cdot7=15$.

In the original graph each overlap equation transports between two anchor triangles by at most six square moves. Each single-patch parallelism test needs at most six as well, since one of the opposite sides touches the patch root and uses at most two moves to predict. The inconsistent equations form a signed multigraph with a negative cycle on at most seven anchor indices, allowing a loop or parallel pair. Lifting that cycle therefore costs at most 42 square moves, with unrestricted triangle rotations. This counts moves and says nothing about the order of the square fundamental group.

By the verified 27-vertex bound, any 73 roots would have to contain such a witness. A structural disproof could instead force one 73-root set in which these small contradictory patterns cannot occur. The argument does not establish that exclusion. No subset enumeration is needed for the reduction.

## Components and prisms

Informal refinement of the seven-sign argument. Only the inputs [prism_count](../../lean/Conway99/PrismIncidence.lean) and [prism_cap](../../lean/Conway99/GridTrade.lean) are invoked from the existing Lean prism results. The deductions below await formalization.

Let $c_x$ be the number of connected components of the local graph H at x, regardless of bipartiteness. The mate edges partition its vertices into seven axes, so each component is a union of axes. If H is bipartite, there is one free sign per component. Otherwise x alone is infeasible.

Fix a diagonal from x to a nonneighbour y with parents a,b. Write A,B for the mates of a,b. Consider the triangle on the edge by. Its third vertex has parents b and some d, and b's local pairing joins a to d in H. In particular d is in a's component and d is neither a nor a member of b's axis. If a's axis is a component by itself, the only choice is A. In that case the lines $`\{x,a,A\}`$ and $`\{b,y,y_{bA}\}`$ form a prism by the three edges $xb,ay,Ay_{bA}$. The same implication holds when the component consists of precisely the axes of a and b. Interchanging a and b gives the other direction. These are distinct prism incidences. This argument makes no global coverage assumption.

If $c_x\ge6$, the partition into components either consists entirely of singleton axes or has exactly one double and five singletons. In the latter case the ten pairs of singletons and the one pair inside the double force both prism directions. Every other pair forces at least one. Each axis pair gives four ordered diagonals based at x. Thus x contributes at least $4(21+11)=128$ prism incidences, and all 84 diagonals there are covered.

Let h count these roots. Any other root has at least $h-14$ nonneighbours among them, with at least one prism incidence per such diagonal by reversing its endpoints. Counting ordered diagonals, not unordered squares, gives
```math
128h+(99-h)(h-14)\le12P\le12\cdot849=10188.
```
The left side at 67 is 10272 and it is increasing up to 99. Therefore $h\le66$.

Every set of 73 roots contains at least seven anchors with $c_x\le5$. Choose one. If it is locally feasible, substitute the signed component variables in the patch equations above. Local constraints at x are automatic, and simultaneous reversal still removes one degree of freedom. An inconsistent system then has a certificate of at most $c_x$ rows, using at most $1+2c_x\le11$ roots. Each component identification is justified at x alone. Thus **every set of 73 roots must contain an infeasible subset of at most 11 roots**. This does not assert that every minimal obstruction in the graph has size at most 11. The bound also does not reduce the 42-move length estimate, since identifying variables inside a component may cost additional moves.

When $c_x=1$ and x is feasible, the anchor patch is determined up to overall reversal. Any compatible patch at y is then unique once the sign at x is fixed, by transport along the path through a common neighbour. A disagreement requires just x and at most two other roots. If all roots in a set are of this type and every pair is feasible, normalize their patch signs against one anchor. Each pair of normalized patches agrees because it agrees up to sign and there is a triangle common to that pair and the anchor. To see the triple intersection, take a common neighbour p of the first two roots. If p lies in the third closed neighbourhood use any triangle through p. Otherwise take a common neighbour q of p and the third root and use the triangle on pq. Hence in this special case a conflict must already occur in a pair.
