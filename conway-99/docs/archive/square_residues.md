# Square equations modulo seven

## Target on 30 December 2026

Keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) and the [locked statement](../../lean/Conway99/MathlibStatement.lean), including asymmetric graphs. For any finite graph with Mathlib parameters $99,14,1,2$ seek
```math
450\le m\le550,\qquad m=\dim_{\mathbb Q}\mathrm{squareSpace}(G).
```
[Brouwer's table](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html) lists the existence question as undecided. A pair of incompatible bounds on the same dimension would settle the negative answer. The [literature record](../literature_status.md#before-starting-work) compares prior ranks. [ProofAtlas](https://www.proofatlas.ai/collaboration/conways-99-graph-conjecture/) discusses the square-zero Seidel matrix, its line lattice and an upper bound of 42 for its rank. The [partner calculation](prism_kernel.md) uses deletion in a line Gram matrix. Here we use reductions of integral eigenvectors at both eigenvalues and pair them on the 2079 individual squares. The construction uses the [rational dimension identity](../../lean/Conway99/BalancedMargins.lean) and [integral reduction](../../lean/Conway99/PrimeReduction.lean).

## Paired coordinates

Let $A$ be adjacency and $S=I+2A-J$ over $\mathbb F_7$, using the sign of `PrismRank.seidel`. Let $E,F$ be the reductions modulo seven of **all integral eigenvectors** at eigenvalues $3,-4$, respectively. Both lie in the same eigenspace in characteristic seven. Their dimensions are 54 and 44. Write $r=\dim(E\cap F)$.

Let $E\odot F$ be the span of $ef^t+fe^t$ for $e\in E,\ f\in F$. Consider the map on this space taking the coordinate $X_{ij}+X_{uv}$ at each square $i,u,j,v$ and let $t$ be its nullity. There are no diagonal or edge conditions in this definition. The bound in `residue_rank` is
```math
 m+364\le\binom r2+t.
```

In fact let $C$ be the rational space of symmetric matrices supported on distinct nonadjacent pairs, commuting with $A$ and agreeing on both diagonals of each square. Its dimension is $m+67$ by `dual_square_identity`. Each integral $Y\in C$ satisfies $e^tY f=0$ on integral eigenvectors at the two different eigenvalues, by moving $A$ across the product before reduction. This is stronger than moving $A$ across the product after reducing, when the two eigenvalues agree. Thus every reduced $Y$ is orthogonal to $E\odot F$. Its entries at the squares give a vector orthogonal to the image of the specified map. The dimension of $E\odot F$ is at least $54\cdot44-\binom r2$. An element killed by symmetrization is alternating and has all its columns in $E\cap F$. Counting in the 2079 square coordinates gives the inequality.

| $r$ | Upper bound on $m$ | Sufficient $t$ for $m\le550$ | Sufficient $t$ for $m<450$ |
| ---: | ---: | ---: | ---: |
| 38 | $339+t$ | $t\le211$ | $t\le110$ |
| 40 | $416+t$ | $t\le134$ | $t\le33$ |
| 42 | $497+t$ | $t\le53$ | impossible by this inequality alone |

No restriction of $r$ to these values is assumed. The required bounds on $t$ in the last two columns are open. A bound on $r$ by itself does not control $t$.

## Structure of the remaining equations

For integral eigenvectors $e,f$ with $e=f\bmod 7$, write $z=(e-f)/7$. Then $(A-3I)z=f$. Conversely the two integer matrices $11(A+4I)-2J$ and $9(3I-A)+J$ have columns at eigenvalues $3,-4$. Modulo seven they are nonzero scalar multiples of $S$. This gives $E\cap F=\mathop{\mathrm{im}} S$.

For $X$ counted by $t$, one has $AX=3X$ in $\mathbb F_7$. Write $d_i=X_{ii}$ and $\lambda_T$ for the sum of the three edge entries on a triangle $T$. On an edge $ij$ of $T$, add the equations at $ij,ji$. Off the triangle, the terms cancel in pairs by opposite square signs. This gives
```math
 7X_{ij}=d_i+d_j+\lambda_T=0.
```
Hence $d$ is constant along every edge. The diagonal equations give $\sum_{j\sim i} X_{ij}=3d_i$. Summing at every vertex now gives $3\cdot99d=2\cdot231(-2d)$, hence $d=0$. Thus the allowed edge entries automatically have zero sums at vertices and triangles. The full remaining equation is a single eigenvector equation on each column, with the opposed square signs and the requirement $X\in E\odot F$.

## Lattice proof of the rank bound

In the lattice `canonLat` of [RannouLattice](../../lean/Conway99/RannouLattice.lean) take the 99 points $b_x=27e_x-9Ae_x+\mathbf 1$. These are the canonical vectors for $3e_x$ and $k=1$. The lattice inner product $b_x^t b_y/63$ is $(b_y)_x$, so $27I-9A+J=BQB^t$ for the matrix $B$ of their integral coordinates in a basis and the integral Gram matrix $Q$. This reduces to $-S$.

The [lattice descent](../../lean/Conway99/LatticeDescent.lean) gives $49\mid\det Q$. The dual satisfies $QR=7I$ over the integers. Thus $\mathop{\mathrm{adj}}(Q)=(\det Q/7)R$ vanishes modulo seven, and the rank of the reduced $44$ by $44$ matrix is at most 42. Indeed if the kernel had dimension one, a nonzero coordinate of a generator would give a column that can be replaced to obtain a nonsingular matrix. Every such replacement has determinant zero by the adjugate formula. This proves $\mathop{\mathrm{rank}} S\le42$ inside Lean without a hypothesis on the automorphism group.

Lean proves equality of the overlap with the Seidel image by a dimension argument. The difference of integral lifts gives $E\cap F\subseteq\mathop{\mathrm{im}} S$. The sum $E+F$ is contained in $H=\ker(A-3I)$ over $\mathbb F_7$. Every vector of $H$ has sum zero, so $H\subseteq\ker S$, and the all-ones vector is in $\ker S$ outside $H$. Hence
```math
98\le \dim E+\dim F\le \dim H+\mathop{\mathrm{rank}} S\le98.
```
This forces equality throughout.

## Formal results

These statements apply to all finite simple graphs with Mathlib parameters $99,14,1,2$.

- [`residue_rank`](../../lean/Conway99/ResidueRank.lean) gives $m+364\le\binom r2+t$. The map in the formal definition pairs against all ordered nonedges. On a symmetric matrix each coordinate is twice the sum of the two opposite entries. This factor is invertible modulo seven.
- [`ResidueLaw.thin`](../../lean/Conway99/ResidueEdges.lean) gives zero diagonal, zero neighbor sums and zero triangle sums under the opposed square and symmetric adjacency equations. `residue_law` proves these hypotheses for every member of `residueKernel`.
- [`residue_lattice_rank`](../../lean/Conway99/ResidueCofactors.lean), [`residue_point_factor` and `residue_seidel_bound`](../../lean/Conway99/ResidueLattice.lean) give the factorization and rank bound above.
- [`residue_dimensions`, `residue_overlap_eq` and `residue_merged_eq`](../../lean/Conway99/ResidueSpan.lean) give the exact dimensions and identifications.
- [`residue_bound` and `residue_limit`](../../lean/Conway99/ResidueBound.lean) give $m\le497+t$ and the implication $t\le53\Rightarrow m\le550$. The latter premise remains open.

The ten modules through `Conway99.ResidueSpan` built with `lake build +Conway99.ResidueSpan`. All 69 theorem and lemma declarations reported only `propext`, `Classical.choice` and `Quot.sound`. Separate `leanexport` and `leanchecker-paranoid --from-export` checks accepted the two sets of declarations through `ResidueRank` and `ResidueSpan`. The main statements and definitions received blind readbacks.

## The correction from commutation

A square weighting $w$ determines a symmetric $Y$ with that value on both diagonals of each square, and zeros on edges and on the main diagonal. Everything here is over $\mathbb F_7$. Call $w$ compatible when $e^tY f=0$ for every $e\in E,\ f\in F$. Equivalently, `residueCompatible` is the annihilator of the square evaluations of $E\odot F$.

Let $g$ be the dimension of the image of the compatible weights under $w\mapsto AY-YA$. A reduction coming from the rational square dual is compatible and has zero commutator. Applying rank-nullity on compatible weights gives
```math
m+364+g\le\binom r2+t,\qquad m+g\le497+t.
```
This takes account of the conditions lost when the two eigenvalues coincide. For $550$ it is enough to have $t\le g+53$. For $m<450$ it is enough to have $t+48\le g$. Neither inequality on $g$ is assumed.

Here are restrictions on the image. For $ij$ an edge, matching opposite edges of the squares containing it gives $`(AY)_{ij}=(YA)_{ij}`$. Thus $AY-YA$ is skew-symmetric, supported on nonedges. Write $b=Y\mathbf 1$. The same edge equality gives $`(AYA)_{ii}=(YA^2)_{ii}=2b_i`$. Since $SYS=0$ by compatibility, its diagonal gives $6b-4Ab+(\sum_i b_i)\mathbf 1=0$. The adjacency equation implies $b$ is constant. The sum $H=E+F$ has orthogonal complement $U+\langle \mathbf 1\rangle$ for $U=E\cap F$. Compatibility and constant row sums give $Y U\subseteq U$. Now $2(AY-YA)=SY-YS$ has all columns in $U$.

## Comparison with fixed examples

The [diagnostic program](../../experiments/square_residues.py) uses the [existing graphs](../../experiments/sister_graphs.py) with 243 vertices and degree 22. In this experiment use $3$ in place of $7$, reduce integral eigenspaces for $4,-5$, and impose zero diagonal and zero triangle sums explicitly, along with opposite square signs. Here $H$ in the column headings denotes $E+F$. These ranks are diagnostics outside Lean.

| Graph | $\dim U$ | $\dim H$ | Full kernel | Inside $\mathop{\mathrm{Sym}}\nolimits^2 U$ | Inside $U\odot H$ | Zero column 0 | All edges zero | Vertex differences in full kernel |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| G7 | 104 | 138 | 215 | 109 | 215 | 78 | 29 | 137 |
| G6 | 105 | 137 | 204 | 110 | 204 | 68 | 27 | 136 |
| G8 | 105 | 137 | 192 | 113 | 192 | 56 | 24 | 136 |

For vertex differences use the skew edge matrix $W_{ij}=a_i-a_j$ on edges, zero elsewhere, with $Aa=ka$ for degree $k$. The last column counts the dimension of the intersection of the images $AW-WA$ with the full kernel. For 99 vertices, [`residue_gradient_vanish`](../../lean/Conway99/ResidueGradients.lean) rules out this entire family. Indeed the diagonal of $AW-WA$ forces $Aa=0$ modulo seven, and $A^2+A=12I+2J$ forces $a$ constant.

In the nine-vertex rook graph the full kernel has dimension 5 and the part in $U\odot H$ has dimension 4. Thus the equality seen in the three larger examples cannot follow just from the two common-neighbor numbers.

Run from `experiments/` with `uv run --no-project --with python-flint --with numpy --with scipy python -B square_residues.py 0 7 6 8 --thin --layers --gradients`. For the other columns use `7 6 8 --mixed --thin --pins 0` or `7 6 8 --mixed --thin --edges`. The blocked rank routine uses centered residues and small integer products exactly represented in single precision, reducing after each block. It checks several rectangular matrices against FLINT. No graph with 99 vertices is generated or searched.

## Exact balance

Let $W$ be the space of skew matrices on vertices with columns in $U$. It has dimension $\binom r2$. Write $W_0$ for the part vanishing on all edges. Let $D$ be the image defining $g$. By the support and column restrictions, $D\subseteq W_0$. Define three nonnegative integers
```math
d=\dim W_0-\dim D,\qquad
k_7=595-\dim(W|_{\rm edges}),\qquad
j=\dim C_0-\dim C_{\rm lift}.
```
Here $C_0$ consists of compatible weights for which $AY=YA$, and $C_{\rm lift}$ consists of weights that lift to an integral matrix in the rational square dual. Thus $j$ concerns lifting to actual characteristic-zero solutions. It cannot be dropped from a lower-bound argument without justification.

Every $Z\in W$ has $\sum_{j\sim i}Z_{ji}=3Z_{ii}=0$. Its edge data are disjoint from the differences $a_i-a_j$, since a potential with zero neighbor sums is constant. These differences have dimension 98, so the 693 edge coordinates use at most 595 dimensions on $W$. Consequently $\dim W_0\ge\binom r2-595$, at least 266 if $r=42$.

The compatible space has dimension $\binom r2+t-297$ by the exact dimension of $E\odot F$. Its kernel under the commutator has dimension $298+t+d-k_7$. On the other hand $\dim C_{\rm lift}=m+67$ exactly. Reduction preserves the dimension of integral points of a rational subspace, as seen by reducing its rational annihilator as well. This gives
```math
\boxed{m+k_7+j=231+t+d.}
```

The thresholds $450\le m$ and $m\le550$ are therefore equivalent to
```math
219+k_7+j\le t+d,\qquad t+d\le319+k_7+j
```
respectively. For the upper bound alone, $t+d\le319+k_7$ suffices. For $m<450$ it would suffice to have $t+d\le218+k_7$. Neither comparison is known.

The relevant files are [`ResidueCommutator`](../../lean/Conway99/ResidueCommutator.lean), [`ResidueSupport`](../../lean/Conway99/ResidueSupport.lean), [`ResidueWeights`](../../lean/Conway99/ResidueWeights.lean), [`ResidueAction`](../../lean/Conway99/ResidueAction.lean), [`ResidueDimensions`](../../lean/Conway99/ResidueDimensions.lean), [`ResidueCircuits`](../../lean/Conway99/ResidueCircuits.lean), [`ResidueLifts`](../../lean/Conway99/ResidueLifts.lean) and [`ResidueBalance`](../../lean/Conway99/ResidueBalance.lean). The exact balance is `residue_balance`. The implications `residue_threshold` and `residue_strict` give the alternative comparisons involving $g$ directly.

## Verification of the corrected bound

The build `lake build +Conway99.ResidueBalance` completed. For all 134 theorem and lemma declarations in the 19 modules through `ResidueBalance`, `#print axioms` gave only `propext`, `Classical.choice` and `Quot.sound`. Kernel replay of the additional declarations through `ResidueAction` and `ResidueBalance` succeeded with `leanexport` and `leanchecker-paranoid --from-export`. Independent readers compared the main exported statements and definitions with the mathematical claims without reading the proofs.

On G7 the analogous test `square_residues.py 7 --commutator` gives 4416 compatible square weightings over the field of order three and 2011 that also commute with adjacency. The commutator has rank 2405. On the rook graph the corresponding dimensions are 1, 1 and 0. The calculation uses just the square equations before testing commutation. The rank is computed by adjoining the commutator rows to the mixed-product rows. Unlike the 99-vertex case, the gap is 9 on G7 and the number of vertices is zero in the field. No identification of its two residue subspaces with the Seidel spaces from the 99-vertex argument is made.

## Two columns

For $x$ a vertex let $t_x$ be the dimension inside the paired kernel $T$ after imposing $X_{\cdot x}=0$. For adjacent $x,y$ let $t_{xy}$ count the part with both columns zero. These are dimensions in characteristic seven. They differ from dimensions in the rational square space modulo triangle rotations.

The principal block of $S$ on $N(x)$ is $I+2P-J$, where $P$ exchanges the two endpoints of each matching edge in $N(x)$. If this block kills a vector $u$, then $u_i+2u_{Pi}=\sum u$ for all $i$. Subtracting the paired equations shows that $3u_i=\sum u$. On summing, $3\sum u=14\sum u=0$. Hence $u=0$. So the restriction of $U$ to $N(x)$ is onto, and every space between $U$ and $H$ loses exactly 14 dimensions upon vanishing there.

In particular, for any $a,b\in N(x)$ some $u\in U$ has restriction $e_a-e_b$ there. Its value at $x$ is zero by $Au=3u$. Suppose a compatible weighting has matrix $Y$ supported on $N(x)^2$ apart from row and column $x$. Then $0=u^tYu=-2Y_{ab}$. This kills every entry on $N(x)^2$. Equality of opposite entries then kills all of row and column $x$. In particular the 84 coordinates on squares through $x$ are independent as functionals on $E\odot F$.

For $X\in T$ the column at $x$ lies in $H$ and is zero at $x$. This costs at most $97-r$ dimensions to annihilate. Once the column is zero, every entry in the block $N(x)^2$ vanishes by the opposed square signs, the triangle sums and the diagonal condition. Thus for $y\sim x$ the column at $y$ lives in the part of $H$ vanishing on $N(x)$, of dimension $84-r$. This proves
```math
t+2r\le181+t_{xy},\qquad
m+g+183+2r\le\binom r2+t_{xy}.
```

In particular, for **every** edge $xy$, $m+g\le594+t_{xy}$. If $r\le40$ the constant is 517. The numerical goals reduce to the following sufficient conditions at **one** edge.

| Rank assumption | $m\le550$ | $m<450$ |
| --- | --- | --- |
| None | $g\ge44+t_{xy}$ | $g\ge145+t_{xy}$ |
| $r\le40$ | $g+33\ge t_{xy}$ | $g\ge68+t_{xy}$ |
| $r\le38$ | $g+106\ge t_{xy}$ | $g+5\ge t_{xy}$ |

The reductions are in [ResidueStar](../../lean/Conway99/ResidueStar.lean), [ResidueCorners](../../lean/Conway99/ResidueCorners.lean) and [ResiduePins](../../lean/Conway99/ResiduePins.lean). The last line also follows by the same arithmetic from `residue_pair_bound` and `residue_choose_pair`. No premise in the table has been established. The build `lake build +Conway99.ResiduePins` succeeded. The 22 lemma and theorem declarations in these three modules use only `propext`, `Classical.choice` and `Quot.sound`. A blind reader checked the statements and definitions. Both additional exports passed local default kernel replay.

## Fixed examples with columns fixed

The option `--profile` in [square_residues.py](../../experiments/square_residues.py) builds a basis of the paired kernel on a published graph, using the zero diagonal and triangle sums as additional equations. It checks the basis against the original rows. These runs are in characteristic three. The two triangles are the first and middle entries of the sorted triangle list. The edge uses the first two vertices of the triangle. The last column imposes zero columns at every neighbor of the first vertex.

| Graph | Triangle | One vertex | Edge | Triangle | All neighbors |
| --- | --- | ---: | ---: | ---: | ---: |
| G7 | 0,40,80 | 78 | 5 | 3 | 0 |
| G7 | 51,151,172 | 79 | 5 | 3 | 0 |
| G6 | 0,1,2 | 68 | 7 | 5 | 0 |
| G6 | 55,125,170 | 68 | 2 | 1 | 0 |
| G8 | 0,27,54 | 56 | 3 | 1 | 0 |
| G8 | 51,151,172 | 57 | 2 | 0 | 0 |

Run `uv run --no-project --with python-flint --with numpy --with scipy python -B square_residues.py 0 7 6 8 --profile` from `experiments/`. The examples preclude using two-column determination as a general principle in these other parameters. No bound on a 99-vertex graph is inferred from this data.

## Removing the edge directions

For every skew edge matrix $W$ over $\mathbb F_7$, put $\delta(W)=AW-WA$. The following criterion is exact.
```math
\delta(W)\in T \quad\Longleftrightarrow\quad W\mathbf1=0,\quad SWS=0.
```
Indeed, the diagonal of $\delta(W)$ gives $-2W\mathbf1$. With zero loads, $2\delta(W)=SW+(SW)^t$. If this belongs to $E\odot F$ then left multiplication by $S$ gives $SWS=0$. Conversely $SWS=0$ implies all rows of $SW$ belong to $H$ since they are centered. All columns lie in $U$. Projecting its rows to $H$ in the column expansion of $SW$ shows that its symmetrization lies in $U\odot H\subseteq E\odot F$. Finally $\delta(W)$ has zero square sums. Pairing with an equal weighting $Y$ reduces to pairing $W$ with $AY-YA$, which vanishes on edges.

Let $K$ consist of linear functionals on the 693 oriented edge coordinates annihilating both vertex differences and the restrictions of $\bigwedge^2 U$. Orient each unordered edge once. The two spaces of restrictions are disjoint, and the vertex differences have dimension 98. Thus $\dim K=k_7$. For $f\in K$, define $W(f)_{ij}$ by evaluating $f$ on the restriction of $e_i e_j^t-e_j e_i^t$. It is skew, supported on edges, and
```math
a^tW(f)b=f\big((ab^t-ba^t)|_{\rm edges}\big).
```
Hence $W(f)\mathbf 1=0$ and $SW(f)S=0$. Write $\Psi(f)=\delta(W(f))$, $b=\dim\ker\Psi$ on $K$, and $e=\dim(T/\Psi(K))$. Then
```math
\boxed{m+b+j=231+e+d}.
```
The two terms on the right measure the remaining paired kernel and the part of the skew matrices in $\bigwedge^2 U$ vanishing on edges that cannot be obtained as commutators of compatible weights. Thus $e+d\le319$ suffices for the upper target, $e+d\le218$ forces $m<450$, and the lower target is equivalent to $219+b+j\le e+d$. The comparison is open. The quotient removes contributions whose dimension cancels in the exact balance. It does not improve the earlier numerical bounds by itself.

The main statements are `residue_turn_forms` in [ResidueProducts](../../lean/Conway99/ResidueProducts.lean), `residue_turn_iff` in [ResidueTurns](../../lean/Conway99/ResidueTurns.lean), `residue_flows_dimension` and `residue_flow_solution` in [ResidueFlows](../../lean/Conway99/ResidueFlows.lean), and `residue_quotient_balance` in [ResidueQuotient](../../lean/Conway99/ResidueQuotient.lean).

The build `lake build +Conway99.ResidueQuotient` succeeded. The 30 declarations of lemmas and theorems in the four modules above passed `#print axioms` with only `propext`, `Classical.choice` and `Quot.sound`. A separate reader compared the compiled signatures and definitions to this section. The joint export passed a local default kernel replay.

## Edge adjustments and a rank target

All the spaces in this section except the original square and edge spaces are over $\mathbb F_7$. Put $\mathcal A$ equal to the matrices $R$ supported on edges, with no symmetry requirement. Write $\mathcal A_s$ for the symmetric ones. Write $a$ for the dimension of symmetric matrices $B$ supported on edges with $AB+BA+B=0$ and $c$ for the dimension of skew matrices on edges commuting with $A$. The field matters for these two dimensions. Put $J_*=\mathcal A S$ and continue to write $W=\bigwedge^2U$.

Multiplication by $S$ on the right is injective on $\mathcal A$. Indeed, if $RS=0$, a vector in $U$ with prescribed neighboring entries recovers any entry of $R$ in the given row. Moreover,
```math
\dim(W\cap J_*)=a+c,\qquad
\dim((W+J_*)/J_*)=\binom r2-a-c.
```
For the first identity, suppose $RS$ is skew and $R\in\mathcal A$. Its diagonal gives zero row sums for $R$. Write $B=R+R^t$ and $Z=R-R^t$. Then
```math
AB+BA+B=AZ-ZA.
```
On a square the left side takes equal values at opposite corners and the right side takes opposite values. On the edges of a triangle the left side is constant and the right side sums to zero. This proves vanishing off the diagonal. The three equations on each triangle say that the two entries of $Z$ from a vertex to the other two sum to zero. Thus $Z$ has zero row sums, forcing the diagonal to vanish as well. Conversely each symmetric or skew solution in the two spaces yields a skew product with $S$ and every such product belongs to $W$. Their intersection is zero.

Now take $\mathcal F$ to be the symmetric matrices zero on edges and the diagonal and taking opposite values on each square. Define
```math
\nu=\mathop{\mathrm{rank}}\left(\mathcal F\longrightarrow
     \mathop{\mathrm{Mat}}\nolimits_{99}(\mathbb F_7)/(W+\mathcal A_s S),\quad X\longmapsto XS\right).
```
Thus the kernel asks whether $X$ admits a **symmetric** edge adjustment $B$ such that $(X-B)S$ is skew. The quotient here uses $\mathcal A_s S$, a smaller space than the $J_*$ above.

Take the rational square space together with the 364-dimensional thin edge space. Send $(X,B)$ to $Y=X+[A,\mathrm{edgeSection}(B)]$. Its edge part recovers $B$, hence the map is injective. The resulting matrices are symmetric, have zero diagonal, satisfy the opposed square signs and obey $AY+YA+Y=0$. Reducing the integral points of this **whole image** gives exactly $m+364$ dimensions. Every matrix $Y$ in the reduction has $YS$ skew. Removing the edge entries now maps this space into the kernel defining $\nu$. The loss is at most $a$ by the splitting argument. Since $\dim\mathcal F\le2079$, we have
```math
\boxed{m+\nu\le1715+a}.
```
The target $m\le550$ follows from $\nu\ge1165+a$. The strict inequality $m<450$ follows from $\nu\ge1266+a$. Both premises remain open. The bound also holds with $\nu$ computed after allowing arbitrary directed edge adjustments, by the further quotient.

The splitting and restriction statements are in [ResidueSides](../../lean/Conway99/ResidueSides.lean), [ResidueSplitting](../../lean/Conway99/ResidueSplitting.lean), [ResidueShears](../../lean/Conway99/ResidueShears.lean) and [ResidueSpanRank](../../lean/Conway99/ResidueSpanRank.lean). The main comparison uses [ResidueSections](../../lean/Conway99/ResidueSections.lean), [ResidueReduction](../../lean/Conway99/ResidueReduction.lean), [ResidueSigns](../../lean/Conway99/ResidueSigns.lean) and [ResidueComparison](../../lean/Conway99/ResidueComparison.lean). The bound is `residue_constraint_bound`, and its consequences are `residue_constraint_target` and `residue_constraint_cross`. The build `lake build +Conway99.ResidueComparison` succeeded. The 48 additional lemma and theorem declarations passed the axiom check with only `propext`, `Classical.choice` and `Quot.sound`. Two further exports passed local default kernel replay.

A fresh reader checked the compiled statements and definitions of all eight modules against this section, including the distinction between symmetric and directed adjustments. The directed variant is a corollary on paper.
