# Balanced square dimension

## Target on 29 December 2026

[Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) asks for a graph on 99 vertices with one triangle per edge and one quadrilateral per nonedge. The [existing statement](../../lean/Conway99/Statement.lean) and [Mathlib equivalence](../../lean/Conway99/MathlibStatement.lean) fix its meaning. [Brouwer's table](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html) marks the row open. The [literature comparison](../literature_status.md#before-starting-work) leaves the asymmetric case among the possibilities.

For every finite vertex type and every simple graph $G$ satisfying Mathlib's $G.\mathrm{IsSRGWith}\ 99\ 14\ 1\ 2$, prove
```math
100\leq \dim_{\mathbb Q}\mathrm{balancedSpace}(G).
```
Use the existing [definition](../../lean/Conway99/SquareBoundary.lean). A rational symmetric matrix $X$ vanishes on edges and the diagonal, has opposite signs on the two diagonals of each square, and satisfies $(XA)_{ij}=0$ at every edge. The two entries of $AX+XA+X$ on opposite diagonals must agree. Here $A$ denotes adjacency. This is the [locked target](../../lean/Conway99/BalancedTarget.lean) regardless of automorphisms or prism count.

The [square correspondence bounds](square_correspondence.md) are 41 and 953. A lower bound of 100 would make any upper bound below 100 sufficient to rule out the graph. The proposed argument counts the relations on mixed eigenspace matrices after separating the diagonal and edge contributions. It must track exactly how much of the resulting space comes from skew matrices supported on edges.

## Comparison

The [Davis and Codex rank theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/conway-99-transport/RANK.md) studies alternating sums on the sides of squares. Their [directed theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/conway-99-transport/DIRECTED.md) treats the cycle space and sparse commutants. Neither gives the requested dimension. I checked the [Davis catalog](https://github.com/1337isnot1337/conway-99/blob/main/CONTENTS.md) and [Zhang's progress files](https://github.com/mxym/math/tree/main/research/conway-99/progress). The [balanced axes note](https://github.com/mxym/math/blob/main/research/conway-99/progress/2026-12-29-native-22-balanced/README.md) conditions on rank 38 modulo seven and uses a different balance condition.

I found no statement giving 100 in the accessible prior work. The search covered the project and public Lean collections, the preprint and problem registries in the project rules, and citations to the automorphism paper on OpenAlex and Semantic Scholar. Some direct searches, including Preprints.org, ResearchGate and LeanSearch, failed. Priority remains unchecked.

## Projection on the nonedges

Work under the same graph hypothesis and over the same field. Write $R_f$ for the symmetric matrices $Y$ satisfying $L(Y)=0$ and vanishing on edges and the diagonal. Let $P$ denote the orthogonal projection to the opposite signs on each square. The next estimate to test is
```math
\rho=\dim (I-P)R_f\le 1341.
```
The domain should have dimension at least 1684, since the close restriction of a mixed matrix has trace against adjacency zero and its edge entries determine all its diagonal entries. The kernel is the space of mixed matrices with opposite signs. The estimate would leave dimension at least 343 there and at least 100 after the triangle and edge deductions. [Davis and Codex](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/conway-99-transport/DIRECTED.md) instead require commutation on matrices supported on the diagonal and edges. The question here is whether the nonedge data can be lifted to a mixed matrix.

## Dimensions checked in Lean

Use $b=\dim\mathrm{balancedSpace}$, $k=\dim\mathrm{edgeKernel}$ and $s=\dim\mathrm{silent}$. Here $s$ counts skew edge matrices whose commutator with adjacency vanishes on all distinct nonedges. Use $D$ for the space of opposite signs, $Z$ for symmetric matrices supported on the diagonal and edges, $R=\ker L$ on symmetric matrices and $m=\dim(D\cap R)$. All the statements below hold for every graph with the locked parameters.

The [contact partition](../../lean/Conway99/BalancedContact.lean) gives $b+\mathop{\mathrm{rank}} U=1386+s$, where $U$ is the reduced operator of [square correspondences](square_correspondence.md). For $T=PLP$ on $D$ it also gives $b+693-s=\dim\ker T+98$. To see the correction of 98, the difference between $T$ and $U$ on $D$ comes from functions on the vertices modulo constants. On these functions the action is $(14I-A)/2$, invertible on the complement of the constants.

Define the orthogonal complement inside symmetric matrices
```math
C=(D+Z+R)^\perp.
```
The [dual characterization](../../lean/Conway99/BalancedDual.lean) identifies $C$ with symmetric matrices supported on distinct nonedges, equal on the diagonals of every square and commuting with $A$. The nontrivial point is commutation. The commutator $K=[A,X]$ of $X\in C$ vanishes on edges by pairing against commutators of skew edge matrices. Add a skew matrix $W$ supported on edges to make $K+W$ have zero row sums. Then $[A,K+W]\in R$. Pairing with $X$ gives $\mathop{\mathrm{tr}}K^2=0$, so $K=0$.

The [edge calculation](../../lean/Conway99/BalancedMargins.lean) gives $\dim C=m+67$. It counts 595 dimensions of circulating skew edge matrices. The restriction of their commutator to the diagonal and edges has a 231-dimensional kernel, with one cyclic weight per triangle. Its image has dimension 364 and consists of the symmetric edge weights with zero row and triangle sums.

Let $C_0$ be the radical of $(X,Y)\mapsto\mathop{\mathrm{tr}}(L(X)Y)$ on $C$. The [image theorem](../../lean/Conway99/BalancedRadical.lean) gives $L(\ker T)=C_0$. On centered symmetric matrices $L^2X=49X-[A,[A,X]]$. For the reverse inclusion write $L(X)=D'+Z'+R'$ in $D+Z+R$ for $X\in C_0$. The close term $Z'$ is the restriction of $[A,W]$ for a circulating skew edge matrix $W$. Replacing $Z'$ by $-\partial W$ therefore leaves the result of applying $L$ unchanged. Division by 49 gives a preimage. Its ambiguity has dimension $m$. In particular `balanced_radical_identity` and `balanced_radical_threshold` give
```math
b+662=\dim C+\dim C_0+s,
\qquad
b\ge100\iff\dim C+\dim C_0+s\ge762.
```

The [vertex correction](../../lean/Conway99/BalancedStars.lean), [corner estimate](../../lean/Conway99/BalancedBends.lean) and [diagonal correction](../../lean/Conway99/BalancedDiagonal.lean) refine the bound on $k$. The [combined estimate](../../lean/Conway99/BalancedSurplus.lean) was completed in parallel in the same workspace. Its operator has eigenvalue 2844 on the lifted edge kernel and squared row norm at most 75756 on 1386 rows. Thus $k\le12$ and $b\ge43+s$ by `surplus_kernel` and `surplus_lower`.

The [nonedge restriction](../../lean/Conway99/BalancedRestriction.lean) gives $\dim R_f\ge1684$, $\rho+m=\dim R_f$ and $1441+s\le b+\rho$. The image has equal diagonals and zero sums around every edge. Let $Q$ consist of symmetric matrices supported on distinct nonedges with these same two conditions, orthogonal to $R_f$. The [relations estimate](../../lean/Conway99/BalancedFaces.lean) gives
```math
298+\dim Q\le m+k,
\qquad
67+s+\dim Q\le b+2k.
```
Indeed $Q$ is perpendicular to $L(Z)+\mathbb QJ$. If $X\in Q$ is a sum of an element of $D$ and an element of $R$, the latter element is in $R_f$ since both $X$ and the element of $D$ vanish on the diagonal and edges. Thus $X$ is orthogonal to both summands and is zero. This permits $Q$ to be added to the earlier dimension count without counting any of the edge tests again.

The sufficient inequalities $\rho\le1341+s$ and $57\le \dim Q+s$ remain open. Neither the edge estimate nor the exact identities yield 100 alone.

## Verification

The 25 statements selected by these commands passed a blind statement review and a joint kernel replay. Their axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`. The [regularity argument](../../lean/Conway99/Automorphisms.lean) supplies the regularity step between the common-neighbor conditions and the strongly regular formulation. Conway's original question does not mention a balanced space. The dimension target is an intermediate question in this project.

```sh
lake build +Conway99.BalancedFaces
cl=conway-99/lean/Conway99
roots=($(rg --no-filename '^theorem ' "$cl"/Balanced{Contact,Dual,Margins,Radical,Surplus,Restriction,Faces}.lean | awk '{print "Conway99.Correspondence."$2}'))
{
  printf 'import Conway99.BalancedFaces\n'
  printf '#print axioms %s\n' "${roots[@]}"
} | lake env lean -j1 --stdin
export_path=$(mktemp)
lake env leanexport Conway99.BalancedFaces -- "${roots[@]}" > "$export_path"
lake env leanchecker-paranoid --from-export "$export_path"
```

## Negative eigenspace test

Next use all symmetric rational $X$ with $AX=-4X$, $\mathop{\mathrm{tr}}X=0$ and $X_{xy}=X_{uv}$ on opposite diagonals. There is no restriction on the entries at edges. Under the same unrestricted graph assumption, test whether this space meets $L(Z)+\mathbb QJ$ only at zero, then whether its dimension reaches 57. This would give $b\ge100$ using the present edge bound. [Davis and Codex](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/conway-99-transport/PROOF.md) require sparse support of the commuting matrix itself. Here the proposed intersection argument treats a sparse preimage under $L$. The method compares triangle sums of this preimage with the diagonal of its image.

For the [triangle identity](../../lean/Conway99/BalancedTriangles.lean), take $Y\in Z$ centered and $X=L(Y)$. Set $w_T=Y_{ij}+Y_{jk}+Y_{ki}$ and $d_T=Y_{ii}+Y_{jj}+Y_{kk}$ for a triangle $T=ijk$. If $`(XA)_{ii}=-4X_{ii}`$ for all $i$, then
```math
\mathop{\mathrm{tr}}(YX)=\sum_T\big(w_T^2+(w_T+d_T)^2\big).
```
The sum in `triangle_squares` runs over ordered edges, counting each triangle six times. Indeed $X_{ii}=-Y_{ii}$ and $X_{ij}=w_T+Y_{ii}+Y_{jj}$ on edges. Write $a_i=Y_{ii}$. Expanding the trace gives $2\sum_T w_T^2-3\sum_i a_i^2$. The diagonal equation gives $2\sum_{T\ni i}w_T=-10a_i-(Aa)_i$. Multiply by $a_i$ and sum, then use $\sum_T d_T^2=7\sum_i a_i^2+a^tAa$. This gives the identity.

If $XA=-4X$, then $L(X)=-7X$, and $X$ and its preimage $Y$ are centered. Hence $\mathop{\mathrm{tr}}(X^2)=-7\mathop{\mathrm{tr}}(YX)\le0$. Symmetry gives $X=0$, as in `negative_shift_zero`. For a trace-free $X=L(Y)+cJ$ with $XA=-4X$, testing against $I,A,J$ first gives $c=0$.

Write $n$ for the dimension of the [trace-free negative forms](../../lean/Conway99/BalancedNegative.lean) with equal diagonals on every square. They are perpendicular to $D+R$. The identity shows that their intersection with the old tests vanishes, whence `negative_balance` gives
```math
67+s+n\le b+2k.
```
On all symmetric forms with $XA=-4X$, let $p$ be the rank of $P$. The [projection calculation](../../lean/Conway99/BalancedForms.lean) gives dimension 990 before applying $P$. The projection onto the negative eigenspace supplies one kernel direction with nonzero trace. Thus `negative_rank` gives $n+p=989$, and `negative_image_bound` gives $1032+s\le b+p$. The missing sufficient bound is $p\le932+s$.

The eight additional theorems in `BalancedTriangles`, `BalancedNegative` and `BalancedForms` passed a fresh statement review. Their joint replay with the preceding 25 theorems passed with the same three axioms. To include them, use `Conway99.BalancedForms` as the build, import and export module and append `,Triangles,Negative,Forms` to the brace expansion in the commands above.

The next test over the same field and graph hypothesis concerns vertex functions $f$. Let $F$ be projection onto the negative eigenspace. Compute $P(F\mathop{\mathrm{diag}}(f)F)$ and decide whether any of these matrices give a nonzero trace-free negative test. This uses the vertex action in [square correspondences](square_correspondence.md) and the [Davis and Codex negative projection](https://github.com/1337isnot1337/conway-99/blob/main/research/eigenlattices/square_certificate.md). Their principal-minor condition concerns the projection itself.

## Triangle paths

[Vertex potentials](../../lean/Conway99/BalancedPotentials.lean) give the formula
```math
882P(F\mathop{\mathrm{diag}}(f)F)=B((6I+A)f).
```
Here $Bf$ takes the value $f_u+f_v-f_x-f_y$ at $xy$ on a circuit $x,u,y,v$. The eigenvalues of $6I+A$ are nonzero and the kernel of $B$ consists of constants. Hence the image has dimension 98. The only possible negative forms with zero projection in this family are multiples of $F$, and trace zero removes these.

For the same arbitrary graph over $\mathbb Q$, let $\chi_T$ denote the indicator of a triangle and $S_T$ its adjacency matrix extended by zero. Write $H_T=P(A S_T A)$. The next claim to test is
```math
49P(F\chi_T\chi_T^t F)=H_T+\tfrac16 B(A\chi_T).
```
For each square $2H_T$ counts walks of length three joining the endpoints of one diagonal with their middle edge in $T$, minus those for the other diagonal. The [triangle multigraph](../square_transport.md) and [Davis and Codex rank calculation](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/conway-99-transport/RANK.md) use the sides of the square. Here the middle edge can be disjoint from the square. The test for 100 is whether the dimension added by the triangle forms modulo vertex forms exceeds the dimension added by the $H_T$ modulo vertex potentials by at least 57.

The [path identity](../../lean/Conway99/BalancedPaths.lean) holds as stated. More generally, for a symmetric $X$ supported on edges and the diagonal, with $f=X\mathbf1$, the theorem `path_projection` gives
```math
49P(FXF)=P(AXA)+\tfrac1{18}B((A-3I)f).
```
Subtract $\mathop{\mathrm{diag}}(f)$ to center $X$. For the centered part, $P$ removes $X$ and $L(X)$ in the expansion, leaving only $P(AXA)$. On a diagonal matrix $P(A\mathop{\mathrm{diag}}(f)A)=Bf/2$ by the two common neighbors rule. Use the vertex formula for the removed part and take $X=\chi_T\chi_T^t$.

Let $d$ be the dimension of the span of the vertex forms and all triangle forms, and let $e$ be the dimension spanned by the vertex potentials and the $H_T$. The [rank comparison](../../lean/Conway99/BalancedPathRank.lean) gives
```math
d\le e+n+1,\qquad 42+s+d\le b+e.
```
The second inequality is `path_balance`. The vertex contributions to $d,e$ are 99 and 98 respectively, since the vertex kernel before imposing trace zero is the line spanned by $F$. Thus a sufficient estimate is $(d-99)-(e-98)+s\ge57$. A bound of 47 on the same difference suffices for 90. This rank difference remains unproved.

The nine theorems of `BalancedPotentials`, `BalancedPaths` and `BalancedPathRank` passed a fresh statement review. For the joint replay of 42 theorems use `Conway99.BalancedPathRank` and append `,Triangles,Negative,Forms,Potentials,Paths,PathRank` to the original brace expansion. The joint kernel check passed with the same three axioms.

## Coupling opposite diagonals

Keep the same graph hypothesis and coefficient field. Consider pairs $(Y,Z)$ of symmetric matrices supported on distinct nonedges, with $YA=3Y$, $ZA=-4Z$ and $Y_{xy}=Z_{uv}$ around every square $x,u,y,v$. A first target is to show that if the dimension of this pair space is $a$, then
```math
43+s+2a\le b .
```
Thus 29 dimensions would suffice for the target 100. The [one-column calculation](column_recovery.md) rules out a nonzero commuting residual. Here one would construct a commuting balanced matrix from each pair and use its shift to supply another independent relation. The [Davis and Codex commutant theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/conway-99-transport/DIRECTED.md) concerns support on edges and the diagonal.

[Commuting matrices](../../lean/Conway99/BalancedCommutation.lean) account for two separate terms in the lower bound. Let $U$ be the subspace of balanced matrices commuting with adjacency. It has zero intersection with the residual space, so its dimension can be added to the residual dimension. For $X\in U$, $L^2X=49X$. The first shift has equal entries on the diagonals of a square and vanishes on edges and the diagonal. The second vanishes on these close positions as well, so $LX\in Q$ by orthogonality to the mixed space. This supplies an injection of $U$ into $Q$. Thus
```math
67+s+\dim Q+\dim U\le b+2k,\qquad 43+s+2\dim U\le b.
```
Write $R=I-2P$ in this section only. On symmetric matrices supported on distinct nonedges, $R$ exchanges entries on opposite diagonals. The [pair calculation](../../lean/Conway99/BalancedExchange.lean) defines the pair space by its first member $Y$, since $Z=RY$ is unique. The isomorphism to $U$ sends $Y$ to $PY$. Its inverse sends $X$ to $X+LX/7$. The estimate $a\ge29$ remains open.

The next claim under the same hypotheses allows nonsymmetric rational matrices. Let $W_r$ be the matrices satisfying $AY=rY$ and vanishing on ordered edges. Use the same reflection $R$, which now fixes the skew part. Test whether $P$ identifies $W_3\cap R^{-1}W_{-4}$ with the entire balanced space. The [column estimates](../../lean/Conway99/LocalColumns.lean) concern one vertex at a time.

The [ordered equations](../../lean/Conway99/BalancedColumns.lean) give
```math
\dim W_3=3960,\quad\dim W_{-4}=2970,\quad
b=\dim(W_3\cap R^{-1}W_{-4})=6930-\dim(W_3+RW_{-4}).
```
Indeed, for $Y$ in the intersection one has $AY=3Y$ and $A(Y-2PY)=-4(Y-2PY)$. Subtract to obtain $2(A+4I)PY=7Y$. Since $Y$ vanishes on edges, $X=PY$ satisfies the edge conditions. Applying $P$ again gives $P(LX)=0$. Conversely, for any balanced $X$, $Y=2(A+4I)X/7$ belongs to the intersection and $PY=X$. The bound on the joint span equivalent to the target is $6830$ from above.

The 16 theorems in `BalancedCommutation`, `BalancedExchange` and `BalancedColumns` passed a fresh statement review. For the joint replay of 58 theorems use `Conway99.BalancedColumns` and append `,Triangles,Negative,Forms,Potentials,Paths,PathRank,Commutation,Exchange,Columns` to the original brace expansion. The joint kernel check passed with the same three axioms.

## Independence of the two bounds

For the same unrestricted graph and the same rational spaces, the next target is
```math
67+s+n+2a\le b+2k.
```
This requires injectivity of the negative tests even after adding $L(\mathrm{balancedSpace})$ to the old test space. The [existing estimate](../../lean/Conway99/SquareExcess.lean) adds that image but has no negative tests. The proposed argument uses the triangle sum of squares on the close part of a preimage. This would let the two methods contribute together, including when neither reaches 100 individually.

The [independence calculation](../../lean/Conway99/BalancedIndependence.lean) gives exactly this estimate. Write $q$ and $q_0$ for the dimensions of [periodSpace and periodRadical](../../lean/Conway99/BalancedPeriods.lean), so
```math
q+298=m+k,\qquad b+2k=67+s+q+q_0.
```
The space $L(Z)+\mathbb QJ+L(\mathrm{balancedSpace})$ has dimension $\dim(L(Z)+\mathbb QJ)+q_0$ by the residual preimage formula. If a negative test $X$ is in this enlarged space, write $X=L(W)+cJ+L(Y)$ with $W\in Z$ and $Y$ balanced. Pairing with $I,A,J$ gives $c=0$ since $\mathop{\mathrm{tr}}(WJ)=\mathop{\mathrm{tr}}(WA)+\mathop{\mathrm{tr}}W$. The matrix $W+Y+X/7$ is mixed and hence centered, so $W$ is centered. Since $L(Y)$ vanishes on edges and the diagonal, the diagonal of $L(W)A$ equals $-4$ times the diagonal of $L(W)$. The triangle identity now applies. Orthogonality to $Y$ gives
```math
\mathop{\mathrm{tr}}(X^2)=-7\mathop{\mathrm{tr}}(XW)=-7\mathop{\mathrm{tr}}(W L(W))\le0.
```
Consequently $X=0$. Counting inside $(D+R)^\perp$ yields `negative_periods` and `negative_square_upper`,
```math
n+q_0\le q,\qquad b+n+529\le2m+s .
```
As $a\le q_0$ by the zero intersection with the residual, `negative_paired` and `combined_lower` give
```math
67+s+n+2a\le b+2k,\qquad 45+s+n+2a\le b
```
using the [updated estimate](triangle_energy.md) $k\le11$. The extra term $s+n+2a$ would need to reach 35, 45 or 55 for bounds of 80, 90 or 100 by this criterion. No positive lower bound for that term is assumed in the calculation.

All six theorems in `BalancedIndependence` passed a blind statement review. For the joint replay of 64 statements, use `Conway99.BalancedIndependence` and add `,Independence` to the previous brace expansion. The axiom and independent kernel checks passed.

## Grids and independent tests

Keep the unrestricted hypothesis. For the number $g$ of induced three-by-three grids let $n_f$ count negative tests that vanish on edges and the diagonal. The targets are
```math
g+n_f+q_0\le q+1,\qquad
44+g+n_f+2a+s\le b .
```
The [grid bound](grid_tests.md) counts the grids against $q$ with a loss of one. Its witnesses use values of $X$ on vertices and edges, total sums, row sums and the sum over a grid. Test the same functionals on the additional subspaces introduced above, to establish independence in the larger quotient. The claim is for every grid count, including zero.

Write $H=(D+R)^\perp$ inside symmetric matrices, $E=L(Z)+\mathbb QJ+L(\mathrm{balancedSpace})$ and $U$ for the common kernel of the [grid witnesses](../../lean/Conway99/GridTests.lean). The [witness calculation](../../lean/Conway99/BalancedWitnesses.lean) gives $E\le U$. Indeed, if $X$ is symmetric, centered and zero on the diagonal and edges, then $\mathop{\mathrm{tr}}(W_S X)=2079\mathop{\mathrm{tr}}(J_S X)$, where $J_S$ is the outer square of the grid indicator. For balanced $Y$ the shift $X=L(Y)$ satisfies these conditions. Pairing $L(J_S)$ with $Y$ gives zero by centeredness and the opposed signs. For a negative test $X$ vanishing on the diagonal and edges the same trace against $J_S$ is zero by $L(X)=-7X$, since $L(J_S)$ equals $7J_S$ up to a row term and its transpose.

For a grid coefficient vector $c$ with $\sum c_S J_S\in U$, one has $`11\,\mathrm{overlaps}\,c=9(\sum c_S)\mathbf 1`$. The overlaps matrix has nonzero determinant. The quotient image of $H$ modulo $U$, together with one scalar recording the sum, therefore has dimension at least $g$. Since the negative tests are disjoint from $E$, this gives `grid_independence` and `grid_paired_lower`,
```math
g+\dim(\mathrm{negativeTests}\cap U)+q_0\le q+1,\qquad
44+g+n_f+2a+s\le b .
```
For instance, 20 grids and 18 independent pairs would suffice for 100. Neither count has been established as necessary.

All five theorems in `BalancedWitnesses` passed a blind statement review. For the joint replay of 69 statements, use `Conway99.BalancedWitnesses` and add `,Witnesses` to the previous brace expansion. The axiom and independent kernel checks passed.

## Tests of rank one

Under the same unrestricted hypothesis, test the following classification for every rational function $f$ on the vertices.
```math
ff^t\in (D+R)^\perp
\quad\Longleftrightarrow\quad
f\text{ is constant or } f=c\mathbf1_S\text{ for some grid }S\text{ and }c\in\mathbb Q .
```
If true, this would characterize the reach of all single-vector tests at once. The previous section uses the implication from right to left. The [percolation theorem of Ibrahim, LaFayette and McCall](https://ajc.maths.uq.edu.au/pdf/93/ajc_v93_p060.pdf#page=25) and the [Davis grid comparison](https://github.com/1337isnot1337/conway-99/blob/main/research/grids-and-triangles/grid_intersections.md) treat closure under adjoining every vertex with two neighbors in a given set. Here opposite products initially force closure only when those two neighbors are nonadjacent. The proposed argument combines this weaker closure with an affine adjacency equation, then treats vectors of full support by a trace obstruction.

The [classification](../../lean/Conway99/BalancedVectors.lean) is `single_vector_iff`. Orthogonality to $D$ gives $f_xf_y=f_uf_v$ on each square $xuyv$. Orthogonality to $R$ gives $(Ff)(Ef)^t=0$, where $F,E$ project to eigenvalues $-4,3$. Thus $Af=rf+c\mathbf1$ for $r=3$ or $-4$. Zero is a constant, so take $f\ne0$.

For [proper support](../../lean/Conway99/BalancedSupport.lean) write $S=\mathrm{supp}(f)$, $m=|S|$, $d=A\mathbf1_S$. Neighbors in $S$ of a vertex outside $S$ form a clique, since two nonadjacent such vertices would force a nonzero product through that exterior vertex. Thus $d\le2$ outside. An exterior vertex with one inside neighbor forces its value to be $c$. With two, their values sum to $c$ and neither equals $c$.

If $d\le b'$ outside and $t\ge0$, use $(d_i-t)^2\ge0$ inside and $d_i^2\ge d_i$ outside with $A^2=12I-A+2J$. The result is
```math
2t((14+b')m-99b')-t^2m\le \sum_{i\in S}d_i^2\le2m(m-1).
```
Taking $b'=2,t=14$ gives $(m-28)(m-99)\ge0$, so $m\le28$.

Call $i\in S$ exceptional if $f_i\ne c$. At an exceptional vertex, every outside neighbor pairs in a triangle with another exceptional vertex, so $d_i\ge7$. At all inside vertices $7d_i\ge m-1$. Indeed the exceptional case follows from $m\le28$. At any other vertex $(Ad)_i=12+2m-d_i\le14d_i+14-d_i$. If an exceptional vertex had $h=14-d_i>0$ outside neighbors, the $h$ pairs would give
```math
7(12+2m-d_i)\ge63h+(d_i-h)(m-1),
\quad\text{hence}\quad 2h(m-29)\ge0 .
```
This is impossible. Thus $d\le1$ outside. With $b'=1,t=4$ the same inequality gives $(m-9)(m-44)\ge0$, and $m\le9$. Every vertex of $S$ now has an exterior neighbor, so $f=c\mathbf1_S$. The affine equation forces $r=3$ and internal degree four. Then $m=9$ and $S$ is a grid.

For [full support](../../lean/Conway99/BalancedSigns.lean), $\log|f|$ has equal opposite sums, hence is constant by the potential kernel calculation applied to every rational linear functional on $\mathbb R$. Suppose $f$ varies along an edge $xy$ with third vertex $z$. Summing the opposite products across the matching of external neighbors at $x,y$ gives $(f_x-f_y)(f_x+f_y+f_z-c)=0$, so $c=f_z\ne0$. Now $f/c$ takes values $\pm1$, with additive term one. Parity excludes $r=-4$. For $r=3$ there are 54 positive vertices, each with nine positive neighbors. Every pair of opposite signs has one positive common neighbor, by the triangle identity at an edge and the product condition at a nonedge.

The [coloring obstruction](../../lean/Conway99/BalancedColoring.lean) uses $B=D_SAD_S$, with $D_S$ the diagonal projection to those 54 vertices and $H=\mathbf1_S\mathbf1_S^t$. One has $BA=B^2+D_SJ-H$. Multiplying by $AD_S$ gives $B^3=-B^2+12B+13H$. Thus
```math
Q=\frac{B^2+4B}{21}-\frac{13H}{126}
```
is idempotent. Since $\mathop{\mathrm{tr}} B=0$, $\mathop{\mathrm{tr}} B^2=486$ and $\mathop{\mathrm{tr}} H=54$, one has $\mathop{\mathrm{tr}} Q=123/7$, contradicting integrality of the rank.

The converse follows from the grid tests and $J$. In particular `vector_test_span` identifies the sum of the old tests $L(Z)+\mathbb QJ$ and the span of all such outer squares with `gridTests`. If a graph has no grids, this entire construction contributes zero to the quotient. A lower bound in that case requires a different construction or an exclusion of the case itself.

All 13 theorem statements in `BalancedSupport`, `BalancedSigns`, `BalancedColoring` and `BalancedVectors` passed a blind statement review. In the joint replay of 82 statements the only axioms were `propext`, `Classical.choice` and `Quot.sound`. The independent kernel accepted the export. For reproduction use `Conway99.BalancedVectors` and add `,Support,Signs,Coloring,Vectors` to the previous brace expansion. The [grid recognition theorem](../../lean/Conway99/GridRecognition.lean) identifies the nine-vertex internal degree four definition with an induced $K_3\square K_3$.

## Cancellation between the two eigenvalues

Keep the unrestricted graph and work over $\mathbb Q$. Let $P$ denote the opposite-sign projection. Let $\mathcal E_0$ consist of symmetric $X$ with $XA=3X$ and zero entries on the diagonal and edges. Let $\mathcal F$ consist of all symmetric $Y$ with $YA=-4Y$. Set
```math
\mathcal M=\{X\in\mathcal E_0:\exists Y\in\mathcal F,\ PX=PY\},\qquad t=\dim\mathcal M.
```
The 29 December targets are
```math
\dim\mathcal E_0=792+k,\qquad q=n+t,\qquad b+2k=67+s+n+t+q_0 .
```
Here $q$ and $q_0$ are the dimensions of `periodSpace` and `periodRadical`, and $n$ counts trace-free negative tests as before. In particular $s+n+t+q_0\ge56$ would suffice for the requested 101, using $k\le11$. The [earlier paired condition](../../lean/Conway99/BalancedExchange.lean) determines the other matrix by exchange. The new condition allows arbitrary cancellation, including $Y$ with nonzero edge entries. The [Davis and Codex sparse commutant theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/conway-99-transport/DIRECTED.md) addresses a commuting matrix supported on the diagonal and edges. Here the aim is to remove this support from the positive block alone. The proposed argument uses the trace pairing with the edge Laplacians and the [triangle identity](../../lean/Conway99/BalancedTriangles.lean), then compares the two images under $P$.

The simultaneous [edge-gap estimate](edge_gap.md) now gives $k\le10$ by `edge_ten`, replacing 56 above by 54. Keep the 100 target and also test 101. In the notation above the exact proposed criterion for 101 is $34+2k\le s+n+t+q_0$. The sufficient criterion should be $54\le s+n+t+a$, where $a$ is the dimension of `pairedModes`.

The [matching definition](../../lean/Conway99/BalancedMatching.lean) counts $X$ once, irrespective of how many $Y$ work. No trace condition on $Y$ is needed. A paired first matrix $X$ has witness $Y=-(I-2P)X$. In particular $a\le t$.

Here is the [edge calculation](../../lean/Conway99/BalancedLaplacian.lean). Write $E,F$ for the projectors to the 3 and $-4$ blocks, respectively. Centered close matrices $Z$ have dimension 693 since the row sums may be prescribed arbitrarily using a diagonal. For centered symmetric $Z$ one has
```math
LZ=7(EZE-FZF).
```
If $EZE=0$ and $Z$ is close, the triangle identity kills $LZ$. Conversely $LZ=0$ implies centeredness and $7EZE=E(LZ)E=0$. Thus the positive projections of centered close matrices have dimension $693-k$.

For [orthogonality](../../lean/Conway99/BalancedPositive.lean) take any symmetric $X$ with $XA=3X$ orthogonal to these positive projections. Testing the edge Laplacian $(e_i-e_j)(e_i-e_j)^t$ gives $2X_{ij}=d_i+d_j$ at every edge, where $d_i=X_{ii}$. Summing at a vertex gives $(A+8I)d=0$, so $d=0$ and every edge entry vanishes. Conversely every element of $\mathcal E_0$ is orthogonal to all the projected edge Laplacians. The whole positive block has dimension $54\cdot55/2=1485$. This proves `positive_far_rank`.

The [joint image](../../lean/Conway99/BalancedCancellation.lean) $I=P\mathcal E_0+P\mathcal F$ has orthogonal complement $D\cap R$ in $D$. To see this, suppose $X\in D$ is orthogonal to $I$. The vertex potentials belong to $P\mathcal F$, so $X$ is centered. Testing against $P(FXF)$ gives $FXF=0$. Consequently $LX=7EXE$ has eigenvalue 3 on the right, and $LX$ vanishes on edges and the diagonal since $X$ has opposite signs. Hence $LX\in\mathcal E_0$. Testing against $P(LX)$ gives $`\mathop{\mathrm{tr}}(X\,LX)=0`$ and thus $`\|LX\|^2=0`$. The reverse inclusion follows from orthogonality of the different shift eigenspaces.

The [dimension calculation](../../lean/Conway99/BalancedSplitting.lean) now reads
```math
2079-m+t=\dim I+t=(792+k)+(989-n),
\qquad t+n=m+k-298=q .
```
Thus `matching_balance` and `matching_target` give the two exact formulas above. By `matching_lower`, `matched_hundred_one` and `paired_hundred_one`,
```math
47+s+n+t+a\le b,\qquad
27\le a\ \Longrightarrow\ 101\le b .
```
This allows arbitrary matches in addition to the paired ones. It does not force any of these counts to be positive.

All 17 theorems in the five modules passed blind statement review. For the 99 statements checked together, the only axioms were `propext`, `Classical.choice` and `Quot.sound`. The joint export passed the independent kernel. For reproduction use `Conway99.BalancedSplitting` and add `,Matching,Laplacian,Positive,Cancellation,Splitting` to the previous brace expansion.

## Comparing both bounds

With the same quantities and graph hypothesis, test
```math
47+s+n+t+a\le b\le67-k+n+2t .
```
The [period identity](balanced_periods.md) applies from both sides. The previous section gives the lower estimate. For the upper estimate use the [independence from the negative tests](../../lean/Conway99/BalancedIndependence.lean) to test whether $q_0\le t$. Under these inequalities $n+2t\le32$ would yield $b\le99$. Conversely $101\le b$ would require $34+k\le n+2t$. If $q\le17$ and $101\le b$, test whether $b=101$, $k=s=n=0$ and $q=q_0=t=17$ must all hold. The comparison concerns this rational matrix space only.

## Matches counted twice

Continue with the same arbitrary graph over $\mathbb Q$. Let $\mathcal H=(D+R)^\perp$ inside symmetric matrices. Set $\mathcal Z=L(Z)+\mathbb QJ$, $\mathcal U=\mathcal Z+L(\mathrm{balancedSpace})$. The aim is to distinguish the matches that account for the $q_0$ term of [the exact count](../../lean/Conway99/BalancedSplitting.lean). For $X\in\mathcal E_0$ and trace-free $Y\in\mathcal F$ let $M=X-Y$. Test the direct sum
```math
\mathcal H=\mathcal Z\oplus\{M:PM=0\}.
```
On the right use only $M$ of the specified form. Define $\mathcal B$ to consist of all such $X$ for which $M\in\mathcal U$. Test the dimension and inequality
```math
\dim\mathcal B=q_0,\qquad
\langle X,(I-2P)X\rangle\ge0\quad (X\in\mathcal B)
```
with equality precisely for paired modes. Here $\langle X,Y\rangle=\mathop{\mathrm{tr}}(XY)$ on symmetric matrices. The [paired result](../../lean/Conway99/BalancedExchange.lean) only counts exact exchange. The [residual commutator inequality](column_recovery.md) concerns balanced input matrices. This test acts on their positive components after the removal of close forms. The idea is to use the sum of squares on triangles for the unique trace-free correction, then use orthogonality of the two eigenvalues.

[The interval](../../lean/Conway99/BalancedInterval.lean) holds as proposed. The exact equality and $a\le q_0\le t$ give
```math
47+s+n+t+a\le b\le67-k+n+2t.
```
This yields `matching_ceiling` with the weaker hypothesis $n+2t\le32+k$. In particular $q\le16$ would give $b\le99$. If $q\le17$ and $101\le b$, `matching_extremal` forces $b=101$, $s=k=n=0$ and $t=q=q_0=17$.

For [the representatives](../../lean/Conway99/BalancedRepresentatives.lean) put $`\mathcal K=\{X-Y : X\in\mathcal E_0,\ Y\in\mathcal F,\ \mathop{\mathrm{tr}}Y=0,\ PX=PY\}`$. The linear map $(L+7I)/14$ takes $X-Y$ to $X$. Its image on $\mathcal K$ is $\mathcal M$, since subtracting a multiple of the projector $F$ makes $Y$ trace-free while preserving its sign projection. Its kernel is the negative tests. Hence $\dim\mathcal K=q$. Pairing a member of $\mathcal K$ with $X$ gives $`\|X\|^2`$, whereas $\mathcal Z$ is orthogonal to $\mathcal E_0$. An element of $\mathcal K\cap\mathcal Z$ must therefore be a negative test in $\mathcal Z$, which is zero. Counting dimensions gives the [direct sum](../../lean/Conway99/BalancedDirect.lean) $\mathcal H=\mathcal Z\oplus\mathcal K$. The same projection carries $\mathcal U\cap\mathcal K$ injectively onto $\mathcal B$ because the negative tests are disjoint from $\mathcal U$. Therefore $\dim\mathcal B=\dim(\mathcal U/\mathcal Z)=q_0$.

For the [norm estimate](../../lean/Conway99/BalancedLift.lean), let $X-Y\in\mathcal U\cap\mathcal K$. Testing against $I,A,J$ gives $X-Y=L(W+B)$ with $W$ close and centered and $B$ balanced. Both $X$ and $L B$ vanish on the diagonal and edges, so the diagonal of $(L W)A$ is $-4$ times the diagonal of $L W$. The triangle identity and self-adjointness give
```math
\|X\|^2-\|Y\|^2=\langle X+Y,L(W+B)\rangle
=7\langle W,LW\rangle\ge0.
```
Let $R_d=I-2P$. From $PX=PY$ and $\langle X,Y\rangle=0$ the [reflection identity](../../lean/Conway99/BalancedReflection.lean) gives
```math
2\langle X,R_d X\rangle=\|Y+R_d X\|^2+\|X\|^2-\|Y\|^2.
```
Thus the exchange form is nonnegative on $\mathcal B$. Equality forces $Y=-R_dX$, hence an exact pair. Conversely a paired $X$ has $X+R_dX=2L(PX)/7$ with $PX$ balanced, so $X$ belongs to $\mathcal B$ and gives equality by orthogonality. This characterizes the equality case without giving a positive lower bound for $q_0$.

All 17 theorems in the five modules passed a blind statement review. The joint export of 116 statements passed the independent kernel, and the only axioms used were `propext`, `Classical.choice` and `Quot.sound`. Current reproduction commands follow.

```sh
lake build +Conway99.BalancedReflection
cl=conway-99/lean/Conway99
roots=($(rg --no-filename '^theorem ' "$cl"/Balanced{Contact,Dual,Margins,Radical,Surplus,Restriction,Faces,Triangles,Negative,Forms,Potentials,Paths,PathRank,Commutation,Exchange,Columns,Independence,Witnesses,Support,Signs,Coloring,Vectors,Matching,Laplacian,Positive,Cancellation,Splitting,Interval,Representatives,Direct,Lift,Reflection}.lean | awk '{print "Conway99.Correspondence."$2}'))
{
  printf 'import Conway99.BalancedReflection\n'
  printf '#print axioms %s\n' "${roots[@]}"
} | lake env lean -j1 --stdin
export_path=$(mktemp)
lake env leanexport Conway99.BalancedReflection -- "${roots[@]}" > "$export_path"
lake env leanchecker-paranoid --from-export "$export_path"
```

## Observation at one vertex

Retain [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf#page=1), the unrestricted Mathlib statement, and the [100 target](../../lean/Conway99/BalancedTarget.lean). Test the upper bound $b\le233$ and the stronger $b\le99$ needed to cross a lower bound of 101. Neither estimate follows from the [current edge bound](edge_gap.md). The [earlier column problem](column_recovery.md) concerns a single projected column on a different space.

Let $\mathcal W=(\mathcal E_0+\mathcal F)\cap\ker P$. At a vertex $x$, take the 84 coordinates $M_{yx}$ on the distinct nonneighbors of $x$. Write $z_x$ for the dimension of their common kernel on $\mathcal W$. The proposed argument counts the extra direction $F$ separately, then tests
```math
 b+k+n\le 233+2z_x.
```
Finding any $x$ with $z_x\le33$ would suffice for $b\le299$. The stronger observation problem asks whether some $x$ has $z_x=0$. To continue to $b\le99$ using the same argument one needs to save $67$ more dimensions in the image than are lost to the kernel, or use another independent constraint. For propagation the first step is to determine the restriction of $M$ to $N[x]\times N[x]$ when the 84 observations vanish. The proposed calculation uses commutation with $A$, equal opposite diagonals and vanishing of the positive component on the edges. This tests all graphs, including those without grids or symmetries.

## Observation result

The [observation theorems](../../lean/Conway99/BalancedObservation.lean) and [neighborhood theorems](../../lean/Conway99/BalancedNeighborhood.lean) give a partial result. For every $x$ let $r_x$ be the rank of the 84 observations. The first-part map on $\mathcal W$ has image $\mathcal M$ and kernel the full negative forms with equal square diagonals, of dimension $n+1$. Thus `field_rank`, `field_dimension` and `observation_bound` give
```math
r_x+z_x=q+1,\qquad
b+k+n\le 65+2(r_x+z_x)\le233+2z_x.
```
Only the last inequality between $b+k+n$ and $233+2z_x$ is the statement of `observation_bound`. The middle expression follows by substituting $q=n+t$ in `matching_interval`.

For $M$ in the kernel of the 84 observations, the row sum at $x$ is zero and $`(MA)_{xx}=-4M_{xx}`$. These give $M_{xx}=0$. For a triangle $xij$ the two edge equations are $M_{xj}=-4M_{xi}$ and $M_{xi}=-4M_{xj}$, forcing both entries to vanish. Thus the whole row and column vanish. Commutation gives $\sum_{i\sim x}M_{yi}=0$ at every $y$. For distinct nonadjacent neighbors $i,j$ of $x$ the opposite diagonal contains $x$, so $M_{ij}=0$. On a triangle $xij$ the sum identity now gives $M_{ii}=M_{jj}=-M_{ij}$. This leaves at most seven parameters on the principal block indexed by $N[x]$.

**Remaining gap.** The seven parameters describe only that block. The entries outside it are uncontrolled by this argument. `observation_window` proves the implication from some $z_x\le33$ in each graph to $b\le299$ in every graph. `observation_ceiling` proves the corresponding implication for $z_x=0$ and $b\le233$. Both premises remain open. The unconditional bound from [`edge_gap_bounds`](../../lean/Conway99/EdgeGap.lean) is $47+s\le b\le848+s\le858$. Neither the 100 nor the 101 lower target has been reached.

The nine new theorem statements passed blind review. The joint export of 125 statements, including the two from the parallel `BalancedSurplus` work, passed `leanchecker-paranoid --from-export` with the default kernel. All 125 axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`. To reproduce the joint check, use the commands above with `BalancedNeighborhood` as the build, import and export module. Add `,Observation,Neighborhood` after `Reflection` inside the braces and use `awk '{sub(/[.][{].*/,"",$2); print "Conway99.Correspondence."$2}'` to remove explicit universe annotations from the declaration names.
