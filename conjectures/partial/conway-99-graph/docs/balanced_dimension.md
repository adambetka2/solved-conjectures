# Balanced square dimension

## Target on 29 December 2026

[Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) asks for a graph on 99 vertices with one triangle per edge and one quadrilateral per nonedge. The [existing statement](../lean/Conway99/Statement.lean) and [Mathlib equivalence](../lean/Conway99/MathlibStatement.lean) fix its meaning. [Brouwer's table](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html) marks the row open. The [literature comparison](literature_status.md#before-starting-work) leaves the asymmetric case among the possibilities.

For every finite vertex type and every simple graph $G$ satisfying Mathlib's $G.\mathrm{IsSRGWith}\ 99\ 14\ 1\ 2$, prove
$$
100\leq \dim_{\mathbb Q}\mathrm{balancedSpace}(G).
$$
Use the existing [definition](../lean/Conway99/SquareBoundary.lean). A rational symmetric matrix $X$ vanishes on edges and the diagonal, has opposite signs on the two diagonals of each square, and satisfies $(XA)_{ij}=0$ at every edge. The two entries of $AX+XA+X$ on opposite diagonals must agree. Here $A$ denotes adjacency. This is the [locked target](../lean/Conway99/BalancedTarget.lean) regardless of automorphisms or prism count.

The [square correspondence bounds](square_correspondence.md) are 41 and 953. A lower bound of 100 would make any upper bound below 100 sufficient to rule out the graph. The proposed argument counts the relations on mixed eigenspace matrices after separating the diagonal and edge contributions. It must track exactly how much of the resulting space comes from skew matrices supported on edges.

## Comparison

The [Davis and Codex rank theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/conway-99-transport/RANK.md) studies alternating sums on the sides of squares. Their [directed theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/conway-99-transport/DIRECTED.md) treats the cycle space and sparse commutants. Neither gives the requested dimension. I checked the [Davis catalog](https://github.com/1337isnot1337/conway-99/blob/main/CONTENTS.md) and [Zhang's progress files](https://github.com/mxym/math/tree/main/research/conway-99/progress). The [balanced axes note](https://github.com/mxym/math/blob/main/research/conway-99/progress/2026-12-29-native-22-balanced/README.md) conditions on rank 38 modulo seven and uses a different balance condition.

I found no statement giving 100 in the accessible prior work. The search covered the project and public Lean collections, the preprint and problem registries in the project rules, and citations to the automorphism paper on OpenAlex and Semantic Scholar. Some direct searches, including Preprints.org, ResearchGate and LeanSearch, failed. Priority remains unchecked.

## Projection on the nonedges

Work under the same graph hypothesis and over the same field. Write $R_f$ for the symmetric matrices $Y$ satisfying $L(Y)=0$ and vanishing on edges and the diagonal. Let $P$ denote the orthogonal projection to the opposite signs on each square. The next estimate to test is
$$
\rho=\dim (I-P)R_f\le 1341.
$$
The domain should have dimension at least 1684, since the close restriction of a mixed matrix has trace against adjacency zero and its edge entries determine all its diagonal entries. The kernel is the space of mixed matrices with opposite signs. The estimate would leave dimension at least 343 there and at least 100 after the triangle and edge deductions. [Davis and Codex](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/conway-99-transport/DIRECTED.md) instead require commutation on matrices supported on the diagonal and edges. The question here is whether the nonedge data can be lifted to a mixed matrix.

## Dimensions checked in Lean

Use $b=\dim\mathrm{balancedSpace}$, $k=\dim\mathrm{edgeKernel}$ and $s=\dim\mathrm{silent}$. Here $s$ counts skew edge matrices whose commutator with adjacency vanishes on all distinct nonedges. Use $D$ for the space of opposite signs, $Z$ for symmetric matrices supported on the diagonal and edges, $R=\ker L$ on symmetric matrices and $m=\dim(D\cap R)$. All the statements below hold for every graph with the locked parameters.

The [contact partition](../lean/Conway99/BalancedContact.lean) gives $b+\operatorname{rank} U=1386+s$, where $U$ is the reduced operator of [square correspondences](square_correspondence.md). For $T=PLP$ on $D$ it also gives $b+693-s=\dim\ker T+98$. To see the correction of 98, the difference between $T$ and $U$ on $D$ comes from functions on the vertices modulo constants. On these functions the action is $(14I-A)/2$, invertible on the complement of the constants.

Define the orthogonal complement inside symmetric matrices
$$
C=(D+Z+R)^\perp.
$$
The [dual characterization](../lean/Conway99/BalancedDual.lean) identifies $C$ with symmetric matrices supported on distinct nonedges, equal on the diagonals of every square and commuting with $A$. The nontrivial point is commutation. The commutator $K=[A,X]$ of $X\in C$ vanishes on edges by pairing against commutators of skew edge matrices. Add a skew matrix $W$ supported on edges to make $K+W$ have zero row sums. Then $[A,K+W]\in R$. Pairing with $X$ gives $\operatorname{tr}K^2=0$, so $K=0$.

The [edge calculation](../lean/Conway99/BalancedMargins.lean) gives $\dim C=m+67$. It counts 595 dimensions of circulating skew edge matrices. The restriction of their commutator to the diagonal and edges has a 231-dimensional kernel, with one cyclic weight per triangle. Its image has dimension 364 and consists of the symmetric edge weights with zero row and triangle sums.

Let $C_0$ be the radical of $(X,Y)\mapsto\operatorname{tr}(L(X)Y)$ on $C$. The [image theorem](../lean/Conway99/BalancedRadical.lean) gives $L(\ker T)=C_0$. On centered symmetric matrices $L^2X=49X-[A,[A,X]]$. For the reverse inclusion write $L(X)=D'+Z'+R'$ in $D+Z+R$ for $X\in C_0$. The close term $Z'$ is the restriction of $[A,W]$ for a circulating skew edge matrix $W$. Replacing $Z'$ by $-\partial W$ therefore leaves the result of applying $L$ unchanged. Division by 49 gives a preimage. Its ambiguity has dimension $m$. In particular `balanced_radical_identity` and `balanced_radical_threshold` give
$$
b+662=\dim C+\dim C_0+s,
\qquad
b\ge100\iff\dim C+\dim C_0+s\ge762.
$$

The [vertex correction](../lean/Conway99/BalancedStars.lean), [corner estimate](../lean/Conway99/BalancedBends.lean) and [diagonal correction](../lean/Conway99/BalancedDiagonal.lean) refine the bound on $k$. The [combined estimate](../lean/Conway99/BalancedSurplus.lean) was completed in parallel in the same workspace. Its operator has eigenvalue 2844 on the lifted edge kernel and squared row norm at most 75756 on 1386 rows. Thus $k\le12$ and $b\ge43+s$ by `surplus_kernel` and `surplus_lower`.

The [nonedge restriction](../lean/Conway99/BalancedRestriction.lean) gives $\dim R_f\ge1684$, $\rho+m=\dim R_f$ and $1441+s\le b+\rho$. The image has equal diagonals and zero sums around every edge. Let $Q$ consist of symmetric matrices supported on distinct nonedges with these same two conditions, orthogonal to $R_f$. The [relations estimate](../lean/Conway99/BalancedFaces.lean) gives
$$
298+\dim Q\le m+k,
\qquad
67+s+\dim Q\le b+2k.
$$
Indeed $Q$ is perpendicular to $L(Z)+\mathbb QJ$. If $X\in Q$ is a sum of an element of $D$ and an element of $R$, the latter element is in $R_f$ since both $X$ and the element of $D$ vanish on the diagonal and edges. Thus $X$ is orthogonal to both summands and is zero. This permits $Q$ to be added to the earlier dimension count without counting any of the edge tests again.

The sufficient inequalities $\rho\le1341+s$ and $57\le \dim Q+s$ remain open. Neither the edge estimate nor the exact identities yield 100 alone.

## Verification

The 25 statements selected by these commands passed a blind statement review and a joint kernel replay. Their axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`. The [regularity argument](../lean/Conway99/Automorphisms.lean) supplies the regularity step between the common-neighbor conditions and the strongly regular formulation. Conway's original question does not mention a balanced space. The dimension target is an intermediate question in this project.

```sh
lake build +Conway99.BalancedFaces
cl=conjectures/partial/conway-99-graph/lean/Conway99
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

Next use all symmetric rational $X$ with $AX=-4X$, $\operatorname{tr}X=0$ and $X_{xy}=X_{uv}$ on opposite diagonals. There is no restriction on the entries at edges. Under the same unrestricted graph assumption, test whether this space meets $L(Z)+\mathbb QJ$ only at zero, then whether its dimension reaches 57. This would give $b\ge100$ using the present edge bound. [Davis and Codex](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/conway-99-transport/PROOF.md) require sparse support of the commuting matrix itself. Here the proposed intersection argument treats a sparse preimage under $L$. The method compares triangle sums of this preimage with the diagonal of its image.

For the [triangle identity](../lean/Conway99/BalancedTriangles.lean), take $Y\in Z$ centered and $X=L(Y)$. Set $w_T=Y_{ij}+Y_{jk}+Y_{ki}$ and $d_T=Y_{ii}+Y_{jj}+Y_{kk}$ for a triangle $T=ijk$. If $(XA)_{ii}=-4X_{ii}$ for all $i$, then
$$
\operatorname{tr}(YX)=\sum_T\big(w_T^2+(w_T+d_T)^2\big).
$$
The sum in `triangle_squares` runs over ordered edges, counting each triangle six times. Indeed $X_{ii}=-Y_{ii}$ and $X_{ij}=w_T+Y_{ii}+Y_{jj}$ on edges. Write $a_i=Y_{ii}$. Expanding the trace gives $2\sum_T w_T^2-3\sum_i a_i^2$. The diagonal equation gives $2\sum_{T\ni i}w_T=-10a_i-(Aa)_i$. Multiply by $a_i$ and sum, then use $\sum_T d_T^2=7\sum_i a_i^2+a^tAa$. This gives the identity.

If $XA=-4X$, then $L(X)=-7X$, and $X$ and its preimage $Y$ are centered. Hence $\operatorname{tr}(X^2)=-7\operatorname{tr}(YX)\le0$. Symmetry gives $X=0$, as in `negative_shift_zero`. For a trace-free $X=L(Y)+cJ$ with $XA=-4X$, testing against $I,A,J$ first gives $c=0$.

Write $n$ for the dimension of the [trace-free negative forms](../lean/Conway99/BalancedNegative.lean) with equal diagonals on every square. They are perpendicular to $D+R$. The identity shows that their intersection with the old tests vanishes, whence `negative_balance` gives
$$
67+s+n\le b+2k.
$$
On all symmetric forms with $XA=-4X$, let $p$ be the rank of $P$. The [projection calculation](../lean/Conway99/BalancedForms.lean) gives dimension 990 before applying $P$. The projection onto the negative eigenspace supplies one kernel direction with nonzero trace. Thus `negative_rank` gives $n+p=989$, and `negative_image_bound` gives $1032+s\le b+p$. The missing sufficient bound is $p\le932+s$.

The eight additional theorems in `BalancedTriangles`, `BalancedNegative` and `BalancedForms` passed a fresh statement review. Their joint replay with the preceding 25 theorems passed with the same three axioms. To include them, use `Conway99.BalancedForms` as the build, import and export module and append `,Triangles,Negative,Forms` to the brace expansion in the commands above.

The next test over the same field and graph hypothesis concerns vertex functions $f$. Let $F$ be projection onto the negative eigenspace. Compute $P(F\operatorname{diag}(f)F)$ and decide whether any of these matrices give a nonzero trace-free negative test. This uses the vertex action in [square correspondences](square_correspondence.md) and the [Davis and Codex negative projection](https://github.com/1337isnot1337/conway-99/blob/main/research/eigenlattices/square_certificate.md). Their principal-minor condition concerns the projection itself.

## Triangle paths

[Vertex potentials](../lean/Conway99/BalancedPotentials.lean) give the formula
$$
882P(F\operatorname{diag}(f)F)=B((6I+A)f).
$$
Here $Bf$ takes the value $f_u+f_v-f_x-f_y$ at $xy$ on a circuit $x,u,y,v$. The eigenvalues of $6I+A$ are nonzero and the kernel of $B$ consists of constants. Hence the image has dimension 98. The only possible negative forms with zero projection in this family are multiples of $F$, and trace zero removes these.

For the same arbitrary graph over $\mathbb Q$, let $\chi_T$ denote the indicator of a triangle and $S_T$ its adjacency matrix extended by zero. Write $H_T=P(A S_T A)$. The next claim to test is
$$
49P(F\chi_T\chi_T^t F)=H_T+\tfrac16 B(A\chi_T).
$$
For each square $2H_T$ counts walks of length three joining the endpoints of one diagonal with their middle edge in $T$, minus those for the other diagonal. The [triangle multigraph](square_transport.md) and [Davis and Codex rank calculation](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/conway-99-transport/RANK.md) use the sides of the square. Here the middle edge can be disjoint from the square. The test for 100 is whether the dimension added by the triangle forms modulo vertex forms exceeds the dimension added by the $H_T$ modulo vertex potentials by at least 57.
