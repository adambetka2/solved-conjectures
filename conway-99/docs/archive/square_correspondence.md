# Square correspondences

## Target

29 December 2026. The target is [`Conway99.Transport.nonexistence`](../../lean/Conway99/TransportEnergy.lean), the negation of [`Conway99Problem`](../../lean/Conway99/Statement.lean). By [the Mathlib equivalence](../../lean/Conway99/MathlibStatement.lean) it says that no simple graph on `Fin 99` has parameters $(99,14,1,2)$. This would answer [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) negatively, including the case of trivial automorphism group. [Brouwer's table](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html) still marks this row with a question mark. The [current restrictions](../literature_status.md#before-starting-work) leave the asymmetric case open.

## Approach

The [commuting extension](square_inverse.md), [opposite moves](odd_walks.md) and [transfer rank problem](../transfer_dimension.md) suggest separating the two eigenspaces of adjacency perpendicular to constants. Here the quadratic estimate uses both endpoints of an ordered edge. The arithmetic results of `constantterm/gln` supply motivation only. No theorem about arithmetic representations is assumed.

## Dimension targets

Let $A$ be the adjacency matrix over $\mathbb Q$. Consider the operator $L(X)=AX+XA+X$ on symmetric matrices. Test the following implications for **every** $G$ with the locked parameters.

* The kernel restricted to matrices supported on the diagonal and the edges has dimension at most $13$.
* The symmetric solutions of $L(Y)=0$ supported on distinct nonadjacent pairs, with $Y_{xy}=-Y_{uv}$ around each circuit $x,u,y,v$, have dimension at least $285$.
* The further equations $`(YA)_{xy}+(YA)_{yz}+(YA)_{zx}=0`$ on triangles still leave at least $54$ dimensions. At any fixed vertex $x$, ask for a nonzero such $Y$ with $A Y e_x=3Y e_x$.

These are intermediate targets. A contradiction would follow from an independent upper bound below the forced dimension. The idea of first removing prescribed modes and then estimating a quadratic form is inspired by the [Hermite and Schur form](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Ramanujan/GramIntersectionMatrix/HermiteSchurForm.lean#L1-L108).

## Rational square weights

Write $S$ for the symmetric matrices, $Z$ for those supported on the diagonal and the edges, $R$ for the kernel of $L$ in $S$, and $D$ for the matrices in $S$ supported on distinct nonadjacent pairs with opposite values on the diagonals of every square. Put $k=\dim(Z\cap R)$ and $m=\dim(D\cap R)$. All dimensions are over $\mathbb Q$.

The following statements are in `Conway99.Correspondence`.

| Statement | Consequence for every graph with the prescribed parameters |
| --- | --- |
| [edge_kernel_bound](../../lean/Conway99/EdgeKernel.lean) | $k\le13$ |
| [dimension_sum and square_dimension](../../lean/Conway99/ShiftTrace.lean) | $m+k\ge298$, hence $m\ge285$ |
| [primitive_dimension](../../lean/Conway99/SquareCurl.lean) | For any ordering of each triangle, at least $54$ dimensions in $D\cap R$ have zero cyclic sum of $YA$ on every ordered triangle. |
| [rooted_dimension and rooted_witness](../../lean/Conway99/SquareCurl.lean) | At any one vertex $x$, imposing $AY e_x=3Y e_x$ as well leaves dimension at least $11$. For each such matrix $(YA)_{xy}=0$ at every neighbor $y$ of $x$. |

The vertex can be chosen arbitrarily before choosing the matrix. The column at that vertex can vanish. None of the inequalities uses a lower bound on prism count.

### The edge kernel

For $X\in R$, multiplying the equation on the right by the all-ones matrix $J$ gives $(A+15I)XJ=0$, so $XJ=0$. In $Z\cap R$ the diagonal equations then force $X_{xx}=0$. The edge equations say the three weights around any triangle sum to zero. The nonedge equations say the four side weights around any square sum to zero.

On the $1386$ ordered edges let $H$ move $(x,y)$ to $(u,v)$ when $x,y,v,u$ form a circuit. The [two projections](../../lean/Conway99/DartSquares.lean) of its neighborhood are bijective onto the twelve neighbors of $x$ and $y$ outside their triangle $xyz$. Sum the four-side equation over these twelve moves. The two side sums incident with $x,y$ contribute $-2X_{xy}-X_{xz}-X_{yz}=-X_{xy}$. Hence $Hw=-11w$ for $w(x,y)=X_{xy}$.

Put $K=H^2-12I$. Its row sums are $132$. If two distinct ordered edges have the same first coordinate they have no common neighbor in $H$, by injectivity at that neighbor. Otherwise projection into the common neighbors of the two first coordinates is injective. Thus $0\le K_{ij}\le 2$. We have $Kw=109w$. Let $r$ cycle each triple $(x,y),(y,z),(z,x)$, so $w(i)+w(ri)+w(r^2i)=0$. Write $\bar i$ for reversal and define
```math
 M_{ij}=K_{ij}+K_{i\bar j}-4(H_{ij}+H_{i\bar j}).
```
We have $Mw=306w$ by symmetry of the weights.

The [first estimate](../../lean/Conway99/DartArrival.lean) is $\sum_j M_{ij}^2\le1296$. Put $i=(x,y)$ and $j=(u,v)$, and write $C_j=[x\sim u]$, $D_j=[y\sim v]$. Then $\sum_j C_j K_{ij}=\sum_j D_j K_{ij}=12$. Indeed, after a first step to $(a,b)$ the third vertex of $xa$ is an admissible first endpoint for the second step, and is the only one adjacent to $x$.

If $C_j=1$, then $K_{ij}\le1$ and $K_{i\bar j}=0$. For the latter, a two-step path via $(a,b)$ to $(v,u)$ would make $u$ a common neighbor of $x,b$, hence $u=y$ or $a$. The first forces a return to the start by injectivity of the second endpoint. The second repeats a vertex on the next square. The same conclusions hold for $D_j=1$. If both indicators are one and $K_{ij}\ne0$ then $H_{ij}=1$. These give
```math
 M_{ij}(K_{ij}-4H_{ij})\le4K_{ij}-3(C_j+D_j)K_{ij}+16H_{ij}.
```
Summing and adding the reversed terms gives $2(4\cdot132-3\cdot24+16\cdot12)=1296$.

The [second estimate](../../lean/Conway99/TriangleArrival.lean) is $\sum_j M_{ij}M_{i,rj}\ge-96$. For $H_{ij}=1$ let $t$ be the third point of $uv$. Count the two-step paths from $i$ to $(u,t)$. A middle edge $(a,b)$ has $a\sim u$ and $b\sim t$. Interchanging $(u,v)$ and $(a,b)$ cannot give another such path. Otherwise $b,v$ have the three common neighbors $y,t$ and the third point of $ab$. The latter two are distinct because $a,u$ already have $x$ as the unique common neighbor. There are twelve ordered pairs with adjacent first endpoints, hence at most six paths. The orientation $(t,u)$ contributes zero by the first estimate. Reversing $i$ gives at most six more for the other edge of the destination triangle. Thus the sum of the two-step counts over both neighboring columns of every one-step destination, using both orientations, is at most $24$. Only mixed products can be negative, with coefficient $-4$.

For $B_{ij}=2M_{ij}-M_{i,rj}-M_{i,r^2j}$ we have $Bw=918w$. The [rational trace estimate](../../lean/Conway99/TraceMultiplicity.lean) gives
```math
 918^2 k\le\|B\|_F^2
 =6\sum_{ij}(M_{ij}^2-M_{ij}M_{i,rj})
 \le6\cdot1386\cdot(1296+96)<14\cdot918^2.
```
Indeed, the orthogonal projection $Q$ onto the image of the weight space satisfies $BQ=918Q$. Expand the squared norm after subtracting $918Q$.

### Orthogonality

The [mixed projection](../../lean/Conway99/MixedDimension.lean) sends $X$ to $E X F+(E X F)^t$, where $E$ and $F$ are the spectral projections at $3$ and $-4$. Its range is $R$. Taking traces gives $\dim R=54\cdot44=2376$, $\dim S=4950$ and $\dim Z=792$. The [projection onto $`D`$](../../lean/Conway99/DiagonalSigns.lean) uses one quarter of $X_{xy}+X_{yx}-X_{uv}-X_{vu}$ at a nonedge $xy$ with common neighbors $u,v$. Its trace is $99\cdot84/4=2079$.

For $Y\in D$, $L(Y)$ vanishes on the diagonal and the edges. At an edge $xy$, the external neighbors match across the twelve squares, so the two sums cancel. Also $\mathop{\mathrm{tr}}(YJ)=0$, by pairing $Y$ with $L(A)=24I-A+4J$. Thus $D+R$ is orthogonal to $L(Z)+\mathbb Q J$ for the trace pairing. To see the extra dimension from $J$, suppose $L(X)=J$ for $X\in Z$. Write $a=\mathop{\mathrm{tr}}(X)$, $b=\mathop{\mathrm{tr}}(XA)$, $d=\mathop{\mathrm{tr}}(XJ)=a+b$. Testing against $I,A,J$ gives
```math
 a+2b=99,\qquad 24a-b+4d=1386,\qquad 29d=9801.
```
These equations are inconsistent. Counting dimensions in $S$ yields
```math
 (2079+2376-m)+(792-k+1)\le4950.
```

There are $231$ cyclic equations. For $Y\in D\cap R$ the column $FYe_x$ lies in the $44$-dimensional negative eigenspace and vanishes at $x$. This is a proper hyperplane condition because $F_{xx}=4/9$. Hence imposing $FYe_x=0$ costs at most $43$ more dimensions.

### Comparison

[Davis and Codex on transport](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/conway-99-transport/holonomy/primitive.md) also use ordered edges. Their [alternating square relations](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/conway-99-transport/RANK.md) have a different sign pattern. Here every side has coefficient $+1$ in the edge kernel and the two diagonals have opposite signs in $D$. The [older opposite-sign theorem](odd_walks.md) applies when individual parallel sides are negatives of one another. The four-side equation alone does not give that implication.

## Testing lifts from edge weights

Fix an arbitrary ordering $c$ of every triangle. Over $\mathbb Q$ let $P_c$ denote the subspace in the third row of the table. Take an arbitrary skew matrix $W$ supported on edges. A lift of $Y$ means that $AW-WA$ agrees with $Y$ on all pairs of distinct nonadjacent vertices. The intermediate target was to show that the subspace of $P_c$ admitting a lift has dimension at most $k$, hence codimension at least $41$ in $P_c$. This tests whether the forced weights can be explained by triangle rotations or the more general edge commutators.

[The lift bound](../../lean/Conway99/CyclicLift.lean) is `lift_rank`. The subspace is characterized by `liftable_iff`, and `lift_codimension` and `no_edge_lift` give the codimension bound and a nonzero witness on which every skew edge matrix fails at some nonedge.

Put $B=AW-WA$ and $d=W\mathbf 1$. For a lift of $Y\in P_c$, $B-Y$ lies in $Z$. Since $Y$ has zero row sums and vanishes on edges and the diagonal, the row sum of $B$ at $i$ is $B_{ii}+(BA)_{ii}$. The first term is $-2d_i$. For the second, $AWA$ is skew and $WA^2=12W-WA+2WJ$, giving $-d_i$. Hence $(A-14I)d=-3d$, which forces $d=0$ since $11$ is absent from the spectrum. Now $L(B)=[A^2+A,W]=2[J,W]=0$. This puts the [remainder](../../lean/Conway99/EdgeLift.lean) $B-Y$ in the edge kernel.

If the remainder vanishes then $B$ vanishes on edges, so $W_{xy}=W_{yz}=W_{zx}$ around each triangle. Also $YA$ is skew on edges. The equation for the cyclic sum of $YA$ gives $\mathop{\mathrm{tr}}(YAW)=0$ after summing over triangles. Consequently
```math
 \mathop{\mathrm{tr}}(Y^2)=\mathop{\mathrm{tr}}(YB)=2\mathop{\mathrm{tr}}(YAW)=0.
```
This forces $Y=0$. On the space of pairs $(Y,W)$ the kernel of the remainder map is therefore contained in the kernel of projection to $Y$. The latter projection has rank at most $k$. The inequality $\dim P_c-k\ge54-13=41$ follows.

This does not prove that the graph forces a lift. That implication would contradict `no_edge_lift` and prove nonexistence. The matrix equation for a lift constrains all nonedges simultaneously.

## A local test for the obstruction

Take $Z\in D$. Ask whether $(ZA)_{xy}=0$ at every edge and
```math
 L(Z)_{xy}=L(Z)_{uv}
```
around every circuit $x,u,y,v$. This is a linear system purely on square weights. It has no chosen orientation, distinguished vertex, symmetry assumptions or lower bound on prism count. The intermediate target is to force rational nullity at least $41$ using the lift obstruction. In particular a bound of $40$ on this nullity would already exclude the graph. The equality compares values on distinct diagonals. It does not impose that either is zero.

[The residual space and the local bound](../../lean/Conway99/SquareBoundary.lean) are `residual_dimension` and `balanced_dimension`. Write $T$ for the image of the skew edge matrices under $W\mapsto AW-WA$ followed by restriction to nonedges, keeping zero entries elsewhere. This is a subspace of $D$ by summing the four skew weights around a square. Since $P_c\cap T$ has codimension at least $41$ in $P_c$, the space $(P_c+T)\cap T^\perp$ has dimension at least $41$.

For $Z$ in that orthogonal complement test against a skew matrix with a single pair of opposite entries on an edge. It gives $`(ZA)_{xy}=(ZA)_{yx}`$ there. Every element of $D$ has $`(ZA)_{xy}=-(ZA)_{yx}`$ on edges, so both vanish. Taking the diagonal of $ZA^2$ now shows $ZJ=0$.

Write $Z=Y+B$ with $Y\in P_c$ and $B\in T$. Since both have zero row sums, the lift calculation gives a skew edge matrix $W$ with $WJ=0$ and $AW-WA-B$ supported on edges and the diagonal. Applying $L$ yields $L(Z)=L(B)=L(B-AW+WA)$. On a nonedge the right side is a sum on four sides, unchanged by passing to the opposite diagonal. This gives both local conditions.

An upper bound is still missing. A nonzero $Z$ need not obey $L(Z)=0$. Applying the original cyclic or mixed equations to it would require an additional argument.

## Columns at one vertex

Fix $x$ arbitrarily. In [LocalColumns](../../lean/Conway99/LocalColumns.lean), `local_dimensions` gives the dimensions of the $3$ and $-4$ eigenspaces vanishing on the fourteen neighbors of $x$ as $40$ and $30$. Indeed both restrictions to the neighbors are onto. For a neighbor $y$ with mate $z$, the projections
```math
 E(28e_y/15-7e_z/15+14e_x/45),\qquad
 F(21e_y/8+7e_z/8+7e_x/16)
```
each restrict to the coordinate vector at $y$.

On the residual subspace the column $Xe_x$ has sum zero. Both $Xe_x$ and $AXe_x$ vanish on the neighbors. Therefore $(A-3I)Xe_x$ lies in the $30$-dimensional subspace and $(A+4I)Xe_x$ in the $40$-dimensional one. `residual_columns` gives dimensions at least $11$ and $1$ for their respective kernels on that space. `balanced_witness` gives a nonzero balanced matrix for each of the two choices, with $L(X)=L(B)$ for some $B$ supported on edges and the diagonal.

For $Y\in P_c$, $(A+4I)Ye_x$ lies in the positive eigenspace and vanishes at $x$. Its rank as a function of $Y$ is at most $53$. `primitive_negative` therefore gives a nonzero kernel here too. The column at $x$ may vanish in every one of these statements.

## Verification

Run `lake build +Conway99.LocalColumns` from the repository root. The [audit](../../lean/Conway99/Audit.lean) prints the axioms. The joint export of the 24 statements passed `leanchecker-paranoid --from-export`. All 24 axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`.

## Upper bound problem

The 24 statements above passed a blind statement review against [Conway's source](https://oeis.org/A248380/a248380.pdf). The upper bound has to concern the very same space of balanced matrices over the rationals. For any finite $G$ with the locked parameters, [the edge estimate](../../lean/Conway99/BoundaryRank.lean) gives
```math
 \dim\ker(\mathrm{boundary}|_{\mathrm{skewEdges}})\le k,\qquad
 \dim\mathrm{Balanced}\le 1386+k\le1399.
```
This first estimate uses only the equations on edges. The desired bound is $40$.

Here and below $\partial W$ means the restriction of $AW-WA$ to distinct nonedges with zeros elsewhere. It is the Lean map `boundary` on skew edge matrices.

First, the [skew case](../../lean/Conway99/SkewCommutant.lean) of the [Davis and Codex sparse commutant theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/conway-99-transport/DIRECTED.md) follows from the [energy bounds](transport_energy.md). Suppose $AW=WA$ and $W\ne0$. At an ordered edge the value is the average of its twelve opposite translates, using zero row sums and equality around triangle turns. The positive maximum is preserved across every square. The unoriented support of the maximum is a nonempty selection of triangles with no crossing links. The cut bound makes it the full selection. The maximum then orients every edge cyclically on triangles, with no reversals across squares. This contradicts the reversal bound.

Thus if $\partial W=0$, the map $W\mapsto AW-WA$ is injective on this kernel and lands in the edge kernel by the lift calculation with $Y=0$. Consequently the image of $\partial$ in $D$ has dimension at least $693-13=680$. For a balanced matrix $X$, both $XA$ and $AX$ vanish on edges. This gives
```math
 \mathop{\mathrm{tr}}(X\partial W)=\mathop{\mathrm{tr}}((XA-AX)W)=0.
```
The two spaces in $D$ are orthogonal, so the sum of their dimensions is at most $2079$.

### Contact estimate

With the same unrestricted $G$ let $P$ denote the trace-orthogonal projection to $D$, $T=PLP$ and $H=(14I-A)/2$. The [contact trace](../../lean/Conway99/ContactTrace.lean) and [rank estimate](../../lean/Conway99/RankEnergy.lean) over $\mathbb Q$ are
```math
 \mathop{\mathrm{tr}}(T^2)\ge27027,\qquad
 \mathop{\mathrm{tr}}(T^2)-\mathop{\mathrm{tr}}(H^2)
 \le49(1399-\dim\mathrm{Balanced}).
```
The first tests the response on the diagonals when an endpoint moves one step. The second removes the part coming from edge commutators and bounds the rest by the spectral gap $7$. Together these imply $\dim\mathrm{Balanced}\le953$. A much smaller upper bound is needed.

The statement `balanced_contact_bound` applies to every graph with the locked parameters. Here is the calculation.

For a circuit $x,u,y,v$ let $d$ be the [matrix](../../lean/Conway99/SquareImpulse.lean) with entries $+1$ at $xy,yx$, $-1$ at $uv,vu$ and zero elsewhere. Then $4P(e_x e_y^t)=d$. Write $Z=P L(d)$. We have $Z_{xy}=1$. At each neighbor $z$ of $y$ other than $u,v$, the entry $`L(d)_{xz}`$ is one. On the other diagonal of that square $L(d)$ is nonpositive, since both endpoints are neighbors of $x$ and hence distinct from $x,y$. So $`Z_{xz}\ge1/2`$. This gives $`(ZA)_{xy}\ge6`$ and likewise $`(AZ)_{xy}\ge6`$. Hence $`L(Z)_{xy}\ge13`$. Rotating the original square reverses the sign of $d$, giving $`L(Z)_{uv}\le-13`$. This yields $T^2(e_xe_y^t)_{xy}\ge13/4$ at every ordered nonedge. The other diagonal entries of the operator are zero, so the trace is at least $99\cdot84\cdot13/4$.

For a vertex function $f$ define $B f=-2P(f\mathbf1^t+\mathbf1 f^t)$. Let $R X=(A-11I)^{-1}P(X)\mathbf1$. The [vertex action](../../lean/Conway99/VertexAction.lean) gives
```math
 T\partial W=B(W\mathbf1),\qquad R\partial W=W\mathbf1,\qquad
 TB=BH,\qquad RB=H.
```
Indeed $L(AW-WA)=2(JW-WJ)$, and applying $L$ to a matrix supported on edges and the diagonal produces equal values across each pair of opposite diagonals. The row identity follows from the same calculation as for a lift. Taking $W_{ij}=A_{ij}(f_i-f_j)/2$ gives $\partial W=B f$ and $W\mathbf1=H f$.

Consequently $U=T-BR$ kills all edge outputs. It kills the balanced matrices by their defining equations. It factors through $P$, so the [rank argument](../../lean/Conway99/ContactRange.lean) gives
```math
 \mathop{\mathrm{rank}} U+\dim\mathrm{Balanced}\le1399.
```
The trace identity $\mathop{\mathrm{tr}}U^2=\mathop{\mathrm{tr}}T^2-\mathop{\mathrm{tr}}H^2$ follows by cycling the products, with $\mathop{\mathrm{tr}}H^2=10395/2$. On $D$ the operator $U$ is self-adjoint because $T$ is, and $\mathop{\mathrm{tr}}((Bf)X)=-4 f^t X\mathbf1$. Thus its image is orthogonal to all $Bf$ and consists of matrices with zero row sums.

On this image $UX=PL(X)$. Write $C=A+I/2$. Since $C^2=(49/4)I+2J$ and $X\mathbf1=0$, the squared Frobenius norm of $CX$ is $`(49/4)\|X\|^2`$. Therefore
```math
 \|UX\|^2\le\|CX+XC\|^2\le49\|X\|^2.
```
In a rational orthogonal basis of its image each diagonal entry of $U^2$ is at most $49$. Hence $\mathop{\mathrm{rank}}U\ge\lceil(43659/2)/49\rceil=446$ and $\dim\mathrm{Balanced}\le953$.

The lower bound of $41$ and the upper bound of $953$ are compatible. No restriction on the automorphism group enters either estimate. Run `lake build +Conway99.RankEnergy` to include the upper bound.

All 36 roots through `balanced_contact_bound` passed a blind statement review, the joint kernel check and the axiom audit. Run `lake build +Conway99 +Conway99.Audit` for the two build targets.

## Relating the two nullities

For the same arbitrary graph with no further hypotheses, put $b=\dim\mathrm{Balanced}$ and let $\kappa$ be the nullity of $\partial$ restricted to skew edge matrices. The next target is
```math
m+\kappa\le b+231+k,\qquad b+529\le 2m+\kappa.
```
This would reduce the question $b<100$ to $m\le307$, using $\kappa\le13$. The method is to identify exactly which solutions of the original mixed equation arise from edge weights, then bound the remaining freedom using the unused dimensions in the orthogonality argument.

### Counting the lifts

Put $\Phi W=[A,W]-\partial W$, and $\mathcal O=\mathop{\mathrm{im}}\partial$ on skew edge matrices. The kernel of $\Phi$ consists of cyclic weights on triangles. The [projection onto this kernel](../../lean/Conway99/TurnProjection.lean) first takes the skew part on the edges, then averages over the three turns in each directed triangle. Its trace is $1386/6=231$. The restriction of $\partial$ to this kernel is injective by skew commutant rigidity.

Let $B$ be symmetric, supported on edges, with row sums zero and triangle sums zero. The [section](../../lean/Conway99/EdgeSection.lean) of $\Phi$ is the skew edge matrix defined by
```math
 W_{xy}=(B_{yz}-B_{xz})/3
```
for the third point $z$ of an edge $xy$. On edges the identity $\Phi W=B$ follows from the triangle sums. At a vertex $i$ we have $`([A,W]A)_{ii}=-(W\mathbf1)_i`$ and $`(BA)_{ii}=0`$, so $W\mathbf1=0$. This gives the diagonal identity as well.

Every element of the edge kernel satisfies these hypotheses. For every skew edge matrix $W$, $\partial W$ belongs to the mixed square space precisely when $\Phi W$ belongs to the edge kernel. The forward implication is the lift calculation. Conversely the vanishing diagonal of $\Phi W$ gives $W\mathbf1=0$, so $L([A,W])=0$. Thus the preimage has dimension $231+k$. Passing to the image loses exactly $\kappa$ dimensions, giving
```math
 \dim(D\cap R\cap\mathcal O)=231+k-\kappa .
```

Write $r$ for the dimension of the residual space. The [decomposition](../../lean/Conway99/SquareSplit.lean) gives
```math
 \dim P_c=m-231,\qquad r=m-231-k+\kappa .
```
Indeed $P_c$ is orthogonal to the image of the cyclic weights and is cut out by 231 equations in $D\cap R$. Thus these spaces sum to $D\cap R$. Projecting away $\mathcal O$ has the same image on $P_c$ as on $D\cap R$.

### The cost of the local relaxation

For balanced $X$, $L(X)$ is orthogonal to $D+R$. Its class modulo $L(Z)+\mathbb QJ$ vanishes precisely when $X$ is residual. To see the reverse implication, suppose $L(X)=L(B)+aJ$ with $B\in Z$. Testing against $I,A,J$ as in the dimension argument gives $a=0$. Now $B$ has zero row sums since $X$ and $X-B$ do. The diagonal and edge equations for $L(B)$ give zero diagonal and triangle sums for $B$. Use the section above. Then $X+\partial W=X-B+[A,W]\in D\cap R$. Also $X$ is orthogonal to $\mathcal O$ because it is balanced, so $X$ is residual.

In particular the [excess estimate](../../lean/Conway99/SquareExcess.lean) is
```math
0\le b-r\le m+k-298.
```
This is the dimension left over in the earlier orthogonality argument. Combining it with the formula for $r$ gives the two displayed bounds on $b$. Either $m\le307$ or $m+k\le314$ would suffice to make $b$ two digits. Neither hypothesis follows from the lower bound $m+k\ge298$. Even a two-digit upper bound greater than or equal to $41$ would require a further argument for nonexistence.

Running `lake build +Conway99.SquareExcess` includes these bounds. The eleven statements added here passed a blind review. The joint export of all 47 statements passed the kernel check. The audit listed only the standard axioms.

## Three contact steps

For every finite simple graph with the locked parameters, still over $\mathbb Q$, write $O=2(T-P)$. The [three-step count](../../lean/Conway99/CubicContact.lean) and [rank estimate](../../lean/Conway99/CubicRank.lean) give
```math
 \mathop{\mathrm{tr}}O^3\le108108,\qquad
 505\le \mathop{\mathrm{rank}} U,\qquad b\le881+\kappa .
```
Together with [the bound $`k\le12`$](../../lean/Conway99/BalancedSurplus.lean) this gives
```math
 43\le b\le893,\qquad 286\le m\le1124 .
```
The estimate uses the cancellation between steps on the two diagonals. It does not need a positive lower bound on the number of prisms.

Work on ordered nonedges. Set all entries outside these positions to zero. On the circuit $x,u,y,v$ use the [three operators](../../lean/Conway99/DiagonalMoves.lean)
```math
 (KX)_{xy}=\sum_{\substack{z\sim y\\ z\notin N[x]}} X_{xz},\qquad
 (FX)_{xy}=(KX)_{yx},\qquad
 (CX)_{xy}=(KX)_{uv}+(KX)_{vu}.
```
Put $M=K+F$ and $Z=M-C=4PK$. Then $PZ=Z$, $ZP=O$ and $\mathop{\mathrm{tr}}Z=0$. Cycling the factors gives $\mathop{\mathrm{tr}}O^3=\mathop{\mathrm{tr}}Z^3$. All three step matrices are entrywise nonnegative.

* [Keeping a corner](../../lean/Conway99/FixedCorner.lean) gives $\mathop{\mathrm{tr}}M^3\le83160$. Terms containing $F$ cannot close. For $K^3$ there are at most ten choices of first step per ordered nonedge, since the two triangles at $y$ through $u$ or $v$ do not survive whole outside $N[x]$. The same file gives $\mathop{\mathrm{tr}}CM^2\ge\mathop{\mathrm{tr}}CF^2=16632$. For each ordering of $u,v$ the third vertex of the edge $vy$ gives a forced return.
* [Two changes of diagonal](../../lean/Conway99/SharedCorner.lean) give $\mathop{\mathrm{tr}}C^2K\le16632$. After moving to $(u,z)$ with $z\sim v$, a return forces $z$ to be the third point of $xv$. Write $w$ for the common neighbor of $u,z$ other than $x$. Then $w\ne y$. Of the at most two common neighbors of $w,y$ one is $u$, which lies in $N[x]$. At most one remains for a closing step.
* For [the reversed return](../../lean/Conway99/BentCorner.lean) we get $\mathop{\mathrm{tr}}C^2F\le8316$. Put $e=(x,v)$, $f=(u,y)$ and let $i,w$ be the third points of $ux,uy$ respectively. Each return through $(u,z)$ gives two consecutive opposite moves $e\to(i,z)\to(u,w)$. The last dart bends $f$ within its triangle. For fixed $e,f$ the middle dart is determined if it exists. The bound of six bent arrivals at neighbors of each $e$ gives $1386\cdot6$.

Using $\mathop{\mathrm{tr}}C^3\ge0$ now gives
```math
 \mathop{\mathrm{tr}} Z^3\le83160-3\cdot16632+3(16632+8316)=108108.
```
Expansion of $O=2(T-P)$ gives $\mathop{\mathrm{tr}} T=2079$ and $\mathop{\mathrm{tr}}T^3\le3\mathop{\mathrm{tr}}T^2+18711/2$. Subtracting the [first three moments](../../lean/Conway99/ReducedMoments.lean) of $H$, namely $693,10395/2,164241/4$, gives
```math
 \mathop{\mathrm{tr}} U=1386,\qquad
 \mathop{\mathrm{tr}} U^2\ge43659/2,\qquad
 \mathop{\mathrm{tr}} U^3\le3\mathop{\mathrm{tr}} U^2-64449/4.
```
On the image of $U$ the energy estimate gives $U+7I\ge0$. Apply it to $(2U-13I)X$ and take traces there. The polynomial $(t+14)(t-13)^2=t^3-12t^2-195t+2366$ at $t=2U$ gives
```math
 2366\mathop{\mathrm{rank}} U
 \ge390\mathop{\mathrm{tr}}U+48\mathop{\mathrm{tr}}U^2-8\mathop{\mathrm{tr}}U^3
 \ge1193346.
```
This forces rank at least $505$. The [partition](../../lean/Conway99/BalancedContact.lean) gives $b+\mathop{\mathrm{rank}}U=1386+\kappa$. Finally $m+\kappa\le b+231+k$, $m+k\ge298$ and $b\ge43+\kappa$ give the stated intervals. To rule out every graph by the balanced dimension alone would require a strict contradiction, for instance $b\le42+\kappa$.

Run `lake build +Conway99.CubicRank` for the combined bounds. The 60 statements through this calculation passed blind statement reviews and a joint kernel check. The axiom audit reported only the standard axioms.
