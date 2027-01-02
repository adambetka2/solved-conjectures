# Lines of negative evaluations

The [39-vertex test](outer_test.md) has a remainder supported on the exterior of a triangle. This note gives the arguments for [branch_five](../lean/Conway99/BranchLoss.lean) and [line_seven, line_saving and line_test_bound](../lean/Conway99/LineLoss.lean).

Let $G$ be any [graph in the question](../lean/Conway99/MathlibStatement.lean), with adjacency matrix $A$. Work over $\mathbb Q$. For any $S\subseteq V$ take **all** the supported modes
```math
 H(S)=\{f:Af=-4f,\ f|_{V\setminus S}=0\}.
```
Write $d=\dim H(S)$ and $q=\dim R(S)$, where $R(S)$ is [outerRemainder](../lean/Conway99/OuterTest.lean), the symmetric matrices with columns in $H(S)$ and zeros on edges and the diagonal.

**Claim.** If $d=5$ then $q\le2$. If $S$ lies in the exterior of a triangle and $d=7$ then $q\le8$. Thus for every triangle and every qualifying choice of the two samples in the test,
```math
 m\le h\le m+12\le735 .
```
No change to the numerical bounds on $m$ follows.

The [verification record](outer_test.md#verification-of-the-lean-results) covers the dimension-five and dimension-seven arguments. The separate dimension-six argument at the end remains on paper.

## Evaluations

Suppose $d=5$ and $q\ge3$. Then $q=3$ by [negative_column_bound](../lean/Conway99/NegativeColumns.lean). Put $U=H(S)^*$ and let $v_i\in U$ be evaluation at vertex $i$. These evaluations span $U$. The active vertices $`D=\{i:v_i\ne0\}`$ induce a connected graph by [negative_component](../lean/Conway99/NegativeColumns.lean).

Every matrix in $R(S)$ has the form $X_{ij}=B(v_i,v_j)$ for a unique symmetric bilinear form $B$ on $U$. Indeed every linear relation among the evaluations annihilates each column and, by symmetry, every row. Conversely any such form gives a matrix with columns in $H(S)$. Let $\mathcal B$ be the resulting three-dimensional space of forms with the required zeros.

Refer to one-, two- and three-dimensional vector subspaces of $U$ as projective points, lines and planes. An active point is $p=\langle v_i\rangle$ for $i\in D$. At each such point put
```math
 T_p=\{w\in U:B(v_i,w)=0\text{ for every }B\in\mathcal B\}.
```
The forms with $p$ in their radical give matrices with columns in $`H(S\setminus\{i\})`$, of mode dimension four. They form a space of dimension at most one by the same column bound. Hence $B\mapsto B(v_i,-)$ has rank at least two and $\dim T_p\le3$.

There is [no plane containing an active point](../lean/Conway99/BranchTangent.lean) on which every form vanishes identically. Such a plane would equal $T_p$ at each of its active points. It would contain all active neighbors of each such point and hence, by connectivity, all the evaluations.

Take the distinct lines spanned by independent evaluations at adjacent vertices. Every form vanishes identically on each line. Every active point lies on one of these lines, since a path to a different point must first change direction somewhere. At most two of the lines pass through any active point. Indeed three would lie in its projective tangent plane $T_p$, and a quadratic polynomial on a plane vanishing on three distinct lines vanishes identically. For this fact take coordinates in which two lines are the first and second coordinate hyperplanes. The polynomial is a multiple of the product of those coordinates, and a third line forces that multiple to vanish.

## Incidences and projection

Let $\Gamma$ be the finite simple graph on the lines, joining two when they share an active point. Call the shared point a branch. Distinct edges give distinct branches since at most two lines pass through each active point. A path in the active set connects its successive lines, so $\Gamma$ is connected. It has at least two nodes because the evaluations span $U$.

Fix any edge $LM$ of $\Gamma$ with branch $p$. The two lines span a vector space of dimension three contained in $T_p$. Thus $\dim T_p=3$ and there is a nonzero form in $\mathcal B$ with $p$ in its radical. Its rank is exactly four. Indeed if its rank were at most three, the corresponding nonzero matrix would have columns in its own column space of dimension at most three, contradicting [negative_column_bound](../lean/Conway99/NegativeColumns.lean). The ranks agree because the evaluations span $U$.

Project from $p$ to $U/p$. The chosen form induces a nondegenerate symmetric form in dimension four. The lines other than $L,M$ project to totally isotropic lines. They remain distinct. Otherwise a plane through $p$ would contain two distinct lines avoiding $p$. On that plane each quadratic polynomial would be a multiple of the product of the two line equations. Its zero at $p$ would make it identically zero, which is impossible.

We use two elementary facts about totally isotropic lines in a nondegenerate four-dimensional space.

1. At most two such lines pass through any isotropic point $x$. Their directions in $x^\perp/x$ are isotropic points of a nondegenerate binary form.
2. The intersection graph of the lines is bipartite. Fix one such line $K$. Put $K$ and the lines disjoint from it in one class, and all other lines meeting it in the second. An isotropic point $x$ off $K$ is on exactly one isotropic line meeting $K$. Indeed $K^\perp=K$, so $x^\perp\cap K$ has vector dimension one and supplies the unique second point. Two lines disjoint from $K$ therefore cannot meet, by fact 1. Two distinct lines of the second class cannot meet off $K$ by uniqueness or on $K$ by fact 1.

Consequently $`\Gamma-\{L,M\}`$ is bipartite. All neighbors of $L$ other than $M$ project through the point which is the image of $L$. Thus every node has degree at most three. In [branch_color and branch_degree](../lean/Conway99/BranchProjection.lean) this argument uses three-dimensional subspaces containing $p$ in place of their two-dimensional images in $U/p$.

There is no triangle in $\Gamma$. Its three lines would meet pairwise at distinct points and lie in a plane, forcing every quadric to vanish there. There is also no four-cycle. If it were the entire graph, its four branches would span all the lines and hence $U$, impossible in dimension five. Otherwise there is an edge $LM$ leaving the cycle at $L$. Project from its branch. The two cycle neighbors of $L$ project to distinct lines meeting at the image of $L$. They also meet the projected line of the opposite node of the cycle. This contradicts bipartiteness of the intersection graph.

## Interpolation

Write $n$ for the number of lines and $e$ for the number of branches. Choose a linear functional on each line, requiring the two functionals on incident lines to agree at their branch. This gives [at least $`2n-e`$ dimensions](../lean/Conway99/BranchGlue.lean). Reading the chosen functionals at the $v_i$ gives a function $f$ on $D$, extended by zero elsewhere. The reading is injective since each line contains its two defining independent evaluations.

At each $i\in D$ a single linear functional agrees with the readings at $v_i$ and its neighbors. Indeed the at most two lines through $v_i$ carry functionals agreeing on their intersection, and every nonproportional active neighbor defines one of these lines. Applying the functional to $\sum_{j\sim i}v_j=-4v_i$ gives $((A+4I)f)_i=0$ on $D$. This implies $f^t(A+4I)f=0$. To extend the equation to the whole graph use $A^2=12I-A+2J$ and $AJ=14J$, where $J$ is the all-ones matrix. They give
```math
 7(A+4I)=\left(A+4I-\tfrac2{11}J\right)^2+\tfrac{14}{11}J .
```
Both terms have zero quadratic form at $f$, so $Jf=0$ and $(A+4I)f=0$. Thus $f\in H(S)$ and
```math
 2n-e\le5 .
```
This step uses the full supported mode space. An arbitrary five-dimensional subspace need not contain the interpolated functions.

No line can have degree one. Otherwise choose a nonzero functional only on that line, vanishing at its single branch. Nor can two degree-two lines be adjacent. On each choose a functional equal to one on the same representative of their common branch and vanishing at its other branch. Set the other functionals to zero.

In either case this gives a nonzero $f$ with the property that all lines through any point of its support belong to the chosen family. Their combined vector span has dimension at most three. Choose $0\ne g\in H(S)$ annihilating this span. The supports of $f,g$ are disjoint and anticomplete. Indeed a neighbor with proportional evaluation also lies in the span, and any other active neighbor defines a line of the family. This contradicts [negative_component](../lean/Conway99/NegativeColumns.lean) for $\langle f,g\rangle$.

## The contradiction

Let $n_2$ be the number of degree-two nodes. The degree sum gives $2e=3n-n_2$, hence $n+n_2\le10$. Some node has degree three because degree-two nodes cannot be adjacent. At any degree-three node $x$, let $b$ count its degree-two neighbors. The nodes at distance at most two number $10-b$, since triangles and four-cycles are absent. Thus
```math
 10-b\le n\le10-n_2 .
```
Every degree-three node is therefore adjacent to every degree-two node. If there were a degree-two node, its two neighbors would be the only degree-three nodes. Any other degree-two node would give a four-cycle. With just one degree-two node the graph would have only three nodes, impossible. Hence $n=10$, $e=15$ and all degrees are three.

Projection from any branch now leaves a bipartite graph on eight nodes with ten edges, maximum degree three and no four-cycle. Both parts have size four by the degree bound. On one side the sum of $\binom{\deg(L)}2$ is at least eight, since $\binom a2\ge2a-3$. The other side has just six pairs and no pair can have two common neighbors. This contradiction proves the claim in dimension five.

## Dimension seven

Take $S$ in the exterior of a triangle and suppose $d=7$. At an active vertex $i$, imposing a zero column leaves exactly $`R(S\setminus\{i\})`$ by symmetry, and lowers $d$ by one. The [column estimate](../lean/Conway99/NegativeColumns.lean) costs at most $d-3$ dimensions at some active vertex whenever $q>0$. Starting at $q\le2$ in dimension five gives $q\le5$ in dimension six and $q\le9$ in dimension seven.

Suppose $q=9$. For a vector $p$ write $\mathcal B_p$ for the forms killing $p$. At an active point $\dim\mathcal B_p\le5$, so $\dim T_p\le3$. At two distinct active points the space of forms killing both has dimension at most two by the [two-column deletion](../lean/Conway99/LineKernel.lean). Thus the line construction and interpolation apply again, now giving $2n-e\le7$. More generally, [line_section_bound](../lean/Conway99/LineSections.lean) gives at least $2k$ incident edges for every family of $k$ lines whose combined span is proper. Otherwise interpolation gives a nonzero mode on the chosen lines alone, contradicted by a mode annihilating their span as above.

### Restrictions and incidence

Let $K(W)$ consist of forms in $\mathcal B$ vanishing on $W\times W$. Every nonzero form has rank at least four as in dimension five. Thus $K(W)=0$ for $\dim W=6$. For $\dim W=5$ and $x\notin W$, the map $B\mapsto B(x,-)|_W$ on $K(W)$ is injective. Indeed a form in the kernel maps $W$ into the one-dimensional annihilator of $W+\langle x\rangle$, so its radical has dimension at least four.

If $W$ contains a chosen line and is proper, an active edge leaves it by connectivity. Write $p$ for its evaluation inside $W$ and $x$ for its evaluation outside. The reading $B(x,-)|_W$ kills $p$, and its kernel on $K(W)$ is $K(W+\langle x\rangle)$ since $B(x,x)=0$. This gives the [restriction estimates](../lean/Conway99/LineExtension.lean)
```math
 \dim K(W)\le4\quad(\dim W=5),\qquad \dim K(W)\le7\quad(\dim W=4).
```

A line $L$ and three neighbors $M,N,P$ [span at least five dimensions](../lean/Conway99/LineFree.lean). Otherwise their span has dimension four by the plane obstruction. One scalar reading detects the restriction to $L+M$, since both lines are null and meet. If that reading is zero, the branch $L\cap P$ pairs to zero with $L+M+P$, the full four-space. Together with $L\cap N$ this forces the form to vanish on $L+N$ too. It vanishes on the whole four-space since it vanishes on two hyperplanes and on a point of $P$ outside both. This would give restriction rank at most one, contrary to the bound on $K$.

No fourth line can even [meet $`L`$ geometrically](../lean/Conway99/LineDegree.lean). If it did, at the intersection $p$ we would have $\dim T_p\ge3$ and $\dim\mathcal B_p\ge5$. The point $p$ differs from the three active branches. For a branch $x$ on $L$, the forms in $\mathcal B_p$ killing $x$ kill all of $L$, so there are at most two independent such forms. Consequently the tangent at $x$ for $\mathcal B_p$ has dimension at most four. But it contains $L,M,N,P$ since $x$ is a linear combination of $p$ and each of the branches. This proves both the degree bound and that every intersection with a degree-three line is an edge of $\Gamma$.

A [four-cycle](../lean/Conway99/LineQuad.lean) would have two or more degree-three lines since adjacent degree-two nodes are excluded. Its corners span a four-space $W$. Choose an external branch $p$ on one of its lines. In the corner basis, the two opposite products are the only possible terms. Both coefficients vanish for forms killing $p$, since $p$ is interior to its side. Thus $\mathcal B_p$ vanishes on $W$. At a second external branch on a different side its tangent has dimension at most four by the two-column bound. This tangent contains $W$ and the external line at that branch. The second side and its three neighbors would then lie in $W$, which we have ruled out.

### The two possible cycles

Now [line_girth](../lean/Conway99/LineGirth.lean) forces a pentagon or a hexagon with $n=14$ in the latter case. In either cycle all sides have degree three. Indeed the corner span is proper, so a cycle of length $k$ needs at least $2k$ incident edges, and each side can have at most one external neighbor.

By the [corner calculation](../lean/Conway99/LineCorners.lean), the $k$ corners are independent, and in their span $W$ the common null points lie on the sides. The key is that [restriction to the corners](../lean/Conway99/LineProducts.lean) realizes every nonedge product. There are five such products for the pentagon and nine for the hexagon, exactly the lower bounds on the dimensions of the restrictions. Independence uses the same bounds one dimension earlier. A dependent fifth corner would leave at most one independent reading on the first four, and a dependent sixth would leave at most four on the first five.

In the hexagon case every other line meets the six-space $W$, hence meets a side and is adjacent to it. There are eight other lines and just six available incidences.

For a pentagon there are five external neighbors, one per side, distinct by the absence of triangles and four-cycles. Call their attachment points $p_i$. No external line lies in $W$, since it would meet two sides at active points. For $x\notin W$, the common kernel in $W$ of $B(x,-)$ for $B\in K(W)$ has dimension one by injectivity and $\dim K(W)=4$. For an $x$ on the $i$th external neighbor the kernel is $\langle p_i\rangle$. Therefore the five neighbors project to distinct directions modulo $W$. No two are adjacent. Any common active point would lie in $W$, hence on a third line.

At most one chosen line is disjoint from $W$. Indeed two such lines would be graphs of linear maps $F,F':U/W\to W$ in a fixed splitting. For any direction $x$ the vector $(F-F')x$ belongs to the common kernel above, by subtracting the two null equations. If the difference has rank one, at least four of the five directions would give the same kernel. If it has rank two, its image contains all $p_i$, impossible since the three interior points on consecutive sides are independent in the corner basis. This is the [fiber argument](../lean/Conway99/LineFibers.lean).

Every one of the five neighbors needs a further neighbor, which must be disjoint from $W$. A single line cannot meet all five. This [excludes the last cycle](../lean/Conway99/LineOutside.lean), proving $q\le8$ in dimension seven.

## Transfer to the test

At $d\ge8$ on the exterior, [frame_obstruction](../lean/Conway99/OuterLoss.lean) supplies an active vertex costing at most $d-4$ dimensions. Iterating to dimension seven gives $q\le\binom{d-2}{2}-(d-5)$, in particular $q\le12$ at $d=8$. For every qualifying choice, [outer_samples_left and outer_test_excess](../lean/Conway99/OuterTest.lean) give $d=8$ for $S=O\setminus F$ and $0\le h-m\le q$. The inequality $h\le735$ uses [gap_ceiling](../lean/Conway99/RunTotal.lean).

## Dimension six on paper

The following argument for $q\le4$ at $d=6$ has not been formalized. Suppose $d=6$ and $q=5$. The bound in dimension five gives $\dim T_p\le3$ at every active point. The line construction and interpolation therefore still work. At each branch the forms with $p$ in their radical now have dimension two. The projection produces a pencil of quadrics in a five-dimensional vector space. The argument giving the two colors and the degree bound no longer applies.

One can still force $n\ge10$ without a degree bound. Let $D_j$ take a collection of homogeneous forms of degree $j$ on the individual lines to the $e$ differences of their values at fixed representatives of the branches. Interpolation gives $\dim\ker D_1=6$. Indeed all compatible readings are in $H(S)$ and every element of $H(S)$ is obtained by restricting a single linear form. Choose a linear form nonzero at every branch, possible over $\mathbb Q$. Multiplication by its restrictions shows $\mathop{\mathrm{rank}}D_2\ge\mathop{\mathrm{rank}}D_1$. The kernel of restriction of global quadrics to the lines is precisely $\mathcal B$, since the lines contain every active point and every independent adjacent pair spans a line. Therefore
```math
 16=21-5\le\dim\ker D_2\le3n-(2n-6)=n+6.
```
At $n=10$ the ranks agree. Multiplying by two linear forms nonzero at the branches with pairwise distinct ratios there shows that $\mathop{\mathrm{im}}D_1$ is invariant under a diagonal operator with distinct eigenvalues. Such a pair exists since the branch points are distinct and only finitely many proper hyperplanes must be avoided when choosing the second form. Each coordinate occurs in the image. Polynomial interpolation in the diagonal operator isolates every coordinate, so $D_1$ is onto and $e=14$.

### How many lines can meet one line?

The rest of this note is a paper argument in the same hypothetical case $d=6$, $q=5$. The graph $\Gamma$ still counts only active branches. Form a second graph $\Delta$ by also using any intersection of the chosen lines at which $\dim T_p\le3$, defining $T_p$ by the same formula at an arbitrary projective point $p$. At most two chosen lines pass through such a point. Three would give a plane on which all the quadrics vanish, containing an active point of one of the lines. Thus distinct edges of $\Delta$ correspond to distinct points. This graph has no triangle, by the plane argument above.

Two restrictions of $\mathcal B$ are useful.

* Restriction to every vector hyperplane is injective. A quadratic vanishing there is divisible by a linear form and has rank at most two, whereas every nonzero member has rank at least four.
* For a four-dimensional vector subspace $W$ containing an active point, the restrictions have dimension at least two. Otherwise at least four independent quadrics vanish on $W$. For every $x\notin W$, the map $B\mapsto B(x,-)|_W$ on this kernel is injective. A form in its kernel has rank at most three, since in coordinates on $W$ followed by $x$ and one last basis vector, its first four rows are supported only in the last column. Thus the map is onto $W^*$. No line of the configuration can pass through a point of $W$ and a point outside it. This contradicts connectivity of the active set and the fact that its evaluations span $U$.

Fix a line $L$ and write $p_j=L\cap M_j$ for its intersections with neighbors in $\Delta$. Choose $w_j\in M_j\setminus L$ and let $u_j$ be its image in $U/L$. Any two $u_j$ are independent, since otherwise the three lines lie in a plane. In fact **any three are independent**. If three span only two dimensions, put $W=L+\langle w_1,w_2,w_3\rangle$. On this four-space, the cross terms of a quadric on $L\times(W/L)$ satisfy the three independent conditions $B(p_j,w_j)=0$, interpreting $p_j$ by any nonzero representative. Independence follows by taking $u_1,u_2$ as a basis and using the distinct $p_j$. There is at most one dimension of cross terms left. A form with zero cross terms descends to $W/L$ and vanishes on three distinct projective points there, so is zero. This contradicts the four-space restriction.

Any four $u_j$ are independent as well. If they span three dimensions, the corresponding $W$ is a hyperplane. Its six cross terms satisfy four independent conditions. In a basis of the first three directions the fourth has all coefficients nonzero and $p_4$ is distinct from the first three points. With zero cross terms the form descends to $W/L$, where four points with no three collinear impose four independent conditions on quadrics. Indeed the first three kill the diagonal and the fourth gives a nontrivial condition on the three other coefficients. We obtain at most $2+2=4$ dimensions on $W$, contradicting injectivity.

Suppose four neighbors occur. The map to cross terms on $L\times(U/L)$ has four independent row conditions, one at each $p_j$. It has kernel of dimension at most one, since a form with radical containing $L$ gives a matrix with columns in the four-dimensional space annihilating $L$, and [negative_column_bound](../lean/Conway99/NegativeColumns.lean) applies. Thus the map is onto the four-dimensional space of allowed cross terms. No fifth point is possible. Its condition would have to hold for every choice of the four rows, and its direction has a nonzero coordinate in their basis.

Moreover, no nonzero form can have a neighbor $M_j$ in its radical. It would kill row $j$ and its value on $p_j$ would kill the three other rows, already zero at their own distinct points. Its radical would then contain $L+M_j$, contradicting rank at least four. Thus
```math
 2\le\deg_\Delta(L)\le4,\qquad
 \text{the degree-four vertices of }\Delta\text{ form an independent set}.
```

### Four-cycles

For any family of $k$ lines spanning a proper subspace of $U$, at least $2k$ edges of $\Gamma$ are incident to the family, counting an internal edge once. Otherwise [branchGlue_local](../lean/Conway99/BranchGlue.lean) gives a nonzero compatible section supported on those lines. A mode annihilating their span contradicts connectivity as in the one-line argument.

Suppose four lines form a cycle in $\Delta$. The four intersection points span a four-space $W$, since a smaller span would force a plane. In their basis the restrictions of the quadrics lie in the two-dimensional span of the opposite products $x_1x_3,x_2x_4$. By the four-space restriction both products occur. Their common zeros in $W$ are exactly the four lines. Let $K$ be the three-dimensional space of forms vanishing on $W$.

For each nonzero direction $x\in U/W$ the three forms of a basis of $K$ give three independent functionals $B(x,-)|_W$ by the same rank argument. Their common kernel is a point $y(x)$ in the projective space of $W$. Any other chosen line meeting $W$ must meet it at $y(x)$ for its projected direction $x$.

At least four actual graph edges of $\Gamma$ leave the cycle, by the incident-edge bound. They give distinct points on the four sides, away from the corners. The map on projective directions $x\mapsto y(x)$ is injective. Indeed equality for two distinct directions would make their common point a kernel point for every direction, impossible here. Every meeting of another line with $W$ is an edge of $\Delta$. At an interior point of a side the two opposite products give two independent derivatives on $W$. At least one form in $K$ gives a nonzero derivative transverse to $W$, since otherwise the point would again be common to all the kernels. The corners already have two incident lines and $\dim T_p\le3$.

The four or more exit points span at least three vector dimensions. There are at most two on each side by the degree bound. Three points on three different sides are independent in the corner basis, and if just two sides occur the points span both sides. Any two external lines meeting $W$ are disjoint, since they meet $W$ at distinct points and project to distinct directions.

At most one chosen line is disjoint from $W$. Fix a splitting $U=W\oplus(U/W)$. Any such line is the graph of a linear map $F:U/W\to W$. For two such maps $F,F'$, subtracting the equations $B(x+Fx,x+Fx)=0$ for $B\in K$ gives
```math
 (F-F')x\in y(x).
```
If the difference has rank two, its image contains every $y(x)$, contradicting the span bound. If it has rank one, the direction $y(x)$ is constant away from its kernel, contradicting injectivity.

Consequently every external line meeting $W$ must be adjacent in $\Delta$ to the unique line disjoint from $W$, since it needs degree at least two. There are at most four such external lines. Hence $n\le4+4+1=9$, contradicting $n\ge10$.

### Five-cycles

Suppose $\Delta$ contains a five-cycle $C$. Its five corners span a hyperplane. Indeed any four consecutive corners are independent by the plane obstruction. If their span had dimension four, write the fifth in the first four as $c=(c_1,c_2,c_3,c_4)$, with every coordinate nonzero. After imposing the first three sides only the products $x_1x_3,x_1x_4,x_2x_4$ remain. The conditions $B(c,e_4)=B(c,e_1)=0$ are independent, contradicting the four-space bound.

In the corner basis on the hyperplane all five nonedge products occur by injectivity. Their common zeros there are exactly $C$. Every other line thus meets precisely one side of $C$, away from the corners. At an interior point of a side the nonedge products give three independent derivatives on the hyperplane, so each such meeting belongs to $\Delta$.

Number the sides $L_i$ cyclically modulo five. Let $D_i$ consist of the outside lines meeting $L_i$, with $k_i=|D_i|\le2$ and $k=\sum_i k_i=n-5\ge5$. Because triangles and four-cycles are absent, all remaining edges are matchings between $D_i$ and $D_{i+2}$. Interpolation gives $e\ge2n-6$. Therefore
```math
 k-1\le e-5-k\le \sum_i\min(k_i,k_{i+2})
 =k-\tfrac12\sum_i|k_i-k_{i+2}|.
```
No $k_i$ is zero. A zero and a two would force variation at least four, and with a zero and no two the sum would be below five.

If any $k_i=2$, some $k_i=1$ since adjacent degree-four vertices are impossible. The variation is exactly two, so all inequalities are equalities and $\Gamma=\Delta$. Each pair $D_j,D_{j+2}$ has an edge. Take the five-cycle through this edge and $L_j,L_{j+1},L_{j+2}$. The preceding lower bound of one attachment per side applies to every five-cycle. More precisely, every outside line is adjacent to a side and the number of degree-four vertices on any five-cycle is $k-5$. All degree-four vertices belong to the original cycle, since an outside vertex has at most three neighbors. Choosing $j$ to omit a given degree-four vertex contradicts the required count.

Thus $k_i=1$ for every $i$ and $n=10$. All degrees in $\Delta$ are at most three. Each outside line belongs to a five-cycle, since it has at least one outside neighbor and an edge between $D_i$ and $D_{i+2}$ gives such a cycle with $L_i,L_{i+1},L_{i+2}$. Every five-cycle spans a proper subspace, so at least ten edges of $\Gamma$ are incident to it. At most ten edges of $\Delta$ are incident to it. Equality forces all its vertices to have degree three in both graphs. This holds for every vertex, giving $e=15$, contrary to $e=14$.

### Girth at least six

Suppose first that a line $L$ has degree four in $\Delta$. Keep the notation $M_i,p_i,w_i,u_i$ for its four neighbors, points of intersection, chosen vectors and projected vectors. Take the span of the $w_i$ as complement to $L$. There is a nonzero form $B_0$ with radical $L$ by the cross term calculation. It induces a nondegenerate form on $U/L$. Take forms $B_i$ with
```math
 B_i(x,w_j)=\delta_{ij}\ell_i(x)\qquad(x\in L),
```
where $\ell_i$ is nonzero with kernel $p_i$. These five forms are a basis. For every nonzero $x\in L$ at least three rows $B_i(x,-)$ are independent. Thus every chosen line meeting $L$ is one of its four neighbors.

Every $M_i$ has a neighbor $N$ other than $L$. It misses $L$, since a triangle is impossible. It projects to a totally isotropic line for $B_0$ through $u_i$. We first check that all intersections on $M_i$ count in $\Delta$.

Write the meeting point with $N$ as $a=w_i+x$, $x\in p_i$. Choose $z\in N$ whose projection is independent of $u_i$. For every $b=w_i+y$ with $y\in p_i$, the two rows $B_0(b,-)$ and $B_i(b,-)$ are independent. The former is nonzero and annihilates $L$, and the latter restricts to $\ell_i$. If $\dim T_b>3$, every $B_j(b,-)$ with $j\ne i$ is a multiple of $B_0(b,-)$, by restriction to $L$. Hence $B_j(b,z)=0$, since $B_0(b,z)=B_0(a,z)=0$. But $B_j(a,z)=0$ as well. If $b\ne a$, then $B_j(y-x,z)=0$ for every $j\ne i$ forces all coordinates of $z$ outside $L+\langle w_i\rangle$ to vanish, since $\ell_j(y-x)\ne0$. This contradicts the choice of $z$. The point $a$ already has $\dim T_a\le3$ by the choice of $N$. This proves the assertion.

Consider the common null points outside $L$. Over any fixed nonzero projected vector $\sum_i c_i u_i$ a lift has the form $z=x+\sum_i c_i w_i$ with $x\in L$. When two or more coefficients are nonzero, the equations $B_i(z,z)=0$ determine $x$ uniquely if a solution exists. Indeed their linear parts in $x$ are $2c_i\ell_i$, which span $L^*$. At such a solution $\dim T_z\le3$, since $B_0(z,-)$ gives a further independent row annihilating $L$. When just $c_i$ is nonzero, every solution belongs to $M_i$ because $B_i(w_i,w_i)=0$. These observations also show that distinct chosen lines disjoint from $L$ have distinct projections. Otherwise two independent directions on the common projected line avoiding the four $u_i$ would have unique lifts on both.

Any neighbor of $M_i$ other than $L$ projects to a line through $u_i$ and no other $u_j$. Otherwise it would meet $M_j$ at a point counted in $\Delta$, giving a four-cycle. For distinct $i,j$ take neighbors $N_i,N_j$ of this kind. If their projected lines intersect, the intersection avoids the four special directions. Its unique lift would give an edge $N_iN_j$ in $\Delta$, completing a five-cycle with $M_i,L,M_j$. Thus the projected lines are disjoint.

There is at most one totally isotropic line through $u_i$ disjoint from a fixed totally isotropic line through $u_j$ when such a disjoint pair exists. This follows from the two rulings in dimension four. Consequently each $M_i$ has just one neighbor other than $L$. Now $L$ and three of the $M_i$ span at most five vector dimensions and have at most seven incident edges altogether. Interpolation requires at least eight. This rules out degree four.

All degrees in $\Delta$ are now two or three. With $n_2$ degree-two vertices, $2n-e\le6$ and $2e\le3n-n_2$ imply $n+n_2\le12$. Two vertices of degree two cannot be adjacent in $\Delta$, since each has degree at least two in $\Gamma$ and adjacent degree-two vertices there are impossible. There is an edge between degree-three vertices. Otherwise, writing $n_3=n-n_2$, the two degree classes form a bipartition with $3n_3=2n_2$, so $4n_3\le12$. But any degree-three vertex has three distinct other degree-three vertices at distance two, as four-cycles are absent.

Starting with a degree-three pair joined by an edge, take their four other neighbors and then the next neighbors outward. All these vertices are distinct by girth at least six. There are at least $2+4+8-n_2$ vertices, contradicting $n+n_2\le12$.

This concludes the paper argument for $q\le4$ at $d=6$. It would improve the estimate after two extra columns by one. The formal proof of $h\le735$ uses the direct argument at $d=7$ and does not rely on this step.

## What equality at twelve would require

This is a paper calculation. In dimension eight the following alternatives are necessary for $q=12$.

* At least two of the sixty exterior evaluations vanish on all of $H(S)$.
* Deleting two independent exterior evaluations leaves dimension six with five independent remainders.

Here is the estimate behind the alternatives. For any $d$-dimensional mode subspace supported on the exterior $O$, write $\rho_i$ for its restriction rank on $N[i]$, even when the evaluation at $i$ vanishes. Then
```math
 \sum_{i\in O}\rho_i\ \ge\ \frac{7921d}{288+13d/4}.
```
Indeed, let $C=A_{OO}$ and take the orthogonal projector $P$ onto the subspace. Put $a_i=P_{ii}$, $M=\sum_i a_i^2$ and $E=\sum_{ij}C_{ij}P_{ij}^2$ with both edge orientations. The matrix $C$ is 8-regular and has spectrum in $[-4,3]$ on centered vectors, by extending by zero to the whole graph. Thus $a^tCa\le3M+d^2/12$. As $CP=-4P$ on the exterior block, completing the square gives
```math
 0\le\sum_{ij}C_{ij}\big(P_{ij}+(a_i+a_j)/4\big)^2
 \le E-\tfrac{21}8 M+\tfrac1{96}d^2.
```
With $w_i$ row $i$ of $A+\tfrac12 I$, let $B_i=P\mathop{\mathrm{diag}}(w_i-te_i)P$ for $t=13/12$. Apply the [frame identity](outer_test.md#why-the-eighth-dimension-costs-less), subtracting at least $\tfrac{10}9\cdot6 M$ for the fringe. We get
```math
 \sum_{i\in O}\mathop{\mathrm{tr}} B_i=\tfrac{89}{12}d,\qquad
 \sum_{i\in O}\mathop{\mathrm{tr}}(B_i^2)
 \le 2d+\big(\tfrac{49}4-\tfrac{20}3-t+t^2\big)M-2tE
 \le 2d+\tfrac{13}{576}d^2-\tfrac1{72}M.
```
Cauchy's inequality and $\mathop{\mathrm{rank}} B_i\le\rho_i$ prove the estimate for $d>0$, with $d=0$ immediate.

Suppose $q=12$ and at most one exterior evaluation is zero. Every active tangent has dimension at most four by deletion and the dimension-seven bound. Call an active site high if its tangent has dimension four. Its neighborhood restriction rank is at most four. At an inactive exterior site the eight neighboring evaluations sum to zero, so the restriction rank is at most seven. The rank sum is at least 202, forcing at least $202-3\cdot60-4=18$ high sites.

If two high evaluations pair nontrivially under some form, killing the first costs four dimensions. Killing the second now costs at most three, since its column must also vanish at the first evaluation, which lies outside its tangent. Thus the remaining mode dimension is six and the remaining space of forms has dimension at least five, hence exactly five.

Otherwise all high evaluations span a common totally null space $X$ of dimension $r\le3$. Indeed $X$ lies in every tangent at an active evaluation in $X$. Equality with a four-dimensional tangent at all such evaluations would propagate membership along active edges and force $X$ to contain every evaluation. Let $n$ count the active evaluations in $X$ with multiplicities and $c$ the active vertices outside this set adjacent to it. Then $18\le n\le48$. For the upper bound, a nonzero mode $u$ annihilating $X$ needs at least twelve sites since
```math
 4\|u\|_2^2\le |u|^t C |u|\le3\|u\|_2^2+\|u\|_1^2/12 .
```
The union of the open exterior neighborhoods of the $n$ sites has size at least $64n/(16+4n/5)$ by applying Cauchy's inequality to $C$ times their indicator and using the centered norm bound four. Hence $n+c\ge37$ and $c\ge7$, allowing for one inactive site. The first estimate follows by monotonicity and the second by concavity after subtracting $n$.

Apply the rank sum estimate again to the $(8-r)$-dimensional space of modes annihilating $X$. At the $n$ sites the restriction rank is at most $4-r$ since their tangents contain $X$. At the $c$ sites it is at most two since their tangents have dimension at most three and contain an active neighbor in $X$. At the remaining active sites it is at most three. This gives
```math
 \sum_{i\in O}\rho_i'\le184-(r-1)n-c .
```
For $r=1,2,3$ the respective upper bounds are $177,147,129$, below the required $179,155,131$. This proves the alternatives.

The dimension-six argument above addresses the second alternative on paper. The first remains open. In particular every site in the negative sample $F$ is automatically inactive on $H(O\setminus F)$. This calculation does not give a universal ceiling of 734.
