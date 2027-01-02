# Pair products

[Index and notation](../square_interval.md) · [Current bounds](../../PROOF.md#current-bounds) · [Previous](minimum_rank.md) · [Next](edge_circulations.md)

Paper calculations from 30 December 2026. Equation labels refer to the full sequence. Check the linked Lean statements for formal coverage.

## The positive pair cut space

The [cut construction](../pair_cuts.md#why-the-difference-is-231) gives a different space $M_*$ of dimension $m-231$, by [`pairCut_dimension`](../../lean/Conway99/PairCutRank.lean). Extend its scalars to $\mathbb C$. As in $M$, its elements are mixed symmetric matrices with zero diagonal and opposite signs on square diagonals. The edge entries are now allowed to be nonzero. We use two conditions from that construction,
```math
 X_{xy}+X_{yz}+X_{zx}=0\quad(xyz\text{ a triangle}),\qquad
 (X(I+2A))_{xy}=0\quad(x\sim y).
```

**Theorem on paper.** Every nonzero $X\in M_*$ has $\mathop{\mathrm{rank}} B\ge3$ for $B=P_F X P_E$. This is a minimum-rank constraint in a space intrinsically of dimension $m-231$. The result for $M$ alone would not give it.

**Proof.** Since $X(I+2A)=7(B-B^t)$, $B$ is symmetric on every edge. If $B$ has rank one, $B=f e^t$ and $f_x e_x=0$ everywhere. On an edge $B_{xy}=B_{yx}$ therefore implies that both entries vanish. This puts $X$ in $M$, ruling out rank one. Suppose henceforth that the rank is two. If the edge entries of $X$ all vanish, the [classification](minimum_rank.md#classification-at-rank-two) gives a rotation. For a single rotation $X=[A,K_T]$, the entries of $XA$ on the edges of $T$ are $`-12(K_T)_{xy}`$ by $A^2=12I-A+2J$. Thus no nonzero multiple is in $`M_*`$.

### The two directions in a row

Use the matrices $Z_x$ and $`D_*`$ from the classification. Put $`J_*=\mathop{\mathrm{diag}}(1,-1)`$, so $`D_*=(-I+7J_*)/2`$. Write $Z_x=t_x a_x b_x^t$ on the support. Edge symmetry of $B$ says
```math
 \big((a_x)_2(a_y)_1+(a_y)_2(a_x)_1\big)\det(b_x,b_y)=0\qquad(x\sim y).
```
Hence either the second projective directions coincide or the first ones are interchanged by $`J_*`$. Define a row to be an **orbit** of first directions under $`J_*`$, and a column to be one second direction as before. Call a row pure if its direction is a coordinate axis. There is at least one nonpure row since some edge has nonzero entry.

There are at least two columns by independence of the four functions in $Z$. There are at least two rows as well. If there were only a single nonpure orbit, its two directions would be independent. At vertices with one fixed first direction and column, the coefficient of that direction in the equation $\sum_{y\sim x}Z_y=D_*Z_x$ gives the adjacency eigenvalue $-1/2$ on the induced graph of those vertices. Indeed a neighbor with the same first direction must have the same column. A rational root of a monic integral polynomial is an integer.

For two vertices in different rows and columns, the entry of $X$ is nonzero and the vertices are nonadjacent. Their common neighbors have nonzero mutual entry by the square sign. Each common neighbor must share the column of one endpoint and belong to the row of the other. The common neighbors have distinct columns, so the two missing corners are uniquely specified. Consequently the [cell counts](minimum_rank.md#two-projective-coordinates) and inequalities (R1), (R2) hold unchanged. The proof of the counts uses only the bijections of neighbors in rectangles, without their weight ratios. Keep the notation $H,V,W$ for horizontal, vertical and internal edges, $a,b$ for the numbers of rows and columns, and $p=\min v_i,\ q=\min h_j$.

Every horizontal edge in a nonpure row has nonzero $X_{xy}$ and joins opposite first directions. Its triangle must have a third point in the support by the triangle sum. It must lie in one of the two columns, having the exact first direction of the point in that column. The triangle sum now says their two matrices are negatives of each other. Thus every such triangle has a **paired edge** within one cell and a **center** in the other cell. An internal edge can be paired in only one triangle.

When $b=2$, applying the eigenvalue equation at a point in one column and projecting onto the other column gives
```math
 \sum_{y\sim_H x} Z_y=0.
```
It follows that $q\ge2$. Each column separately supports both a nonzero $3$-eigenvector and a nonzero $-4$-eigenvector by applying a dual column vector on the right, since the nonpure row meets it. In particular its size is [at least fifteen](minimum_rank.md#a-support-bound-for-the-two-column-case).

### Reducing to two rows and two columns

If $p,q\ge2$ and either $a$ or $b$ is at least three, the [equality argument](minimum_rank.md#when-all-factors-are-at-least-two) using (R2) gives no internal edges anywhere. This contradicts the paired edge in a horizontal triangle of the nonpure row.

If $p=1$ and $q\ge2$, (R1) gives $b=2$. In the smallest row the horizontal graph is complete bipartite, so $h_1=h_2=2$. With three or more rows (R1) gives $v\le7$ as in the classification, too few vertices in each column.

If $q=1$ then $b\ge3$. When $p\ge2$, (R1) gives $a=2$, and the complete bipartite vertical graph in a smallest column gives both row factors equal to two. By (R2) this column has no internal edges. At each point of a nonpure row in this column, all horizontal triangles must be centered at that point. Their contributions therefore cancel. Only the two vertical neighbors contribute to $D_* Z_x$. The other row cannot be pure, as both coordinates of the first factor of $D_* Z_x$ are nonzero. But if both rows are nonpure the vertical graph in this column supports the eigenvalue $-4$ at degree two.

Finally, if $p=q=1$, (R1) implies that there are three columns with all factors one. If $a\ge3$ it also gives three row factors all one, leaving no internal edge. For $a=2$ the smallest row is a horizontal triangle. It must be pure, since the two directions of a nonpure row cannot alternate on a triangle. In the other row all the vertices in a cell share their unique vertical neighbor, so their internal degree is at most one by the neighborhood matching. Each vertex has horizontal degree two. The edges where it is a center occur in pairs, so the number where it is a paired endpoint is even. That number is at most the internal degree, hence zero everywhere. This is impossible in a nonpure row.

### Counting the two directions separately

We now have $a=b=2$, with column factors $q,Q$ where $2\le q\le Q$. Fix any nonpure row of factor $P$. Use representatives $u,J_*u$ for its first directions, and $b_1,b_2$ for the column directions. At an edge $x\sim_H y$ write $Z_x=t_x u b_1^t$, $Z_y=t_y(J_*u)b_2^t$, interchanging $u,J_*u$ if needed. Let a matched pair of vertical neighbors in the other row have matrices $r b_1^t,s b_2^t$. These two are horizontal neighbors, so $s$ is proportional to $J_*r$. The square sign gives
```math
 t_x\det(u,s)=t_y\det(J_*u,r),\qquad
 s=-(t_y/t_x)J_*r,
```
since the last determinant is nonzero. After dividing the first factors at $x,y$ by $t_x,t_y$ respectively and applying $J_*$ on the $y$ side, the two vertical contributions therefore cancel. The horizontal sums are zero.

Let $s_x,d_x$ be the sums of $t_z/t_x$ over internal neighbors $z$ with the same and the other first direction respectively. Adding the two eigenvalue equations after these normalizations and using $2D_*u=-u+7J_*u$ gives
```math
 s_x+s_y=-1,\qquad d_x+d_y=7. \tag{R3}
```
In particular somewhere there is an internal edge with distinct first directions. Taking horizontal neighbors shows that both directions occur in both columns of this row.

Divide this row into two types. One consists of $L$ in column one with direction $u$ and $H'$ in column two with direction $J_*u$. The other reverses the directions. In either type, horizontal degrees $Q,q$ imply $|L|=dq,\ |H'|=dQ$ for a positive rational $d$. For $x\in L$ let $w_s(x)$ count neighbors in $L$, and let $e_x$ count horizontal edges at which $x$ is a paired endpoint. Then
```math
 0\le e_x\le w_s(x),\qquad e_x\ne1,\qquad
 Qw_s(x)=(d-1)Q+e_x. \tag{R4}
```
The first two assertions use uniqueness of triangles and the zero horizontal sum after canceling all pairs centered at $x$. To prove the last assertion count paths from $x$ through $L$ to $H'$. Each nonadjacent endpoint in $H'$ has exactly one common neighbor with $x$ in $L$. Indeed $X$ is nonzero on this pair so the two common neighbors have distinct columns, with their first directions specified by the opposite endpoint. For adjacent endpoints the common neighbor lies in $L$ exactly when $x$ is paired. At vertices in $H'$ use (R4) with $q$ in place of $Q$.

There is some $e_x>0$ in each type because the paired edge in a horizontal triangle has equal first directions. Then $2\le w_s(x)\le d$. If $2<d<3$, (R4) gives $w_s=2$ everywhere and $e_x>0$ everywhere, hence $e_x=2$. All same-direction internal edges are then paired, giving $s_x=-2$ throughout the type, contrary to (R3). At $d=2$, a positive $e_x$ likewise requires $w_s(x)=e_x=2$ and forces $q=2$. Adding the two values of $d$ for the two types gives
```math
 P\ge4,\qquad P\ge6\quad\text{if }q\ge3 .
```

### The size obstruction

Write $p'$ for the factor of the other row, without assuming $p'\le P$. On that row in the first column, (R2) requires
```math
 0\le R=2p'q-2-P(p'-1)-Q(q-1).
```
For $q=3$ this gives $R\le-2$. For $q\ge5$, $(p'+P)(q+Q)\le99$ gives $p'\le3$, whence $R\le3(2q-6)+4-q(q-1)<0$.

For $q=4$ we have
```math
 R=2p'-8-(P-6)(p'-1)-3(Q-4).
```
Hence $p'\ge4$. If $P\ge7$ then $p'\ge7$, exceeding the total size limit. If $Q\ge5$ then $p'\ge6$, also exceeding it. Thus $P=6,\ Q=4,\ p'\le6$. There are $o=99-8(p'+6)$ vertices outside the support, with $1\le o\le19$. In the cell under consideration there are $n=4p'\ge16$ vertices, each having ten horizontal and vertical neighbors in total. Let $w$ be its mean internal degree. Averaging (R2) and applying Cauchy's inequality to the internal degrees and the degrees from the $o$ vertices into this cell gives
```math
 4\ge R\ge w^2+\frac no(4-w)^2-(4-w)
 \ge16-\frac{81o}{4(n+o)}>4.
```

For $q=2$ we have $R=-(P-4)(p'-1)-(Q-2)$. Thus $Q=2$ and $P=4$ or $p'=1$. At $P=4$ the column size bound gives $p'\ge4$. Equation (R2) on the nonpure row gives $12-3p'\le0$, leaving no paired edge there.

It remains that $p'=1$, so this row must be pure. Each column has two points of the pure row. Each point in the nonpure cell sees exactly one of these two points. Of its internal neighbors, at most one sees the same point by the neighborhood matching and at most two see the other by the common-neighbor bound. Hence each nonpure cell has internal degree at most three. Project $Z$ to this column on the right and to the coordinate vanishing on the pure row on the left. The result is a $3$- or $-4$-eigenvector supported precisely on this cell. The latter is impossible by the maximum degree. In the former case the values must agree on every internal edge, by adding the squared absolute differences along the edges and the terms $(3-w(x))|f_x|^2$ for this eigenvector $f$. This holds in both columns. A paired edge gives opposite nonzero values, the last contradiction. $\square$

## The commuting space at rank four

The same rectangle argument has a different conclusion on the other side of the dimension identity. Let $C$ be the [dual square space](../../lean/Conway99/BalancedMargins.lean) over $\mathbb C$. This consists of symmetric matrices $Y$ zero on the diagonal and edges, **equal** on opposite square diagonals, with $AY=YA$. Its dimension is $m+67$. We use ordinary matrix rank here.

**Theorem on paper.** Every nonzero $Y\in C$ has rank at least five. This includes all nonzero periods and all nonzero edge shifts in $C$.

Again a nonzero square forces rank at least four. Suppose equality holds. The matrix commutes with $A$, so its row sums are constant. If they were nonzero the constant vector would be in its image. We do not need to exclude this beforehand.

Represent $Y$ by points $Z_x$ of the four-dimensional space of two-by-two matrices with the symmetric bilinear form
```math
 [U,V]=\det(U+V)-\det U-\det V .
```
Thus $Y_{xy}=[Z_x,Z_y]$ and $\det Z_x=0$. This is possible by quotienting the vertex space by the radical of $Y$. Every nondegenerate symmetric form of dimension four over $\mathbb C$ is equivalent to this form by diagonalization and rescaling. Since $A$ preserves that radical it induces a self-adjoint operator $D$ with
```math
 D Z_x=\sum_{y\sim x}Z_y,\qquad
 \mathop{\mathrm{spec}}(D)\subseteq\{14,3,-4\}.
```
The operator is diagonalizable as its annihilating polynomial has distinct roots. At every occupied point $[D Z_x,Z_x]=0$ by the edge zeros.

Use the cells in the [rank-two proof](minimum_rank.md#two-projective-coordinates). Now the weight equation is $t_x t_y=-t_z t_w$ on opposite corners. The cell sizes and both counts (R1), (R2) still hold. Transport along a vertical edge now **negates** every horizontal weight ratio and likewise in the reverse roles.

Suppose first that both lists have at least three directions. Inequality (R2) excludes $p,q\ge2$ by the preceding calculation. If one minimum is one, (R1) forces three factors all one on the other side, and then the same on the first. Thus $S$ is a single grid. Its adjacency has eigenspaces of eigenvalues $4,1,-2$, by separating constants and zero sums in each of the two coordinates. This is impossible since the vector functions obtained by composing $Z_x$ with a nonzero left eigenvector of $D$ are supported there and have eigenvalue $14,3$ or $-4$.

Suppose next that there are two rows and at least three columns, interchanging the factors if needed. Let $`U_i=\{a_i b^t:b\in\mathbb C^2\}`$ for $i=1,2$. On each $U_i$ the quadratic form $[D Z,Z]$ vanishes on at least three distinct projective points, hence identically. Self-adjointness and polarization show that $D U_i\subseteq U_i^\perp=U_i$. Write $D_i$ for its action there in the $b$ coordinate. The pairing of the two planes is a nonzero multiple of the alternating determinant on the two $b$ coordinates. Hence $D_2$ is the adjoint of $D_1$ for that determinant. In two dimensions this gives
```math
 D_1+D_2=(\lambda+\mu)I
```
for the two eigenvalues of $D_1$, with multiplicity. For example, on a diagonalizing basis the adjoint interchanges the diagonal entries. No two allowed eigenvalues sum to zero.

At each vertex the vertical neighbors contribute zero since their sum is in the other plane. Thus both $v_i\ge2$. There is a vertical edge whose ends have no incident internal edges. When $q=1$ the column with this factor is complete bipartite, forcing $v_1=v_2=2$, and (R2) gives the assertion there. When $q\ge2$ equality in the count for $b\ge3$ in the preceding proof gives the assertion everywhere. On the chosen edge the horizontal contributions alone give $D_i b_j$ after division by the endpoint weight. These are opposite by transport. This contradicts invertibility of $D_1+D_2$.

Finally let $a=b=2$. Suppose both minima are at least two. The four matrices $a_i b_j^t$ are a basis. For every $z\notin S$ the equation $\sum_{x\sim z} Z_x=0$ requires a zero sum of weights separately in each cell. Thus every cell seen contributes at least two neighbors. At most two cells can contribute by the rectangle rule.

Write the two row factors as $p,p+u$ and the two column factors as $q,q+w$. Let $s=p+q$ and
```math
 \varepsilon=2s-16-(p-q)^2 .
```
For $x$ in a smallest cell, the last sum in (R2) is at least the outside degree $14-(p+u)-(q+w)-w(x)$. The internal sum is at least $w(x)$. Thus
```math
 0\le(p-2)u+(q-2)w\le\varepsilon,\qquad
 s^2-96\le(p-q)^2\le2s-16 ,
```
since $4pq\le vh\le99$. In particular $8\le s\le10$ and $\min(p,q)\ge4$. For the latter, if the minimum were at most three we would have $(s-6)^2\le 2s-16$, impossible for $s\ge8$. Also $\varepsilon\le1$. Indeed the bounds at $s=8,10$ give zero and at $s=9$ the difference is odd. It follows that $u=w=0$.

All cells now obey (R2) with the same $R_{ij}$. Subtracting $14-s$ gives the exact equality
```math
 \sum_{y\sim_W x}(w(y)-1)
 +\sum_{z\sim x,\ z\notin S} (|N(z)\cap C_{ij}|-2)=\varepsilon.
```
The summands are nonnegative, so each internal degree is at most $1+\varepsilon$ by considering a neighbor. Each outside vertex has at most $2(2+\varepsilon)$ neighbors in $S$. Counting crossing edges gives
```math
 (13-s-\varepsilon)|S|\le 2(2+\varepsilon)(99-|S|).
```
But $|S|=4pq\ge s^2-2s+16\ge64$. For $\varepsilon=0$ this would give $3\cdot64\le4\cdot35$. For $\varepsilon=1$ we have $s=9$, $|S|\ge79$ and would need $3\cdot79\le6\cdot20$. Both are impossible.

We can therefore take $v_1=1$ after interchanging the two projective coordinates if needed. In the basis $a_i b_j^t$ the operator $D$ has zero entries between opposite cells, since no graph edge goes between them and $D Z_x$ is a sum over neighbors. Its diagonal coefficients on opposite cells agree by self-adjointness. Each such coefficient at $C_{ij}$ equals $\sum_{y\sim_W x}t_y/t_x$ there.

If $q\ge2$, the horizontal complete bipartite graph in the first row forces $h_1=h_2=2$. Equation (R2) gives no internal edges in the row, so all diagonal coefficients of $D$ vanish. In this case $D$ interchanges the spans of the two opposite pairs of cells. Conjugating by the sign on one span negates $D$, which contradicts its spectrum.

Otherwise take $h_1=1$. The cell $C_{11}$ is a singleton so its diagonal coefficient and that of $C_{22}$ vanish. Each vertex of $C_{12}$ sees this singleton. The coefficient of $a_1 b_1^t$ in $D(a_1 b_2^t)$ is therefore the ratio of the singleton weight to the vertex weight. Thus weights on $C_{12}$ are constant. Its internal graph is a matching with possible isolated vertices, since it is in the neighborhood of a single vertex. Its diagonal coefficient is consequently $d=0$ or $1$, and the same holds with the same $d$ on $C_{21}$. In the order of the two opposite pairs,
```math
 D=\begin{pmatrix}0&L\\M&dI\end{pmatrix}.
```
The characteristic polynomial is $\det(z(z-d)I-ML)$. Thus eigenvalues come in pairs summing to $d$, impossible for $14,3,-4$. This proves the theorem. $\square$

## Products on squares

Here is a support classification for individual product tests. It also describes the equations of degree two on the union of their coordinate pieces. Write
```math
 \mathcal V=\{z\in\mathbb C^{99}:z_i z_j=z_u z_v\text{ on every square }iujv\}.
```
Every $X\in M$ satisfies $z^tXz=0$ on this set. Equivalently $(P_F z)^t B(P_E z)=0$ for the mixed block $B$ of $X$.

**Proposition.** Every nonempty proper support of a vector of $\mathcal V$ is a vertex, edge, triangle, square, triangular prism or grid. On such a support identify the induced graph with $K_r\square K_s$ for $1\le r,s\le3$. The entries of $z$ are of the form $\alpha_i\beta_j$ in its rectangular coordinates. Conversely every such product extended by zero belongs to $\mathcal V$.

**Proof.** The support $S$ is convex for graph distance. For a nonadjacent pair in $S$ both common neighbors belong to $S$. This property alone suffices to classify the induced graph.

First $G[S]$ is connected and regular. Across any edge $xy$ the neighbors of $x$ off its triangle are matched to the neighbors of $y$ off it. Membership in $S$ is preserved by this matching, by applying convexity to the two opposite pairs in turn. The two counts on the triangle are identical at $x,y$. This proves regularity, say of degree $d$.

At any vertex in $S$ let $t$ be the number of its neighbors in $S$ paired within that neighborhood by a triangle in $S$. Counting paths of length two from it to its nonneighbors in $S$ gives
```math
 n=|S|=1+\frac{d(d+1)-t}{2}.
```
In particular $t$ is constant and even. An outsider sees a clique in $S$, so at most two points. The outsiders seeing two points correspond bijectively to the $n(d-t)/2$ internal edges of $S$ whose triangle is incomplete. Thus the number seeing just one point is $n(14-2d+t)$. We obtain
```math
 \max(0,2d-14)\le t\le d,\qquad
 \left(1+\frac{d(d+1)-t}{2}\right)
 \left(15-\frac{3d}2+\frac t2\right)\le99. \tag{P3}
```
This eliminates $5\le d\le13$ without a graph search. The left side is concave in $t$, so it suffices to consider the endpoints. At $t=d$ it exceeds $99$ since twice the excess is $(14-d)(d^2-d-12)$. For $5\le d\le7$ at $t=0$ it is at least $120$ by concavity in $d$ on that interval. For $7\le d\le13$ at $t=2d-14$ four times the excess is $(14-d)(d^2-3d-10)$.
Degree fourteen would give the full graph.

For $d=4$ the two endpoints give equality, so $t=0$ or $4$. The first case would be a triangle-free graph on eleven vertices with two common neighbors per nonedge. At a vertex the other six nonneighbors correspond to the pairs of its four neighbors. Two of these six can be adjacent only for disjoint pairs, by triangle-freeness. Each has at most one possible neighbor among the six but needs two. For $t=4$ one has a grid. Indeed each of the two axes at a vertex is a pair, and the other four points are the unique completions across the axes. Their paired edges at each label supply the other row and column edges, exhausting the degree.

For $d=3$ each point lies on one triangle since $t=0$ would give odd order seven with odd degree. The six vertices are two triangles matched across. For $d=2$ the connected graph is a cycle of length three or four by the formula for $n$. The cases $d=1,0$ are immediate. In rectangular coordinates all two-by-two minors of the value matrix vanish, giving the factorization. Conversely every such induced rectangle is convex, since all its nonadjacent pairs already have both common neighbors there. This also proves sufficiency of the products. $\square$

### Full support

The remaining vectors in $\mathcal V$ are constant. To see this, regard the nonzero coordinates as labels in the multiplicative abelian group $\mathbb C^\times$. [`label_order`](../../lean/Conway99/SquareLabels.lean) implies that every ratio has order dividing 120. Indeed in additive notation summing over the twelve squares on an edge makes $(A-11I)f$ constant. Multiplication by $A+12I$ gives the assertion. Normalize one coordinate to one. If the exponent of this group of coordinate values is $N>1$, raising all coordinates to $N/p$ for a prime $p\mid N$ gives a nonconstant solution taking values in the $p$th roots of unity. The cases $3,5$ are excluded by [`cube_labels`](../../lean/Conway99/CubeRigidity.lean) and [`fifth_labels`](../../lean/Conway99/LabelRigidity.lean). The binary case is also in [`sign_labels`](../../lean/Conway99/SignLabels.lean). Here is an independent proof of this case from common neighbors.

Write $\epsilon_i=\pm1$ for the signs, $S=\sum_i\epsilon_i$, and $d_i$ for the number of opposite signs among the neighbors of $i$. Across an edge, neighbors off the triangle match with identical relative signs by the product law. Thus like signs give equal degrees $d_i$. For opposite signs, the value at the singleton sign in their triangle is one higher than at either of the other two. Since the diameter is two, the range of $d_i$ has width one or two for nonconstant signs, and $\epsilon_i(-1)^{d_i}$ is constant.

Put $h_i=14-2d_i$, and let $a_i,b_i$ count neighbors at levels $d_i-1,d_i+1$ respectively. Then $a_i+b_i=d_i$. Evaluating $A^2\epsilon$ at $i$ and multiplying by $\epsilon_i$ gives
```math
 h_i^2+2(b_i-a_i)=12-h_i+2S\epsilon_i.
```
Write $d=7-r$ for the minimum level, $d+w=7-s$ for the maximum. At these levels respectively the formula gives
```math
 S\epsilon_{\min}=2r^2+1,\qquad
 S\epsilon_{\max}=2s^2+2s-13.
```
At $w=2$ this gives $6r=-10$. At $w=1$ it gives $(r-2)(2r+3)=0$. Thus the two levels have opposite degrees five and six, with 54 and 45 vertices respectively.

Let $B$ be the adjacency from the lower to the higher level and $Q$ the adjacency inside the higher one. For a cross pair, the common neighbors inside the higher level number zero on edges and one on nonedges. This uses the singleton rule on triangles and the opposite signs on the other diagonal of a square whose first diagonal has different signs. Therefore
```math
 BQ=J-B,\qquad B^tB=12I-Q-Q^2+2J.
```
Since $Q$ has degree eight and $B$ has row sum five and column sum six these give
```math
 B(B^tB)=12B+2J,\qquad (B^tB)^2=12B^tB+12J .
```
For two higher vertices the number of common lower neighbors is zero or two. Indeed it is zero on edges, and on nonedges the common neighbors have the same sign. Hence $B^tB=6I+2H$ for a simple graph $H$. Substitution gives $H^2=9I+3J$.

The five higher neighbors of any lower vertex form a clique of $H$. An edge in that clique lies in a unique five-clique, because it has just three common neighbors in $H$. Yet its two endpoints have two lower neighbors in common by the definition of $H$. Both lower vertices must therefore see the same five vertices, impossible. This finishes the full-support argument. At a nonzero constant solution the first-order equations reduce to the additive label equations over $\mathbb C$, so the tangent space is just the constant line.

### First derivatives of product tests

For nonzero $z\in\mathcal V$ with proper support, let $L_z$ be the space of $u$ satisfying
```math
 z_i u_j+u_i z_j=z_a u_b+u_a z_b
```
on the two diagonals of every square. The counts in the middle column below concern the linearized equations, so we do not require a smooth point. In the triangle case $c$ counts cycles using the three cross matchings of its wings, with the mate edges within wings omitted. For a square $l$ counts the pairs of opposite sides whose two triangle tips are adjacent. For a prism $g$ is one when it extends to a grid and zero otherwise.

| Support | $\dim L_z$ | Upper bound on $`\dim\{Xz:X\in M\}`$ |
|---|---:|---:|
| Vertex | 15 | 83 |
| Edge | 15 | 83 |
| Triangle | $3+c$ | $95-c$ |
| Square | $3+l$ | $94-l$ |
| Prism | $4+g$ | $93-g$ |
| Grid, nonconstant on it | 5 | 92 |
| Grid, constant on it | 5 | 40 |

Here is the count. Inside the rectangle divide $u_{ij}$ by the nonzero product $z_{ij}$. The resulting matrix is the sum of row and column potentials, of dimension $r+s-1$. An outside vertex without a contact in $S$ must have zero variation, by using its diagonal with any member of $S$. For clique supports, the common tip of an edge is free. At a single contact $x$, transport $u$ divided by $z_x$ unchanged over the matchings between the wings. These are precisely the equations from diagonals between an outside point and an inside point. They give twelve free parameters for an edge and one per cycle for a triangle. At a vertex all fourteen neighbors are free.

For the other supports a single contact $x$ forces zero variation by using a point of $S$ nonadjacent to $x$. Neither common neighbor on this diagonal lies in $S$. A double contact can occur only at the triangle tip of an edge along a factor of size two. To see the remaining equations, label the endpoints of such edges by $(1,j),(2,j)$ and denote the outside tip by $z'_j$. The second common neighbor of $z'_j$ and $(1,k)$ for $k\ne j$ must have nonzero variation if the tip does. The first is $(1,j)$, so the second is outside, adjacent to $(1,k)$, and must itself be a double contact. It can only be $z'_k$. In the square case the other potential tip at $(1,k)$ already has $(1,j)$ as a neighbor, and adjacency to $`z'_j`$ would give their common edge with $(1,j)$ a second triangle. Thus all parallel tips in this direction must be pairwise adjacent, and the equations then make $`u_{z'_j}/\beta_j`$ constant. Such tips give precisely a prism extending a square or a grid extending a prism. No other equations occur, since a pair of outside vertices cannot be opposite a pair in $S$ by convexity. This proves the middle column.

For the final column, differentiating the quadratic identity gives $Xz\perp L_z$. Also $Xz\perp\mathbf1,Az$ by centering and the mixed equation. For a clique the all-ones vector adds a constraint and $Az\in L_z$. For a square or prism, an outsider without contacts and an outsider with just one contact show the two constraints are independent modulo $L_z$. They exist by the counts in (P3). For a nonconstant grid use two outside points with different values at their unique contacts. For a grid indicator $\psi$, $A\psi=3\psi+\mathbf1$, so $X\psi\in F$. On $L_\psi$ the kernel of $P_F$ consists of just the multiples of $\psi$. Indeed $P_F u=0$ implies $Au=3u+(\sum u_i)\mathbf1/9$, and the outside equations force $u$ constant on the grid. This leaves $44-4=40$ dimensions as claimed.

**Scope of the product tests.** For a proper nonempty support the equation $Az=\theta z+c\mathbf1$ on a product vector is possible only for a constant multiple of a grid indicator, with $\theta=3$. For smaller rectangles some outside point sees no contact, forcing $c=0$, and another sees exactly one contact, a contradiction. On a grid the outer equations give the claim. In particular these supports give no further tests of this rank-one kind beyond the grids. For the related global classification in the positive eigenspace see [product forms](../archive/product_forms.md).

The degree-two information does have an exact converse. A symmetric matrix $Z$ with $z^tZz=0$ on all vertex, edge and square products belongs to $D$. Singletons kill its diagonal, edges kill its edge entries and the constant product on each square gives the required sign. In particular the linear span of $(P_F z)(P_E z)^t$ on those three families has dimension $2376-m$. The upper target asks for dimension at least $1826$ and the lower target for dimension at most $1926$. Classifying the individual supports does not by itself count this span.
