# Minimum rank

[Index and notation](../square_interval.md) · [Current bounds](../../PROOF.md#current-bounds) · [Previous](triangle_columns.md) · [Next](pair_products.md)

Paper calculations from 30 December 2026. Equation labels refer to the full sequence. Check the linked Lean statements for formal coverage.

## Classification at rank two

**Theorem on paper.** Over $\mathbb C$, the nonzero elements of $M$ with $\mathop{\mathrm{rank}}(P_F X P_E)\le2$ are exactly the nonzero scalar multiples of single triangle rotations. In particular every representative of a nonzero class modulo rotations has block rank at least **three**. The remaining interval up to rank 29 in the real witness test is substantial.

In fact the classification holds in the [larger space](restricted_periods.md#a-test-for-the-lower-bound-at-the-same-triangle)
```math
 \mathcal B=\{X\in D:P_E X P_E=0\}
```
when we ask for ordinary matrix rank at most **four**. Thus every lift in $\mathcal B$ of a nonzero negative block has rank at least five. In $M$ the ordinary rank is twice the mixed block rank. The [earlier calculation](../archive/rank_ceiling.md#the-step-that-fails) gets the minimum from a single square. We give the equality case without any hypothesis on symmetries or grids.

### Two projective coordinates

A nonzero entry gives a square on which $X$ has a nonsingular principal matrix of order four. Hence suppose the rank is four. Write
```math
 X=p s^t+s p^t-r q^t-q r^t,\quad
 Z_x=\begin{pmatrix}p_x&r_x\\q_x&s_x\end{pmatrix}.
```
Indeed any nondegenerate complex symmetric form in dimension four is congruent to the polarization of the determinant. The four functions are independent. They span the image of $X$ and are centered by the [centering argument](restricted_periods.md#a-test-for-the-lower-bound-at-the-same-triangle). We have
```math
 \det Z_x=0,\qquad X_{xy}=\det(Z_x+Z_y).
```
We can arrange that $q,s\in F$. Indeed all matrices $\sum_x e_x' Z_x$ for $e'\in E$ form a linear subspace on which the determinant vanishes by $P_E X P_E=0$. Such a subspace has a common left or right null direction. Fix a rank-one member. Every other nonzero member shares either its column direction or its row direction, since their sum is singular. Two members sharing only different directions with the fixed one would have nonsingular sum. This proves the assertion, including the trivial subspace. By transposing if necessary and applying a change on the left of determinant one, make the bottom row vanish throughout that subspace. Centering now puts both bottom functions in $F$.

For $M$ one can take $p,r\in E$ as well, by factoring the mixed block. Then $`\sum_{y\sim x}Z_y=D_*Z_x`$ with $`D_*=\mathop{\mathrm{diag}}(3,-4)`$. In the proof for $\mathcal B$ only the bottom-row equation is available.

Write $`S=\{x:Z_x\ne0\}`$. Factor the nonzero matrices as $Z_x=t_x a_i b_j^t$ for $x$ in a cell $C_{ij}$. Here $a_i,b_j$ are fixed representatives of the two projective coordinates, with distinct directions within each list, and $t_x\ne0$. Let $a,b$ count the directions in the two lists. Both are at least two. The four independent vertex functions in the entries of $Z$ would otherwise be dependent.

An entry $X_{xy}$ is nonzero exactly for two occupied cells in different rows and different columns. Such vertices are nonadjacent. Their two common neighbors have nonzero mutual entry by the square sign. They must be in the two other corners of the rectangle, one in each, since each is adjacent to both original vertices. In particular **every cell is occupied**. To get a missing cell, start from any point in its row and any point in its column. The sign also gives
```math
 t_x t_y=t_z t_w
```
when $x,y$ and $z,w$ are the two opposite pairs of such a rectangle. This follows by expanding the two determinants.

Within $S$ call edges changing just the column horizontal, those changing just the row vertical, and those within one cell internal. These are all the edges there. Denote the three graphs by $H,V,W$.

**Cell sizes.** There are positive integers $v_i,h_j$ such that
```math
 |C_{ij}|=v_i h_j,\qquad
 |N_H(x)\cap C_{ik}|=h_k,\qquad |N_V(x)\cap C_{\ell j}|=v_\ell
 \qquad(x\in C_{ij},\ k\ne j,\ \ell\ne i).
```
In particular put $v=\sum_i v_i,\ h=\sum_j h_j$. Then $|S|=vh$.

To prove this, a horizontal edge from $x$ to $y$ induces a bijection of their vertical neighbors in any given other row. For each vertical neighbor $z$ of $x$ the rectangle for $z,y$ has $x$ as one common neighbor. Its fourth corner gives the required neighbor of $y$, and the reverse rule inverts this map. The ratio of the two vertical weights $t_z/t_x$ is preserved by this bijection. Interchanging the roles of the coordinates gives the corresponding property for a vertical edge.

Thus the vertical counts are constant on each horizontal component and conversely. Every horizontal component in row $i$ meets every vertical component in column $j$. Indeed each point sees points in every other row vertically and every other column horizontally, by completing rectangles. Choose a point of the first component outside column $j$ and one of the second outside row $i$. Their common neighbor in $C_{ij}$ is in both components.

At a point $x\in C_{ij}$ the number of paths taking a horizontal step to column $k$ followed by a vertical step to row $\ell$ is exactly $|C_{\ell k}|$, by uniqueness of the specified common neighbor for every endpoint. By transport it is the product of the horizontal count to $k$ and vertical count to $\ell$ at $x$. The components just considered can be chosen independently, and both counts are positive. Hence each count is constant on the cell. The horizontal count depends only on $j,k$ by vertical transport, and the vertical one only on $i,\ell$. The product $|C_{\ell k}|$ is independent of $i,j$ for all $i\ne\ell,j\ne k$, proving the formulas.

### Three restrictions on the cells

Two elementary counts and one eigenvalue comparison will be used. For $j\ne k$ and $i\ne\ell$,
```math
 h-h_j-h_k\le2v_i-1,\qquad v-v_i-v_\ell\le2h_j-1. \tag{R1}
```
From a point in $C_{ij}$ there are $h_k(h-h_j-h_k)$ two-step horizontal paths to $C_{ik}$. There are at most $2v_i h_k-h_k$ common neighbors counted over those endpoints because $h_k$ of them are adjacent to the starting point. The vertical proof is identical.

Put $w(x)=\deg_W(x)$. For $x\in C_{ij}$, the paths of length two from $x$ to other points of its own cell give
```math
 \begin{split}
 R_{ij}&=2(v_i h_j-1)-(v-v_i)(v_i-1)-(h-h_j)(h_j-1)\\
 &=\sum_{y\sim_W x}w(y)
   +\sum_{z\sim x,\ z\notin S}\big(|N(z)\cap C_{ij}|-1\big)\ \ge0.
 \end{split}\tag{R2}
```
Indeed their count is $2(v_i h_j-1)-w(x)$. Vertical and horizontal paths give the subtracted products, while internal paths give $\sum_{y\sim_W x}(w(y)-1)$. In particular $R_{ij}=0$ forbids internal edges in the cell.

Let $c_i=(a_i)_2$ be the bottom coordinate of the row direction. At most one $c_i$ is zero. The two-vector
```math
 f_x=c_i t_x b_j\quad(x\in C_{ij}),\qquad f_x=0\quad(x\notin S)
```
satisfies $Af=-4f$. In a row with $c_i\ne0$, projecting off the direction $b_j$ gives a scalar $\lambda_x$ with
```math
 \sum_{y\sim_H x} t_y b_{j(y)}=\lambda_x t_x b_j .
```
The ratio transport across vertical edges gives the formula with the same scalar throughout each vertical component, since such a component meets every row. If $b=2$ then $\lambda_x=0$, since all horizontal neighbors lie in the other column. In that case $h_1,h_2\ge2$ by nonvanishing of the weights. Each column separately supports a nonzero $-4$-eigenvector by applying a linear functional to $f$ that kills the other direction.

### A support bound for the two-column case

A set supporting a nonzero vector of each of $E,F$ has size at least fifteen. It suffices to prove this over $\mathbb R$ by taking real or imaginary parts. For a $-4$-eigenvector let its positive and negative supports have sizes $u,w$ and absolute entries $f,g$. Their coordinate sums agree, say $s>0$. Let $P,Q$ be their two induced adjacency matrices and $C$ the incidence across. Thus
```math
 Cg=4f+Pf,\qquad C^t f=4g+Qg .
```
Taking the sum of the entries of $CC^t f=16f+4Pf+CQg$ and bounding the off-diagonal entries of $CC^t$ by two gives
```math
 16s+4\mathbf1^t Pf\le 4s+\mathbf1^t Qg+2(u-1)s.
```
Here the diagonal contribution on the right is $\mathbf1^t C^t f$. Adding the reversed estimate gives $u+w\ge14$. At equality $P=Q=0$, $u=w=7$ and all distinct pairs in either part have two common neighbors across. Moreover all cross degrees are four. Indeed $CC^t$ and $C^t C$ both have off-diagonal entries two. Multiplying $CC^t C$ in the two orders gives $(d_i-d_j)(C_{ij}-2)=0$ for the degrees at any row and column. The common degree satisfies $d(d-1)=12$ by counting length-two paths. Thus $CC^t$ is $2J$ plus a diagonal matrix with entries at most five. A vector at eigenvalue three supported on those fourteen vertices would give $CC^t y=9y$ on the first part. Consequently $(11-d_i)y_i=2\sum y_j$ where $d_i$ is the cross degree. A nonzero $y$ has constant strict sign, as does $C^t y/3$ on the second part. This contradicts zero total sum.

### When all factors are at least two

Set $p=\min_i v_i,\ q=\min_j h_j$, reusing the letters locally for integers. Assume first that $p,q\ge2$.

If $a\ge3$, (R2) at the two minima gives
```math
 0\ge 2p(p-1)+q(q-1)-2pq+2
    =(q-p)(q-p-1)+(p-1)(p-2)\ge0 .
```
Hence $p=2$, $q=p$ or $p+1$, there are exactly three rows with all $v_i=2$ and two columns with both $h_j=q$, and $R_{ij}=0$ everywhere. In a column the vertical graph is four-regular and supports the $-4$-eigenvector above. On every component it is nonzero somewhere since that component meets every row. It alternates in sign with constant magnitude by summing squared absolute values of the endpoint sums. Each component has size at least fourteen, since the eigenvector restricted to that component alone attains the least adjacency quotient of the full graph when extended by zero. The column has $6q$ vertices. Thus $q=3$ and the column is connected. But then the three horizontal neighbors of a point in a row with $c_i\ne0$ have values equal up to sign, contradicting their zero sum.

If $b\ge3$, interchanging the counts gives two rows with both factors $p=2$ or both $p=3$, and three columns with all factors two. Again $R_{ij}=0$ everywhere. Outside vertices can touch at most one point of each cell by (R2) and only cells in a single row or column, by the rectangle rule. For $p=3$ the 36 vertices each have seven outside neighbors, more than the $63\cdot3$ available incidences. For $p=2$, in each column the two cells have four points apiece and eight edges between them. The pairs across have $2\cdot16-8=24$ common-neighbor occurrences, all outside. A point seeing both cells sees exactly those two vertices of $S$. We have used 72 of the 75 outside points. Yet the 24 vertices require $24\cdot8=192$ incidences, exceeding $2\cdot72+3\cdot3$.

### Counting the contacts of four cells

It remains here to exclude $a=b=2$, $p,q\ge2$. The support has size $n=vh\ge28$ by the two column bounds. Write
```math
 \{v_1,v_2\}=\{p,p+u\},\qquad \{h_1,h_2\}=\{q,q+w\}.
```
The minimum cell in (R2) gives
```math
 (p-1)u+(q-1)w\le p+q-2-(p-q)^2 . \tag{R3}
```
In particular $u+w\le2$, since the right side is at most $2(\min(p,q)-1)$. Also $s=p+q\le10$ by $s^2-s+2\le4pq\le99$, so $|p-q|\le2$. Put
```math
 \alpha=v/2,\quad \gamma=h/2,\quad \delta=u/2,\quad \eta=w/2,\quad z=\alpha+\gamma .
```
Then $|\alpha-\gamma|\le2$. To check the only issue, when $q=p+2$ one has $p\le4$ from $4pq\le99$ and $w=0$ from (R3). The reversed ordering gives the same bound. Thus $n\ge z^2-4$, so $z\le10$ since $z$ is half-integral. We also have $z\ge11/2$ by $28\le n\le z^2$.

Let $\bar R$ be the average of $R_{ij}$ over the vertices of $S$. Averaging (R2) by cell size gives
```math
 \bar R=z-2-(\alpha-\gamma)^2+
 \frac{\alpha+2\gamma-1}{\alpha}\delta^2+
 \frac{2\alpha+\gamma-1}{\gamma}\eta^2+
 \frac{2\delta^2\eta^2}{\alpha\gamma}
 \ \le\ z-2+3(\delta+\eta)^2\ \le z+1 .
```
For instance the average vertical degree is $\alpha-\delta^2/\alpha$, and the average row factor is $\alpha+\delta^2/\alpha$. For the inequality each coefficient of a single square is at most $3+(\alpha-\gamma)^2$ by $2t-1\le t^2$, and $\delta+\eta\le1$.

Write $t$ for the average internal degree and $e$ for the average outside degree. Thus $e\ge14-z-t$. For an outside vertex $y$ put $k_y=|N(y)\cap S|$. Its neighbors lie in at most two cells. Summing (R2), the internal contribution is $\sum_{x\in S}w(x)^2\ge nt^2$, and an outside point contributes at least $k_y^2/2-k_y$. Therefore
```math
 n e^2\le 2(99-n)(e+\bar R-t^2),\qquad \bar R\ge t^2 .
```
In particular $14-z-t\ge4-\sqrt{11}>0$. The function $e^2/(e+\bar R-t^2)$ is increasing for $e>0$, so we may substitute the lower value $14-z-t$. Completing the square in $t$ gives the necessary bound
```math
 n(14.5-z)^2\ \le\ (198-n)(14.25-z+\bar R). \tag{R4}
```
Indeed, writing $L=14-z$, the quadratic to be nonpositive is $(198-n)t^2-2(nL-99+n)t+nL^2-2(99-n)(L+\bar R)$.

For $13/2\le z\le10$ this implies
```math
 (z^2-4)\big((14.5-z)^2+15.25\big)\le198\cdot15.25 .
```
The left side is concave on that interval, since its second derivative is $12z^2-174z+443<0$. Both endpoint values exceed the right side. At $z=11/2$, $\delta+\eta\le1/2$ gives $\bar R\le17/4$, contradicting (R4) with $n\ge28$. At $z=6$ either $\delta+\eta=0$ and $\bar R\le4,\ n\ge32$, or $p+q=5$ and (R3) forces both increments onto the smaller factor, giving $n=36,\ \bar R\le7$. Both contradict (R4). This finishes the four-cell count.

### A factor equal to one

Suppose $p=1$ and $q\ge2$. By (R1) there are just two columns. Within the row with $v_i=1$ the horizontal graph is complete bipartite, so $h_1=h_2=2$ since any two vertices have at most two common neighbors. If there are at least three rows, remove the two smallest row factors in (R1). The rest sum to at most three, so the second smallest is at most three as well. Then $v\le7$, making each column have at most fourteen vertices. Equality would require degree four throughout the column by the [support calculation](#a-support-bound-for-the-two-column-case), but a point of the smallest cell has six vertical neighbors.

There are therefore two rows, with factors $1,P$. Fix a column. The small cell has two points $x,x'$, both adjacent to both points of the small cell in the other column. Hence they have no other common neighbors. Each of the $2P$ vertices in the larger cell belongs to a set $V_x$ or $V_{x'}$ according to its unique vertical neighbor. Inside the large cell each vertex has at most one neighbor in its own set by the matching at its parent, and at most two in the other set by the common-neighbor bound with the other parent.

Take the $-4$-eigenvector on this column. The small row must be active since a graph of maximum degree three cannot support this eigenvector. The values at $x,x'$ are opposite by the horizontal sum, so normalize them to $1,-1$. At a point $u$ of the large cell let the eigenvector value be minus the value at its parent times $d_u$. Then
```math
 d_u=\tfrac14\left(1-\sum_{y\sim u\text{ in its set}}d_y+
                      \sum_{y\sim u\text{ in the other set}}d_y\right).
```
This affine operator is a contraction in the maximum norm with factor at most $3/4$, even over $\mathbb C$. It preserves the real box $[1/8,1/2]^{2P}$, so its unique fixed point is there. An outside neighbor of $x$ cannot see $x'$ and can see at most one point of $V_x$, since it and $x$ are adjacent. The contribution $1$ from $x$ therefore cannot be canceled, as the values on $V_{x'}$ are positive. So $x$ has no outside neighbor. But its two horizontal neighbors are nonadjacent by (R2) and neither can be adjacent to a vertical neighbor. This leaves an edge without a triangle.

Finally let $q=1$. Then $b\ge3$ by the horizontal sum rule for two columns. If $a\ge3$, (R1) gives three row factors all equal to one, and then three column factors all equal to one. Nine vertices cannot support $f$. Thus $a=2$.

Suppose both row factors are at least two. In a column with $h_j=1$ the complete bipartite vertical graph forces both to equal two. A linear functional on the two coordinates of $f$ killing a largest column gives a nonzero eigenvector on at most $4(h-h_{\max})$ vertices. Therefore $h-h_{\max}\ge4$. For ordered factors $1=h_1\le h_2\le\cdots\le h_b$, (R1) gives $h-h_2\le4$. Hence all except the first are equal and $(b-2)h_2=3$.

If there are five columns, all factors are one. In either row the horizontal graph has ten points and twenty edges. The horizontal path count in (R1) is an equality between any two columns. Thus every horizontal edge has its unique triangle inside this row, using horizontal edges alone. This contradicts $3\nmid20$.

Otherwise the column factors are $1,3,3$. Formula (R2) gives no internal edges anywhere. Every vertical component has degree two. On it $f$ is a nonzero eigenvector in the direction of the column with eigenvalue $-4-\lambda_x$, so $d_x=-\lambda_x\ge2$. Scale the three $b_j$ so their sum is zero, absorbing the change into the $t_x$. Then at any vertex $x$, the sum of the $t_y$ over horizontal neighbors in **each** other column is $d_x t_x$ by the unique dependence on the three directions. Take $x$ in the first column and consider its three neighbors in the second. Each such $y$ has $x$ as its only horizontal neighbor in the first, so $t_y=t_x/d_y$. Summing back gives $d_x\le3/2$, a contradiction.

Thus the row factors are $1,P$. Equation (R1) forces $b=3$ and all $h_j=1$. The three points $x_j$ in the small row form a triangle $T$. The horizontal equations imply
```math
 \sum_{j=1}^3 t_{x_j} b_j=(1+\lambda_{x_i})t_{x_i} b_i\quad(1\le i\le3).
```
Since these three directions are distinct the sum is zero. Thus $\lambda=-1$ on $T$ and by transport throughout $S$. The small row is active since the large row alone has maximum degree three, two horizontal neighbors and at most one internal neighbor.

Every vertex $y$ of the large cell in column $j$ has vertical parent $x_j$. Its internal neighbors come from the matching at this parent. By the equation for $f$ after removing the horizontal contribution,
```math
 -3 f_y=f_{x_j}+\sum_{z\sim_W y} f_z .
```
Thus $f_y=-f_{x_j}/4$ on a matched pair and $-f_{x_j}/3$ at an unmatched point. An outside neighbor of $x_j$ could see at most one such point and no other vertex of $S$, by the matching and the rectangle rule. This cannot cancel $f_{x_j}$. Hence $P=12$ and all twelve points are matched.

The ratio $t_y/t_{x_j}$ is now common to all large-cell vertices in all three columns. The three vectors $t_{x_j}b_j$ sum to zero, so their determinants in cyclic order are equal and nonzero. The only possible nonzero entries of $X$ join a point $x_i$ of $T$ to an outside neighbor of a different $x_j$ of $T$. By the determinant formula they are a common nonzero multiple of the cyclic signs, exactly the entries of a multiple of the triangle rotation. Conversely, for a single triangle its skew circulation has rank two, giving mixed block rank at most two after projection, and its rotation has a nonzero entry. This proves the classification. $\square$

### First-order deformations

The 231 projective points in the classification are also isolated to first order. At a block $B_0$ of rank two a necessary condition on a tangent vector $B$ to the locus of rank at most two is
```math
 f^t B e=0\qquad (e\in\ker B_0,\ f\in\ker B_0^t).
```
Indeed choose bases putting $B_0$ in standard rank form and differentiate each minor of order three containing the two pivot rows and columns. For a rotation at $T$ we have $B_0=-7P_F K_T P_E$ so these kernels contain $E_T,F_T$. By the [compression theorem](local_systems.md#compression-of-the-full-space), $X=B+B^t\in M$ satisfying this condition is proportional to the same rotation. This gives zero projective tangent space at each point.

The same isolation holds at the ordinary rank-four points of $\mathcal B$. We record two consequences for lifting because they do not follow from the minimum rank for $M$ alone.

**Support of a lift.** For $X\in\mathcal B$, let $S$ be the set of its nonzero columns. Then
```math
 2\dim\big(\mathop{\mathrm{im}} X\cap F\big)\ \ge\ \mathop{\mathrm{rank}}X .
```
Indeed $X E\subseteq F$, and its dimension equals the rank of $P_E X$ by transposition. Since $X$ is centered the kernel of $P_E$ on the image of $X$ is precisely the intersection on the left. Consequently, unless $X$ is zero or a single rotation, at least **three independent** $-4$-eigenvectors are supported on $S$. This uses the new rank-four exclusion. It does not require the image of $X$ to be invariant under adjacency.

For example, the only members of $\mathcal B$ supported on the closed neighborhood of a triangle $T$ are multiples of its rotation. Indeed a $-4$-eigenvector supported there is determined by its three entries at $T$ because the three wings induce a cubic graph. These entries must sum to zero. To see this, write $b$ for their sum and $s$ for the sum on the wings. Centering gives $b+s=0$ and summing the eigenvector equation over $T$ gives $-4b=2b+s$, forcing $b=0$. Hence the supported space has dimension at most two. A different triangle rotation cannot fit because its support is its whole closed neighborhood, and the only vertices of degree fourteen in the original closed neighborhood are those of $T$.

**Tangent space of the lift.** At a rotation on $T$ the tangent equations for rank at most four force $X$ to vanish as a bilinear form on the kernel of the rotation times itself. This follows by the same differentiation of minors. That kernel contains $E_T\oplus F_T$ since the defining circulation is supported on $T$. The rectangular-block argument in [the compression theorem](local_systems.md#compression-of-the-full-space) uses only this vanishing and the square and support rules to deduce that the principal block outside $T$ is zero. In fact the support is in the closed neighborhood. A diagonal joining $T$ to an exterior vertex has both opposite vertices outside $T$. The preceding paragraph therefore applies. This proves zero projective tangent space also for the larger system.
