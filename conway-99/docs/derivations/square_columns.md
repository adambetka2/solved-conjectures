# Square columns

[Index and notation](../square_interval.md) · [Current bounds](../../PROOF.md#current-bounds) · [Previous](binary_perimeters.md) · [Next](outer_support.md)

Paper calculations from 30 December 2026. Equation labels refer to the full sequence. Check the linked Lean statements for formal coverage.

## Eight zero columns with no exterior triangle

At **every** root $x$ one can take three axes and one label on a fourth, so that every triangle has a vertex in the closed neighborhood of the resulting eight-set $S$ (including $x$). For this choice the following assertions hold on paper.

* $\dim M_S\ge m-526$ and $\dim Z_S\ge m-541$. Thus $m\ge551$ forces dimensions at least 25 and 10 respectively.
* No nonzero member of $Z_S$ is a combination of at most four triangle rotations. A nonzero member of $M_S$ using at most four rotations must use all four on a cycle at $x$.
* In the system on 84 sites the local dimension becomes 299, so there are 1499 parameters. A kernel of dimension at most nine here would give $m\le550$. The exclusion of short combinations by itself does not give that estimate.

### Choosing the seven labels

There are 140 triangles wholly among the sites at $x$. Each uses six distinct labels. For each such triangle $L$ let $d_L$ count the axes on which both labels are used. Then
```math
 \sum_L d_L\le84.
```
Indeed, a double occurrence on the axis $a,b$ uses an edge of $L$ crossing between the two corresponding strips. These edges form a matching of size twelve, and each edge has only one triangle.

Choose the seven **unselected** labels as three full axes and one extra label uniformly. A triangle using three full axes survives with probability $1/35$. One using two full axes and two further labels on different axes survives with probability $2/(35\cdot8)$, by the two choices of which further label is the extra one. The other triangles cannot survive. Each probability is at most $d_L/105$, so the expected surviving number is at most $84/105<1$. Choose a set with none. Here surviving means that all three sites use only unselected labels. The other seven labels are the selected ones. The exterior consists of the eighteen sites on the unselected labels.

### The dimension count

For $Z_S$ the extra label costs at most 59 more conditions after the three axes. Thus the loss is at most $482+59=541$. To estimate $M_S$, first prescribe $Xe_x=0$. In the skew block $B_{N,N}$ it suffices to kill the rows corresponding to selected labels. This costs at most $78-\binom62=63$, since a skew matrix with zero row sums on the other seven labels is still allowed. More explicitly, the rank of the row reading on any subspace is bounded by its rank on the whole centered skew space. The chosen columns $Y_a$ then belong to $H$ as before, so the remaining cost is at most $3\cdot107+59$. The total is $83+63+321+59=526$.

For $Z_S$ the extra column can also be set to zero directly in (7). Its mate then has 48 parameters supported off their axis. Three whole axes still give a surjective sum map, so the dimension of local data is $3\cdot107+48-70=299$. Equation (7) and the remaining readings apply unchanged.

### Excluding four rotations

Suppose a nonzero combination of at most four distinct rotations with nonzero coefficients has all columns on $S$ zero. No triangle in it contains a vertex $s\in S$. In fact if $h$ of them contain $s$, with $1\le h\le4$, those rotations give a nonzero entry on each of the $4h(7-h)\ge24$ sites in the column at $s$ with exactly one parent on a used axis. Every other rotation can affect at most two of these sites.

Some $s\in S$ has a neighbor on one of the triangles by the choice of $S$. At $s$ the rotations now contribute link differences or zero. A nontrivial dependence needs a full cycle, hence all four rotations are used on a four-cycle. Write the four triangles as
```math
 L_i=\{r_i,u_i,u_{i+1}\},\qquad i\in\mathbb Z/4,
```
where $r_i$ are labels at $s$ and $u_i$ sites. The four $r_i$ are distinct. Opposite triangles are disjoint, so the four intersections $u_i$ and hence the remaining vertices $r_i$ are intrinsic to the set of triangles. If another member of $S$ saw any of these triangles, it too would have to see all four $r_i$, contradicting the common-neighbor bound. Thus $s$ is unique and the $u_i$ lie outside the closed neighborhood of $S$.

If $s\ne x$, all four triangles lie among the sites at $x$. Consecutive $u_i$ cannot have a common label at $x$ because their edge already has its triangle among those sites. Opposite $u_i$ already have two common neighbors on the four-cycle, and cannot have a common label either. This would require eight distinct unselected labels where there are only seven.

It remains to consider $s=x$. Write $f_i=e_{r_i}$ in the label space and $F_1=\sum_i f_i\wedge f_{i+1}\ne0$. Up to a common nonzero scalar the circulation on these four triangles is
```math
 K=\sum_i(e_{u_i}-e_{r_i})\wedge(e_{u_{i+1}}-e_{r_i}).
```
Indeed the oriented differences on a single cycle have just their constant relation. In the block notation of (7), the column of $R$ at $u_i$ is $f_{i-1}+f_i$. It follows that
```math
 K_{N,N}=0,\quad K_{N,O_x}R^t=-F_1,\quad
 R K_{O_x,O_x}R^t=2F_1,
```
where the last expansion uses $\sum_i f_{i-1}\wedge f_{i+1}=0$. Since $K\mathbf1=0$ and $K e_x=0$, expansion of $-7P_F K P_E$ gives
```math
 7(P_F[A,K])_{N,N}=F_1-PF_1-F_1P .
```
Left and right multiplication by the mate permutation $P$ are commuting involutions. The operator on the right has possible eigenvalues $-1,1,3$, hence is invertible. This contradicts the extra vanishing required in $Z_S$. $\square$

## A square and its four triangles

There is a different eight-vertex set on which we can account for **all** combinations of rotations. For a square $Q$ let $S(Q)$ consist of its four corners and the third vertices of the triangles on its four sides.

**Theorem on paper.** Some square $Q$ satisfies
```math
 \boxed{\quad\lambda_{S(Q)}\le317,\qquad
 \dim\mathop{\mathrm{image}}(M_{S(Q)}\to M/R)\ge m-548.\quad}
```
In particular $m\ge551$ forces three independent classes that have representatives vanishing on all eight columns simultaneously. At these eight vertices all corresponding closed neighborhood blocks vanish as well. This result is independent of the projected block condition in the preceding section. The argument works directly from the ordered-triangle readings, without the six-grid exclusion or a numerical cap on grids or prisms.

Choose a uniform ordered triangle $T=(x,y,z)$. Use its wings $U_x,U_y,U_z$ and exterior $O$ as in (1). Choose $a\in U_x$ uniformly, let $q$ be its matched vertex in $U_y$, and let $b,c$ be the mates of $a,q$ within their respective wings. Write $d$ for the third vertex of the edge $aq$. Then
```math
 Q=(x,y,q,a),\qquad S=S(Q)=T\cup\{a,b,q,c,d\}.
```
Put $P_0=1$ if $d\in U_z$, and zero otherwise. The mean of $P_0$ conditional on $T$ is $p_T/12$. The triangle in $U$ containing $a,q,d$ when $P_0=1$ is a prism mate of $T$, and each prism mate supplies one choice.

### Cost of the five extra columns

The eight vertices are distinct. A tip (the third vertex on a side) is adjacent to no other corner, since each edge has only one triangle. Consecutive tips cannot be adjacent by the matching property at the intervening corner. Thus only the two edges between opposite tips may occur in addition to the twelve edges of the four triangles. Let $h$ count these edges, including $zd$ when $P_0=1$.

The total column cost is at most $503-8h$ and the cost **after** $T$ at most $290-8h$. Here are details accounting for possible dependencies. For a set of $s$ vertices write $e,\bar e$ for its numbers of edges and nonedges, $w$ for its number of induced paths on three vertices and $f$ for its number of induced squares. The number of square coordinates touched by the columns is
```math
 84s-12e-\bar e+w-f.
```
This is inclusion-exclusion. Each induced path belongs to just one square. From this count subtract the $s$ column sum equations and the $\bar e$ mixed equations on nonedges within the set. They are independent for $S$. There is an exterior vertex seeing none of $S$, since there are at most $8\cdot14-24=88$ outgoing edges and 91 outsiders. For $i\in S$, the square with diagonal joining $i$ to this vertex meets $S$ only at $i$, and its variable occurs only in that column sum among these equations.

Each $j\in S$ has a private neighbor outside $S$ seeing only $j$ in $S$. Indeed the number of unavailable neighbors is bounded above by
```math
 \deg_S(j)+\sum_{b\in S\setminus\{j\}}(2-A_{jb})=14 ,
```
and there is double counting because $j$ belongs to a triangle in $S$. For a nonedge $ij$ of $S$, take such a private neighbor $v$ of $j$. The square with diagonal $iv$ meets $S$ only at $i$, since $v$ sees only $j$ there and $ij$ is a nonedge. After the sum equations are accounted for, its variable occurs only in the mixed equation at $ij$. This proves independence. Moreover for sums at the five added vertices and for all nonedges in $S$ the private variables can be taken on squares missing $T$. For the latter, use the endpoint outside $T$ as $i$. Thus the subtraction works also on the kernel of the three earlier columns.

For $h=0$ we have $e=12,\bar e=16,w=16,f=1$. The path count is the sum of the binomial coefficients of the degrees taken two at a time, minus three per triangle. Each additional edge increases $w$ by four and adds at least two squares. This gives $503-8h$. The three original columns account for $84\cdot3-12\cdot3-3=213$ of the count including the subtraction, proving the incremental assertion.

### Rotations on triangles in the exterior

There are $32-p_T$ triangles wholly inside $O$. Measure their rotations on $a,b,q,c$ in order. A triangle meeting one of these columns by adjacency gives a link difference there. Use its first such column, so the resulting rank $g_1$ is at least three quarters of the number of triangles seen. To estimate misses it is enough to use $a,b$.

Write $J_0=\mathbb E_T p_T$. At the root $x$, a triangle $L$ wholly among its 84 sites uses $6-d_L$ axes in the notation of the preceding section. There are $1+d_L$ choices for the axis of $T$ avoiding it and $d_L$ choices of the second axis at $x$ still avoiding it. Also
```math
 \sum_L d_L=84-\sum_{T\ni x}p_T .
```
Indeed of the twelve crossings between mate strips, a crossing with third vertex a label is precisely a prism mate at that axis. All other crossings occur in triangles among the sites. Since $d_L\le3$, the expected number of misses at $a,b$ over both choices of axes and the root is at most
```math
 \mathbb E_x\frac{\sum_L d_L(1+d_L)}{7\cdot6}
 \le\frac4{42}(84-7J_0)=8-\frac23 J_0 .
```
Consequently
```math
 \mathbb E g_1\ge18-\tfrac14 J_0 .
 \tag{8}
```

### Rotations from cycles in two wings

For each cycle $C$ of the pairing graph at $x$ avoiding the axis of $T$, form the signed sum of the rotations on its links so that its changes at $x$ are consistent oriented differences. This rotation combination vanishes at $x$ by cancellation and at $y,z$ by support. Its skew circulation $K_C$ is supported on $U_x\cup O$. For a label $a\in U_x$ occurring once, let $p,r\in O$ be the endpoints of its link. Then
```math
 ([A,K_C] e_a)|_{U_z}=\pm(A(e_p-e_r))|_{U_z}.
```
In fact $K_C e_a$ is that signed difference and $K_C A e_a$ vanishes on $U_z$. The two pairs of neighbors of $p,r$ in $U_z$ are disjoint, since their edge already has its triangle. Each pair identifies the site uniquely at the root $z$. Thus for a fixed label these vectors from different cycles are projectively distinct and ternary of squared length four.

If $t$ such cycles are read at that label, they give rank at least $2t/3$ for $t\le4$ by the [plane bound](triangle_columns.md#cost-of-the-longer-cycles). There are at most five links on a label with both endpoints in $O$, and a fifth is possible only when the label belongs to a prism mate of $T$, by the count in (1). At $t=5$ use rank at least three, a loss of $1/3$ relative to $2t/3$.

Let $u_C$ count the axes on which the cycle uses either one label once or both labels once each. For the chosen axis $a,b$, assign a qualifying cycle first to $a$ if present, otherwise to $b$. Those assigned to $b$ have zero reading at $a$. This gives the two rank estimates successively. Do the same at $y$ for $q,c$. The readings at $U_z$ separate these two families, as a circulation supported on $U_y\cup O$ has no contribution between $U_x$ and $U_z$, and conversely. Also none of the rotations on $O$ measured in (8) contribute between wings. Thus the additional rank $g_2$ beyond $g_1$ satisfies
```math
 7\mathbb E g_2
 \ge \mathbb E_x\sum_C\frac{2(7-j_C)}9 u_C-\frac79 J_0 .
 \tag{9}
```
Indeed the excluded axis avoids $C$ in $7-j_C$ ways, and the next axis has six choices. The two roots contribute equally since the matching sends a uniform $a$ to a uniform $q$. Each of the four labels tested belongs to a prism mate with probability $J_0/12$, accounting for the subtracted term.

### Putting the ranks together

We prove
```math
 \mathbb E(\lambda_T-g_2)<46+\frac5{12}J_0 .
 \tag{10}
```
Use $\lambda_T\le\widehat\lambda_T$ and (2) with the separate projections in the simultaneous readings, and (9). Since $\mathbb E_x\sum_C p_C=7J_0$, it suffices to bound the following expression strictly below 175 at each root,
```math
 -7r_x+\sum_C\left(
 21-2j_C-\frac{47}{36}p_C-2[\,C\text{ is a grid}\,]
 +\frac{\ell_C-b_C-a_C}{2}
 -\frac{2(7-j_C)}9 u_C\right).
 \tag{11}
```
In this formula the fraction involving $b_C,a_C$ is set to zero on grids, as in the omitted terms in the simultaneous readings. The additional coefficient $11/36$ of $p_C$ is $5/12-1/9$ after accounting for the prism loss in (9).

Charge $25/12$ for each site, giving $175$ in all. A grid costs $21-4-47/9-2-20/9<25/3$. A nongrid four-cycle costs $31/3-a_C/2$, an excess of $2-a_C/2$. For the other lengths we use the following estimates.

* For five, $p_C=5-j_C$, $u_C=j_C$, $b_C=5$ and $a_C\ge1$. Substitution gives less than $125/12$ for $3\le j_C\le5$.
* For six with three axes and distinct labels, $u_C=3$, giving cost at most $15-8/3<25/2$. If a label repeats, it occurs twice at distance three. Its mate cannot occur, since the four other positions neighbor one of its occurrences. The other four labels are distinct, as observed in the earlier cycle count. Thus the signed sum is supported on just the repeated axis, which must be a pivot. We have $a_C\ge2$, $b_C=5$, $u_C=2$. This gives at most $15-1/2-16/9=25/2+2/9$.
* For six with at least four axes, at most one label repeats. With four axes at least two of them occur once, so the cost is at most $13+1/2-4/3<25/2$. For five or six axes already $21-2j_C+1/2$ suffices.
* For seven, $b_C\ge5$ since four labels supply only six pairs. With three axes one occurs three times. Its cyclic gaps are $2,2,3$ since adjacent labels are on different axes. Each gap of two gives mates as a label cannot repeat at distance two. Thus $p_C\ge2$, and the cost is at most $15+1-2(47/36)<175/12$. With at least four axes the cost is at most 14.
* At eight, $b_C\ge5$ gives at most $15+3/2<200/12$. From nine onwards $27/2+\ell_C/2<25\ell_C/12$ suffices.

Let $v$ be the number of six-cycles incurring the possible $2/9$ excess. The total excess in (11) is at most
```math
 2n-\tfrac12 A_4+\tfrac29v-7r_x\ \le\ n+\tfrac29 v-6r_x
```
by (4). For $r_x=0$ there is neither exception and all costs are strictly below the charge. For ranks one and two use $n\le2,6$ respectively and $v\le14$. For rank three, if six or fewer axes occur in the $n$ rows, then $n\le15$ since they use four sites apiece out of at most sixty. With all seven axes present $n\le14$ by the plane bound. Thus $n+2v/9<18$ by $4n+6v\le84$. At ranks at least four the same length budget gives $n+2v/9\le21<24$. This proves (11), and (10) follows since $147+175=7\cdot46$.

Finally both extra ranks come from the rotation kernel on $T$, so
```math
 \begin{aligned}
 \mathbb E\lambda_S
 &\le \mathbb E(\lambda_T-g_2)+290-8\mathbb E P_0-\mathbb E g_1\\
 &<46+\tfrac5{12}J_0+290-\tfrac23J_0-18+\tfrac14J_0=318 .
 \end{aligned}
```
The prism terms cancel. This proves the claimed integer bound. $\square$
