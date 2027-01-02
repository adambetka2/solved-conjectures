# Binary perimeters

[Index and notation](../square_interval.md) · [Current bounds](../../PROOF.md#current-bounds) · [Previous](binary_tests.md) · [Next](square_columns.md)

Paper calculations from 30 December 2026. Equation labels refer to the full sequence. Check the linked Lean statements for formal coverage.

## Binary perimeters outside a neighborhood

In the [binary calculation](binary_tests.md#seventy-one-equations-at-a-vertex) there is a large family of automatic solutions. For an arbitrary binary edge weight $w$ put
```math
 (\delta w)(Q)=\sum_{e\in Q}w_e,\qquad \mathcal P=\mathop{\mathrm{im}}\delta .
```
Each edge contributes a cut at one endpoint, so $\mathcal P\subseteq\ker\beta$. Only square coordinates are used here. In particular **no triangle equation** is imposed on $w$. Compare the [surface complex](../archive/surface_cohomology.md), where triangles are also coordinates.

Write $L_x$ for the 1008 squares meeting $N[x]$, and $E_x$ for the 1071 others. Identify vectors on $E_x$ with vectors extended by zero. Define
```math
 c_x^{\rm per}=\dim(\mathcal P\cap\mathbb F_2^{E_x}),\qquad
 \eta_x=\dim\mathop{\mathrm{image}}
   \big(\ker\beta_{*,E_x}\longrightarrow\mathbb F_2^{2079}/\mathcal P\big).
```
**Theorem on paper.** For every vertex,
```math
 \boxed{c_x^{\rm per}\le43,\qquad 2m\le869+\eta_x .} \tag{B6}
```
In particular $m\ge551$ forces $\eta_x\ge233$ at **every** vertex. Reaching $m\ge450$ also requires $\eta_x\ge31$ everywhere. A proof that $\eta_x\le232$ somewhere would give the upper target. No such bound on the quotient is assumed.

### Reducing the edge weights

Suppose $\delta w=0$ on $L_x$. Adding a vertex cut to $w$ changes no perimeter. First clear the edges incident to $x$. At each site $p=ab$ the edges to its two parents now have equal weights by the square through $x$, so clear both by the cut at $p$.

Only the seven mate edges and the 504 site edges remain. We may assume one specified mate weight is zero. Indeed the constant weight one on all edges gives zero perimeter, and adding to it the cut of $N(x)$ gives weight one exactly on the mate edges and the site edges. Prescribing the remaining mate weights therefore costs at most six dimensions. From now on assume they all vanish.

Two kinds of equations follow at a site $p=ab$.
* For $d=\bar a,\bar b$, the unique site edge from $p$ to $K_d$ has zero weight, by the square on the matched pair.
* For any of the other ten labels $d$ outside the two parent axes, $p$ has two neighbors in $K_d$, and the two edges to them have equal weight by the square through $d$.

Regard the twelve site neighbors of $p$ as twelve edges of a simple graph on the fourteen labels, using their parent pairs. The four labels $a,b,\bar a,\bar b$ have degree one and the other ten have degree two. For $a,b$ the unique edges come from the triangles on $pa,pb$. For the other degrees use the two common neighbors of a nonedge, one of which is a label just in the opposite-mate case. Thus this graph consists of paths between the four ends and possibly cycles. The equations say that weights are constant along each path or cycle, and paths ending at $\bar a,\bar b$ are killed.

Apply all these equalities at all sites. They partition the site edges into equivalence classes, some forced to zero. Call the remaining classes free. Each contributes at most one dimension. Of the 504 site edges, 84 are the links of $D_x$, those whose ends have a common parent. Call the remaining 420 edges ordinary for this calculation.

### Classes meeting a link

If a free class contains a link at $p$, its path must join $a$ to $b$. Hence it contains both links at $p$, and by continuation it contains a whole cycle of $D_x$. Let $j$ count free classes containing links. Then $j\le21$, since the cycles have length at least four.

Each such class also uses at least two ordinary edges. In a cycle write $t_i$ for the successive link labels, so the sites are $t_{i-1}t_i$. At this site the two links have neighbors with label pairs $t_{i-2}t_{i-1}$ and $t_i t_{i+1}$. Unless $t_{i-2}=t_{i+1}$, the path between the ends needs at least one further edge, necessarily ordinary. This equality cannot occur at two consecutive positions, since that would repeat a site. It cannot occur at all in length four or five, by the distinctness of consecutive labels and the prohibition on repeated pairs. In length six the positions of equality come in opposite pairs, hence number at most two. In all lengths at least four sites need a further edge. Each such edge is counted at most twice.

There are also at least $2j$ **forced-zero** ordinary edges. Each of at least $4j$ sites on the free cycles has edges to the two opposite strips, possibly the same edge. Neither can be a link since the links there are free. Count one such incidence per site and divide by two. This cost is disjoint from the preceding $2j$.

### Classes consisting only of ordinary edges

Let $H$ have as edges one free class disjoint from the links and as vertices its incident sites. Each neighborhood in $H$, read as a set of label pairs, is a union of cycles. Indeed all weights on paths would meet a link or a forced end. In particular every degree is at least three. No neighbor of $ab$ in $H$ can use either label $a,b$.

Write $n$ for the number of vertices of $H$, and $h$ for the number of different labels used by these sites. Every label used occurs in at least four sites. More precisely, if it occurs at $p$, then for each $q$ adjacent to $p$ in $H$ the cycle at $q$ has one other site with that label. These sites are distinct as $q$ varies, since otherwise two sites would have the label and two such $q$ as common neighbors in the original graph. Thus
```math
 2n\ge4h,\qquad h\ge5,
```
the second bound coming from the two labels of a site and at least three more on a neighborhood cycle.

We show $n\ge13$. If $h=5$, all ten label pairs occur, and each site is joined to all three disjoint pairs. Two sites sharing a label have this label and the remaining disjoint pair as common neighbors. Thus they cannot be adjacent in the original graph and no other site can see both. There are exactly fifteen edges among the ten sites. The 74 outside sites have at most $74+15$ contacts with these ten sites, since only adjacent pairs can share an outside witness and each has just one. But the ten sites have $10(12-3)=90$ contacts to make.

If $n\le12$ there is now only the equality case $h=6,n=12$. Each label occurs four times, so the pairs used are the edges of a complete graph on six labels with a perfect matching removed. Denote the missing pairs by $a,a'$, $b,b'$, $c,c'$. These primes refer to the removed matching, which need not be the original mate matching. All degrees in $H$ are three by the distinct witnesses just proved. At $ab$ the neighbors must therefore be the three edges of a triangle on the four remaining letters. They are $a'b',a'c,b'c$ after naming the last pair. In turn the triangle of neighbors at $a'c$ must contain $ab$ and so must use $a,b,c'$. The same holds at $b'c$. Thus $a'c,b'c$ have common neighbors $ab,ac',bc'$ even before counting their common parent. This contradicts the two-neighbor condition.

Consequently any class of this second kind needs at least $\lceil3\cdot13/2\rceil=20$ ordinary edges. If there are $b$ such classes, the disjoint counts give
```math
 4j+20b\le420,\qquad
 20(j+b)\le420+16\cdot21=756 .
```
Hence $j+b\le37$. Including the six dimensions for mate weights proves $c_x^{\rm per}\le43$. Finally (B2) gives $2m-826\le c_x^{\rm per}+\eta_x$, proving (B6). $\square$

The same argument applies to the [reductions of the rational pairs](commuting_pairs.md#a-binary-test-on-1071-squares). If $m\ge551$, those reductions have dimension at least 91. At least $91-43=48$ independent classes of this more restricted kind remain after quotienting by arbitrary binary perimeters.

### Accounting for the kernel of the perimeter map

Let $h^1$ be the binary dimension of edge weights with zero sums on all triangles and squares, modulo vertex cuts, as in [the surface identity](../../lean/Conway99/SurfaceIdentity.lean). Let $t$ be the dimension of triangle labels such that at every square the sum of the labels on the triangles of the four sides is zero. Then
```math
 c_x^{\rm per}+h^1+t\le44,\qquad
 2m+h^1+t\le870+\eta_x. \tag{B7}
```
In particular $t\ge1$ by constant labels.

Indeed, take edge weights with zero square sums everywhere. The triangle sums of such a weight $w$ give labels in the space of dimension $t$. To check this, regard $w$ as a symmetric matrix supported on edges, and use $D(Z)=AZ+ZA$ over $\mathbb F_2$. The matrix $w+Dw$ has those triangle sums as constant entries on each triangle and is zero on nonedges. Since $A^2=A$ in this field, $D^2=D$, so $D(w+Dw)=0$. Reading at a nonedge gives the required four labels. Conversely assigning to each edge the label of its triangle realizes each such labeling with zero square sums. The kernel of the triangle reading modulo cuts has dimension $h^1$.

The normalization in the proof of (B6) clears a spanning tree and is unique modulo cuts. Before clearing the one constant weight the dimension for local vanishing is at most $7+37=44$. The kernel for global vanishing has dimension $h^1+t$ by the preceding paragraph. Rank and nullity give the first assertion, and (B2) gives the second.

## Binary edge weights at a triangle

Fix a triangle $T$ with wings $U_1,U_2,U_3$, exterior $O$ and $j=p_T$ prism mates. Put $W=T\cup U_1\cup U_2\cup U_3$. Consider binary edge weights with zero triangle sums everywhere and zero square sums on every square meeting $W$, modulo vertex cuts. Let $a_T$ denote the dimension of this space in this section. We claim
```math
 \boxed{h^1\le a_T\le14,\qquad j<12\ \Longrightarrow\ a_T\le12.} \tag{B8}
```
In particular $h^1\le12$. If every triangle had twelve prism mates then [the pairing count](triangle_columns.md#pairing-cycles-and-prisms) would count every position on every cycle at every root. The link labels would satisfy $t_{i+2}=\bar t_i$ and have period four. Each cycle would have to be a grid cycle, since no site repeats. This contradicts [the grid packing argument](triangle_columns.md#excluding-six-grids-everywhere).

The difference $a_T-h^1$ bounds the contribution of edge weights with zero triangle sums to the square-coordinate space supported on squares wholly in $O$. In fact it is exactly the dimension of their exterior perimeter images under the stated local vanishing. This is separate from the 43 in (B6), where all edge weights were allowed and only one closed neighborhood was removed.

### Three values at each exterior point

Use a vertex cut to clear the edges on $T$ and from $T$ to its wings. This is possible by the triangle sum on $T$ and the single contact of each wing vertex with $T$. The remaining edges inside $W$ are automatically zero, by the triangles on the internal mates and the squares on the matchings across wings.

For $p\in O$ the two edges from $p$ into $U_i$ have the same weight $b_i(p)$ by the square through vertex $i$ of $T$. A cut at $p$ adds one to all three $b_i(p)$. Record the three differences
```math
 d_{ij}(p)=b_i(p)+b_j(p)\qquad(1\le i<j\le3).
```

These differences determine the class. If they vanish, clear all the $b_i(p)$ by cuts. Suppose that a nonzero weight remains on the edges inside $O$, and let $P$ be its incident vertices. Each active edge $pq$ has its third triangle vertex in $O$ by the zero triangle sum. Now each of the six neighbors $u$ of $q$ in the wings is nonadjacent to $p$, since $pq$ has its triangle inside $O$. The other common neighbor $r$ of $p,u$ must be in $O$ and $pr$ must be active, by the square $p,q,u,r$. Different $u$ give different $r$, since $q,r$ already have $p$ as a common neighbor. Hence every vertex in $P$ has at least seven active neighbors.

Every active edge belongs to an exterior triangle. Thus each vertex in $P$ lies on at least four such triangles. The [exterior count](outer_support.md#the-full-neighborhood-of-a-triangle) gives $4|P|\le3(32-j)\le96$. On the other hand a set of $s$ vertices has average induced degree at most $3+11s/99$, by subtracting the constant part of its indicator and using the upper adjacency eigenvalue three on centered vectors. So $|P|\ge36$. This contradiction proves determination.

### Comparing the differences

For a fixed pair $i,j$, each exterior point $p$ gives four pairs $a,b$ with $a\in U_i$, $b\in U_j$, both adjacent to $p$. If $a,b$ are adjacent, the triangle forces $d_{ij}(p)=0$. Otherwise let $q$ be their other common neighbor. The square with diagonals $ab,pq$ forces $d_{ij}(p)=0$ for $q\in W$ and $d_{ij}(p)=d_{ij}(q)$ for $q\in O$. This partitions $O$ into classes, some forced to zero.

Each free class has at least six points. Read its points as distinct pairs of labels in $U_i$. At an endpoint $a$ of a pair the two choices of $b$ require two other pairs incident at $a$ in the same class. They are distinct since otherwise $p,q$ would have at least three common neighbors. Thus the simple graph of pairs has minimum degree at least three on its used vertices, requiring at least six edges. There are at most ten free classes, and at most nine if $p_T<12$, since then some cross edge between these two wings completes a triangle outside the wings. Indeed in this case at least one exterior point is forced to zero by an adjacent contact pair.

After setting the first difference to zero the other two must agree, by the pointwise sum relation. Apply the class argument to their common value using **both** comparisons. At a letter of the wing shared by these two comparisons there are now four distinct further pairs, two from each comparison. Again equality of two witnesses would give three common neighbors. The minimum degree at the used letters is at least five, so each free class needs at least fifteen points. This allows four classes, or at most three if $p_T<12$. The two successive readings cost at most $10+4$ or $9+3$, proving (B8). $\square$

The [formal identity](../../lean/Conway99/SurfaceIdentity.lean) $m_2+h^1=253+h^2$ concerns the binary dimension $m_2$. In particular (B8) puts it in $241+h^2\le m_2\le253+h^2$. The comparison with the rational dimension is $m\le m_2$. A lower estimate for $m_2$ alone does not give a lower estimate for $m$.
