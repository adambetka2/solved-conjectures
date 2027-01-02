# Triangle columns

[Index and notation](../square_interval.md) · [Current bounds](../../PROOF.md#current-bounds) · [Previous](column_rank.md) · [Next](minimum_rank.md)

Paper calculations from 30 December 2026. Equation labels refer to the full sequence. Check the linked Lean statements for formal coverage.

## Three zero columns at once

**Theorem on paper.** Some triangle $T$ satisfies $\lambda_T\le52$. In particular, if $Q_T$ denotes the image of $M_T$ in $M/R$, then
```math
 \boxed{m\le283+\dim Q_T,\qquad \dim Q_T\ge6.}
```
The second inequality uses the [existing lower bound](../../lean/Conway99/EdgeNine.lean). If $m\ge551$, for this triangle **every** complement of $R_T$ in $M_T$ contains a nonzero **real** matrix with $\mathop{\mathrm{rank}} B\le29$, by the [parity calculation](#when-the-witness-can-be-real) below. Over $\mathbb C$ one can impose three further polynomial equations through zero since $52+(51-29)(41-29)+3=319$. The triangle may be chosen before the complement.

We prove the stronger bound $\widehat\lambda_T=213-\mathop{\mathrm{codim}}\nolimits_R R_T\le52$, hence $\mathop{\mathrm{codim}}\nolimits_R R_T\ge161$. Since $\lambda_T\le\widehat\lambda_T$, this gives the assertion and also the [lower-bound test](restricted_periods.md#a-test-for-the-lower-bound-at-the-same-triangle).

The proof starts with the [triangle column count](../archive/triangle_columns.md) and the [pairing cycles](../archive/column_cycles.md). It uses the cycle sums at all three vertices, the behavior of grids and a restriction on linear dependencies between signed cycles. No prior upper bound on the number of grids is needed.

### Pairing cycles and prisms

Fix a root $x$. Call its neighbors labels, their matched pairs axes, and its 84 nonneighbors sites. Each site has as parents two labels on different axes. This is a bijection from sites to unordered nonmate pairs. On the cycle graph $D_x$ of sites above, write the label on a link for the common parent completing the link to a triangle. A site is the pair of consecutive link labels on either side of it. Consecutive labels are on different axes and no unordered consecutive pair repeats.

Give opposite labels on axis $a$ the vectors $\pm e_a\in\mathbb Q^7$. On a cycle $C$ let $s_C$ be the sum of its link vectors, $j_C$ the number of axes used and $p_C$ the number of positions where the preceding and following labels are mates. Let $c_x$ be the cycle count and $r_x$ the dimension of the span of the $s_C$. For a triangle $T$ through $x$, let $c_{x|T}$ count cycles avoiding its axis. Write $p_T$ for the number of other triangles forming a prism with $T$, and $g_T$ for the number of grids containing $T$.

A position counted by $p_C$ gives a prism. The root and the two mates form one face, and the intervening link with its label forms the other. Conversely a prism on a triangle through $x$ specifies that position by its matching. Thus $\sum_{T\ni x}p_T=\sum_C p_C$. A grid through $x$ gives a four-cycle on two axes and conversely. Let $g_x$ count these cycles. Each such grid uses two triangles at $x$, so $\sum_{T\ni x}g_T=2g_x$.

### Counting the longer links by comparing three matchings

There is a direct lower bound for the number of links outside four-cycles. For any triangle $T$ at least $12-p_T$ of the 36 vertices in its wings have the following property. At such a vertex $a$ the edge of $T$ opposite its unique neighbor in $T$ is a link of $D_a$ on a cycle of length greater than four.

To prove this, identify the three wings $U_1,U_2,U_3$ with one twelve-element set by the matchings from $U_1$. Call the internal mate involutions $h,f,g$ in this order. Let the matching $U_2\to U_3$ be the permutation $p$, with $p_T$ fixed points. Write $d$ for Hamming distance on permutations.

If the indicated link at $a\in U_1$ belongs to a four-cycle, the other link at each endpoint goes to the internal mate of its neighbor in the corresponding wing. Hence $pf(a)=g(a)$ is necessary. For $a\in U_2$ one needs $h(a)=gp(a)$, and for $a\in U_3$ one needs $h(a)=fp^{-1}(a)$. Thus the number of longer links in these three tests is at least
```math
 d(p,gf)+d(p,gh)+d(p,hf)\ \ge\ d(p,I)=12-p_T .
```
The inequality uses $(hf)(gf)^{-1}(gh)=I$, bi-invariance of $d$ and the triangle inequality. Every link at each root occurs exactly once over all $T$ and their wings. Consequently
```math
 \sum_x\sum_{C\subset D_x:\,\ell_C>4}\ell_C\ \ge\ \sum_T(12-p_T).
```
Here and below the inner sum ranges over whole cycle components.

In particular it is impossible that all pairing cycles at all roots have length four. Otherwise $p=gf=gh=hf$ at every triangle, giving $p=I$ and $h=f=g$. Every pair of matched indices then completes the triangle to a grid, giving six grids at every triangle. This contradicts the [packing argument](#excluding-six-grids-everywhere), independently of any hypothesis on the column costs.

### A short-cycle restriction

A four-cycle has four distinct labels, since a repetition at distance two would repeat a site. It uses either two or four axes. We include the incidence argument excluding three, the special case of the [nine-vertex obstruction](../../lean/Conway99/NineMoments.lean) needed here.

With three axes, the root, labels and sites induce a grid missing one edge $ab$, with $a,b$ the unmatched labels. There are no additional edges. In particular a chord of the site cycle would give a link a second triangle. The only possible common neighbors outside the nine-set $H$ are required by seven pairs inside $H$. Indeed in the full grid all common neighbors are accounted for. Removing $ab$ loses the common neighbor $a$ for the three pairs consisting of $b$ and another neighbor of $a$, likewise loses $b$ for three pairs, and the pair $ab$ itself now needs a second common neighbor. Thus exactly seven pairs of contacts of outsiders with $H$ are required, counting multiplicity.

There are 92 edges from $H$ to 90 outsiders. Each outsider with $d>0$ contacts uses at least $d-1$ of the seven pairs, so at most five outsiders have no contact. Put $v=(A-3I)\mathbf1_H-\mathbf1$. Then $Av=-4v$. The negative set consists of $a,b$ and the outsiders with no contact, all with value $-1$. Its size is at most seven. No entry can be at least two by the equation $Av=-4v$. Consequently the seven pairs are used by seven distinct positive outsiders, each with at least four neighbors in the negative set. These require at least $7\binom42=42$ pairs of negative neighbors. At most $2\binom72=42$ are available, and one occurrence of the pair $ab$ is already used by the root, where $v=0$. This is impossible.

### The rotation missed by separate readings

For an ordered triangle $(x,y,z)$ the rank on $M$ is at most $83+71+59=213$ by reading the columns in order. With the preceding columns zero the sites available number $84,72,60$ and the sum always vanishes. We claim the rank on $R$ is at least
```math
 (84-c_x+r_x)+(60-c_{y|T})+(48+p_T-c_{z|T})+g_T .
 \tag{1}
```

For the first column the link differences have rank $84-c_x$. Modulo them one reads the cycle sums. A rotation on a triangle through $x$ contributes $\pm(A+I)(e_a-e_b)$ for the two other labels $a,b$. Hence the remaining cycle rows are $2s_C$ with consistent choices of orientations, of rank $r_x$.

For $w\in T$ write $U_w$ for its twelve neighbors off $T$ and $O$ for the sixty sites with no neighbor on $T$. Two distinct wings $U_w$ are joined by a perfect matching, by applying the common-neighbor rule to a label and another root. For $y$ use the links with labels in $U_y$ and both sites in $U_z\cup O$. Each label has five such links. Its local pair through $y$ and the pair containing its neighbor in $U_x$ are unavailable. For $z$ use labels in $U_z$ with both sites in $O$. Each gives four links and one more if its two neighbors in the other wings form a local pair. Those exceptions are exactly the $p_T$ prism mates. These rotations fix all earlier columns. Both link graphs are unions of paths and cycles, and their cycles are exactly the full cycles avoiding the axis of $T$. Indeed a site has the two incident link labels as parents, so avoiding both excluded labels is equivalent to retaining the whole cycle. This proves the first three terms of (1).

For the last term take one grid through $T$, with positions $(i,j)$ indexed modulo three and $T$ the row $(0,0),(0,1),(0,2)$ in the chosen order. Let the skew weights on increasing steps along rows and columns be $h_i,v_j$ respectively. For different rows and different columns the rotation has entry
```math
 X_{(i,j),(k,l)}=(v_l-v_j)\epsilon(k-i)+(h_k-h_i)\epsilon(l-j),
 \qquad \epsilon(1)=1,\quad \epsilon(2)=-1.
```
This follows by summing the two paths around the square in $AK-KA$. Take $v_0=h_0=0$, $v_1=-v_2=1$ and $h_1=-h_2=-1$. The first column vanishes, including off the grid because the skew weight misses $x$. But the entry from $y=(0,1)$ to $(1,2)$ is $-3$. No selected second-step link touches this site. Its parents at $y$ are $z$ and $(1,1)$, and the link for the latter goes to $(1,0)\in U_x$. The third-step links fix the whole second column.

These entries distinguish the grids. Distinct grids through $T$ intersect only in $T$, since an additional vertex and its neighbor on $T$ would specify the two grid axes there. Each outside vertex has exactly one neighbor on a grid, because all common-neighbor slots within a grid are filled and there are 90 outgoing edges. The indicated site of one grid sees only $z$ in the other grid, where the edge $yz$ has weight zero. Thus every other grid rotation constructed here contributes zero at this entry. This proves (1).

### Averaging the rank

Use uniform ordered triangles and uniform roots. From (1),
```math
 \widehat\lambda_T\le21+c_x+c_{y|T}+c_{z|T}-r_x-p_T-g_T .
```
A cycle using $j_C$ axes survives $7-j_C$ choices of the excluded axis. Hence
```math
 7\mathbb E_T\widehat\lambda_T
 \le147+\mathbb E_x\left[\sum_C(21-2j_C-p_C)-2g_x-7r_x\right].
 \tag{2}
```

### Simultaneous readings

At each root $y$ choose $r_y$ pivot axes, meaning that the corresponding columns of the matrix with rows $s_C$ are a basis of its column space. For each cycle $C$ at $y$, let $a_C$ be the number of links whose labels belong to a pivot axis, counting occurrences. Put $b_C$ equal to the number of distinct labels on the cycle. In the next two sums omit grid cycles and set
```math
 A_y'=\sum_C a_C,\qquad H_y'=\sum_C(\ell_C-b_C).
```
Here $\ell_C$ is the length. Restriction to the pivot axes is injective on the row space, by the definition of a column basis. In particular every nonzero $s_C$ has $a_C\ge1$.

Fix $(x,y,z)$ as in (1). For each nongrid cycle at $x$ which uses the axis of $T$, orient its links consistently around the cycle. Give each corresponding triangle rotation a sign so that the changes in the first column are the oriented link differences. Their sum fixes that column. Read the resulting changes by the cycle sums at **both** $y$ and $z$.

These changes supply additional rank beyond (1). To see this, after fixing the first column the second- and third-step link rotations have zero cycle sums at both remaining roots. Their triangles miss $T$, so each such column is a link difference or zero. The $g_T$ grid combinations used in (1) are distinguished by entries inside those grids. Each nongrid cycle combination vanishes at those particular entries. Indeed only rotations on sides of the corresponding grid square can contribute, and all its sides have triangles in the grid. The four grid triangles missing $x$ are the four links of its grid cycle, disjoint from the chosen nongrid cycle. Therefore the grid coefficients in any dependence vanish first, and the two cycle-sum measurements give a further lower bound on rank.

To count that rank, start with one slot per occurrence of $y$ or $z$ among these links. A slot labeled $y$ gives, up to sign, the column of the cycle-sum matrix at $y$ for a triangle through $y$ other than $T$, times two. It has zero cycle sums at $z$. The roles reverse for slots labeled $z$. The other links contribute zero to both readings. Let $P_{x,T}$ count the slots corresponding to pivot axes at their respective roots. If the slot coefficients were free, their image would have dimension at least $P_{x,T}$ because no link triangle repeats for a given root. In fact a single parameter operates all slots from one cycle, each with a nonzero sign. This restriction costs at most the number of slots minus the number of cycles used. If we project to the $y$ reading alone it costs at most the number of occurrences of $y$ minus the number of cycles containing $y$, and likewise at $z$. The joint rank is at least the average of these last two projected ranks.

Sum over the seven choices of $T$ at fixed $x$. Each nongrid cycle contributes total cost $\ell_C-b_C$ in the two separate counts before averaging. Also
```math
 \sum_x\sum_{T\ni x}P_{x,T}=\sum_y A_y' .
```
Indeed a slot for $y$ represents a triangle $L$ through $y$ distinct from $T$, selected when $L$ is a pivot at $y$. For fixed $y,L$ there are twelve choices of $x$ adjacent to $y$ off $L$, giving one slot each. It is omitted precisely when $T$ and $L$ belong to a grid. The same number of occurrences counts the two labels of $L$ on nongrid cycles at $y$. There are twelve links on those labels, and each grid through $L$ removes two, one for each choice of $x$ on the other line at $y$.

Thus we can subtract, **after averaging over roots**, $(A_x'-H_x')/2$ inside the bracket in (2). Only the average of the two separate projections was used.

### Cost of the longer cycles

After this subtraction a nongrid cycle costs
```math
 21-2j_C-p_C-\tfrac12 a_C+\tfrac12(\ell_C-b_C).
```
Every cycle of length at least five costs at most $5\ell_C/2$.

* At length five the labels are distinct and $s_C\ne0$ by odd length, so $a_C\ge1$. Each of the $5-j_C$ matched pairs has a unique intervening position on the shorter arc. The cost is at most $16-j_C-1/2\le25/2$.
* At length six with three axes, a repeated label must be at distance three. Two such repetitions would repeat a consecutive pair. If there is a repetition the signed sum is nonzero, because the two other axes need at least one label each and zero sum would require exactly one of each sign on every axis. Thus $b_C=6$ or $b_C=5$ with $a_C\ge1$. Either way the cost is at most 15. For four or more axes already $b_C\ge j_C\ge4$ suffices.
* For length at least seven, $b_C\ge j_C\ge3$ gives at most $27/2+\ell_C/2\le5\ell_C/2$. Two axes supply only four sites.

At one root abbreviate $g=g_x$, $r=r_x$. Let $n$ count the four-cycles on four axes and $A_4$ be their total $a_C$. A grid costs 11 and a nongrid four-cycle costs $13-a_C/2$. Charging $5/2$ for each of the 84 sites gives
```math
 7\mathbb E_T\widehat\lambda_T\ \le\ 147+\mathbb E_x D(x),\qquad
 D(x)=210+g+3n-7r-\tfrac12 A_4 .
 \tag{3}
```

The $n$ signed sums are distinct. Equal sums would specify the same four signed labels and two cycles using four of the same six pairs each, hence a repeated site. The projections to the pivot axes are therefore distinct and nonzero. At most $2r$ have just one nonzero entry. Also each nonpivot axis has only twelve links. Consequently
```math
 A_4\ge 2n-2r,\qquad A_4\ge 4n-12(7-r).
 \tag{4}
```
In a line there are at most two of the signed sums, since all have squared length four. In a plane there are at most six. Choose two coordinates projecting the plane injectively. Among the eight nonzero pairs in $`\{0,\pm1\}^2`$ all four directions cannot occur. Otherwise the lifts of $(1,0),(0,1)$ and their sum and difference would all have squared length four, violating the parallelogram identity.

In case of equality in the plane bound the support of the plane has **six** coordinates. If both diagonal directions occurred together with a coordinate direction, the lift of the latter would be the midpoint of two different vectors of the same norm, impossible. Thus, up to changing a sign, the lifts are $\pm u,\pm v,\pm(u+v)$. Each overlap of the supports of $u$ and $v$ must cancel in $u+v$, since the entries are ternary. All three weights are four, so there are two overlaps and the union has size six.

### Missing grids at a root

We use the [cell identity of Zhang, section 1](https://github.com/mxym/math/blob/f3c75aaec08c6c1f43c3d064af69a3bad85809c6/research/conway-99/unpublished-neighbor-sieve/grid-bound-12.md#1-cell-identities). Here is a derivation. For a pair of axes $e$, let $H_e$ consist of the root, the four labels and the four sites formed by taking one label on each axis. Put
```math
 w_e=(A-3I)\mathbf1_{H_e}-\mathbf1.
```
This vector vanishes exactly for a grid. One direction is the one-contact property. For the converse a site has to see two other sites of its cell. On each of its axes it has exactly one site neighbor with the same parent and one with the opposite parent. This follows by counting common neighbors with the parent and with its mate. A neighbor differing on both axes would fill both opposite slots, leaving no possible second neighbor in the cell. So both single flips must occur, giving the grid.

For the triangle $L$ through $x$ on axis $a$,
```math
 \sum_{e\ni a}\mathbf1_{H_e}=(A+4I)\mathbf1_L,\qquad
 \sum_{e\ni a} w_e=0
```
by counting entries and using $(A-3I)(A+4I)=2J$. The graph on seven axes whose edges are the missing grids thus has no vertex of degree one and no component that is an odd cycle. On such a cycle the nonzero vectors would have to alternate in sign.

### What six grids on one triangle would force

Assume towards a contradiction that $\widehat\lambda_T\ge53$ at **every** triangle. Each triangle has at most six grids since their two labels at a given vertex off that triangle are disjoint. Suppose $T$ has six, and order its vertices $(x,y,z)$. In each $D_w$ for $w\in T$ the six grid cycles use every occurrence of the axis of $T$, and all the sites outside $O$. The remaining $c_w-6$ cycles on sixty sites have link differences of rank $60-(c_w-6)$. The corresponding triangles meet only the wing at $w$ and $O$. Thus they affect only column $w$ among the three columns, and only on $O$.

In the notation of the grid formula above keep the four weights $h_1,h_2,v_1,v_2$ in each grid and set $h_0=v_0=0$, omitting the line through $x$ in all six grids. These four variables are detected independently in the entries between $T$ and that grid off $T$. Indeed vanishing for fixed $k=1,2$ and $l=j+1$ gives
```math
 \epsilon(k)(v_{j+1}-v_j)+h_k=0.
```
Summing over $j$ forces $h_k=0$, then all $v_j=0$. The inner entries have no contribution from another grid with $h_0=0$. This gives 24 more independent readings. All rotations used so far miss $x$, so we can also use the $r_x$ cycle sums there. Consequently
```math
 \mathop{\mathrm{rank}}(R\to\text{columns on }T)
 \ge222-\sum_{w\in T}c_w+r_x,\qquad
 \widehat\lambda_T\le\sum_{w\in T}c_w-9-r_x .
```
Since $c_w\le21$, the hypothesis implies $c_x-r_x\ge20$ for **any** of the three choices of $x$.

If $c_x=21$, all cycles have length four and $r_x\le1$, so $n\le2$. Any nongrid four-cycle requires four distinct missing axis pairs. There are only $21-g=n$ such pairs, so $n=0$. If $c_x=20$ then $r_x=0$. All lengths are even, all four-cycles are grids, and the total length excess over four is four. Thus $g=18$ or $19$. Two or three missing edges are impossible by the preceding cell identity, since a simple graph with three edges and no degree one can only have a triangle as its nontrivial part. Hence every vertex on a triangle in six grids has $g_x=21$.

At such a vertex every incident triangle lies in six grids. Connectedness would therefore make **every** triangle lie in six grids.

### Excluding six grids everywhere

For completeness the following uses the [common prism mate argument of Zhang](https://github.com/mxym/math/blob/7a7086ac3dbfb4f92fcd3bbe2629403b1f627694/research/conway-99/rook-array-exclusion/triangle-pair-packing.md#the-39-vertices-and-the-15-subsets). Only its direct packing argument is needed. There is no use of the separate exclusion of a nine-triangle array.

Call two triangles partners if they are parallel lines of one grid. A pair of partners specifies its grid, since the third line is given by the third vertices on the three connecting edges. Two different grids containing a line meet exactly in that line. Hence two partners of a triangle coming from different grids are disjoint and anticomplete, by the rule of one contact with a grid from outside.

Two anticomplete triangles $A,B$ have at most three common partners. Their 36-element sets of outside neighbors intersect in 18 vertices, two distinct witnesses for each cross pair. Let $Z$ be the 39 vertices outside $A,B$ seeing neither. For each common partner $C_i$, write $E_i,F_i$ for the third parallel lines in the grids on $A,C_i$ and $B,C_i$. Then $E_i,F_i$ are anticomplete. Of their 18 common neighbors, exactly the three in $C_i$ see $A$ or $B$, by one contact with a grid. The remaining 15 form $S_i\subseteq Z$.

For $i\ne j$, $E_i$ avoids $B$ and $C_j$. Indeed $E_i$ avoids $B$ by the grid on $A,C_i$ and the common contacts of $B$ with $C_i$. The two partners $E_i,C_j$ of $A$ come from different grids, since $C_j$ sees $B$. Therefore $E_i$ sees $F_j$ in a perfect matching, by applying the grid rule on $B,C_j,F_j$ and its counterpart on $A,C_i,E_i$. A point in $S_i\cap S_j$ sees both faces of that prism, so it must be one of the three third vertices on the matching edges. The other cross pairs already have both common neighbors internally. Thus four common partners would use at least $4\cdot15-6\cdot3=42$ vertices of $Z$, impossible.

For a fixed triangle $A$, each of its twelve partners would have ten partners in grids other than its grid with $A$. This gives 120 paths of length two from $A$ to anticomplete triangles. There are only $32-p_A$ such triangles, by the [outside count](outer_support.md#the-full-neighborhood-of-a-triangle) below, and at most three paths to each by the packing argument. This is impossible.

Thus under the standing assumption $\widehat\lambda_T\ge53$ no triangle lies in six grids. At every root the graph of missing grids has minimum degree at least two. Seven edges would force a union of cycles on seven vertices, including an odd cycle. Hence
```math
 g_x\le13\quad\text{for every }x.
 \tag{5}
```

### Finishing the dimension estimate

We now choose the pivot axes at each root so that $D(x)\le223$. They may be chosen independently since the slot count holds for any fixed choices. From (4),
```math
 D(x)\le\min(210+g+2n-6r,\ 252+g+n-13r).
```
For $r=0,1,2$ use respectively $n\le0,2,6$ and (5). For $r\ge4$ use $g+n\le21$ in the second bound. For $r=3$ the first suffices if $n\le10$.

Suppose then $r=3$ and $n\ge11$. These $n$ rows already span a three-dimensional space by the plane bound. If they use at most six axes, each occurring axis appears at most ten times among them. Every use consumes two sites involving it and another occurring axis. All pivots must occur, so $A_4\ge4n-30$. The missing axis has at least two incident missing grids, accounting for eight sites in neither kind of four-cycle. Thus $g+n\le19$ and $D(x)\le204+g+n\le223$.

If all seven axes occur, put $m_i$ equal to the number of these rows using axis $i$. The rows missing $i$ lie in a plane. Thus $n-m_i\le6$ and $\sum m_i=4n$, so $3n\le42$. We rule out equality geometrically. At $n=14$ each axis is missing from six rows. Two proportional coordinate functionals on the row space would give six rows in a plane supported on at most five axes, contrary to the equality case of the plane bound. We therefore have seven distinct points in the real projective plane of coordinate functionals. Each row specifies a line containing exactly its three missing axes. At most two rows give the same line since their norms are fixed, so at least seven lines occur. Their triples use disjoint sets of pairs, hence account for all $\binom72=21$ pairs.

This contradicts the existence of an ordinary line through exactly two of seven noncollinear real points. To see it, choose an affine chart containing all the points, then minimize the positive distance from a point to a spanned line. If that line contains at least three points, two lie on the same closed ray from the perpendicular foot. The distance from the nearer one to the line joining the farther one to the off-line point is strictly smaller, by comparing the two base-height expressions for area. This proves $n\le13$.

For $11\le n\le13$ we need $189+g+3n-A_4/2\le223$. Recall that $g+n=20$ is impossible since it would leave four sites for cycles of length at least five. When $g+n=21$, each $m_i$ is even, since a grid using axis $i$ consumes two of its twelve links.

* For $n=13$ every $m_i\ge7$ and their sum is 52. They cannot all be even. Thus $g\le6$. Take a pivot with $m_i\ge8$ and extend to a basis. This gives $A_4\ge22$.
* For $n=12$ every $m_i\ge6$. If $g\le7$, $A_4\ge18$ suffices. Otherwise $g=9$ and all $m_i$ are even. If one is at least ten, include it to obtain $A_4\ge22$. Otherwise three axes occur eight times and the other four occur six times. Two of the three high axes must be independent. If all three were proportional, the same eight cycles would use all three with fixed relative signs. Each such cycle uses two consecutive pairs among those three labels, yet there are only $2\binom32=6$ possible signed pairs and no pair repeats. Choosing two independent high axes gives $A_4\ge22$.
* For $n=11$ use (4) if $g\le9$. Otherwise $g=10$ and evenness gives $m_i\ge6$, hence $A_4\ge18$.

This proves the bound on $D(x)$ in every case. Equation (3) now gives
```math
 7\mathbb E_T\widehat\lambda_T\le147+223=370<7\cdot53.
```
This contradicts the standing assumption and proves the triangle theorem. $\square$

## When the witness can be real

The rank test [above](column_rank.md#small-rank-after-prescribing-columns) uses complex matrices. Here a parity argument gives real witnesses, allowing positive definite inner products on both sides. For background on parity of determinantal degrees see [Friedland and Krattenthaler](https://arxiv.org/abs/math/0508498). We use a product of projective spaces so that the vectors in a kernel can be prescribed to lie in different subspaces.

**Lemma.** Let $V$ be a real linear space of maps $\mathbb R^n\to\mathbb R^a$. Fix $k$ distinct integers $0\le d_i<n$ and put
```math
 h=ak+\binom k2-\sum_i d_i .
```
Suppose $h\ge0$, $\dim V>h$, and the matrix
```math
 \left(\binom a{d_i-j}\right)_{1\le i\le k,\ 0\le j<k}
```
is invertible modulo two, with out-of-range coefficients zero. For arbitrary real subspaces $L_i\subseteq\mathbb R^n$ of dimensions $d_i+1$, some nonzero member of $V$ kills mutually orthogonal nonzero vectors $v_i\in L_i$. Its rank is at most $n-k$.

**Proof.** Pass to a subspace of dimension $h+1$. The equations $B v_i=0$ and $v_i^t v_j=0$ for $i<j$ form a square system on $\mathbb P^h\times\prod_i\mathbb P(L_i)$. For a generic perturbation of these equations preserving the multidegrees, the complex root count is the coefficient of $t^h\prod z_i^{d_i}$ in
```math
 \prod_i(t+z_i)^a\prod_{i<j}(z_i+z_j)
```
by [Malajovich, *Nonlinear Equations*, Theorem 1.5](https://library.impa.br/cbm/28CBM/28CBM_14.pdf#page=26). Modulo two the second product is the Vandermonde determinant. The coefficient is the stated binomial determinant. Generic real coefficients are dense since a proper algebraic exceptional locus has empty real interior. Thus arbitrarily small real perturbations have an odd number of complex solutions. Conjugation gives a real one. By compactness of the product of real projective spaces a subsequence tends to a solution of the original equations. Positive definiteness makes the orthogonal vectors independent. $\square$

Use $B^t:F_S\to E_S$ for a chosen real complement after setting columns in $S$ to zero. The following table gives three applications. Each extra equation in this table is linear and homogeneous.

| Hypothesis | Set $S$ | $n,a$ | Values $d_i$ | $h$ | Real rank at most | Extra equations |
|---|---|---|---|---:|---:|---:|
| $m\ge450$ | Every triangle | $41,51$ | $33,\ldots,40$ | 144 | 33 | 5 |
| $m\ge551$ | Every adjacent pair | $42,52$ | $30,\ldots,41$ | 264 | 30 | 9 |
| $m\ge551$ | A triangle with $\lambda_T\le52$ | $41,51$ | $28,29,30,32,\ldots,40$ | 267 | 29 | 0 |

For the first line the elementary three-column bound is $\lambda_T\le(83-63)+(71-45)+(59-36)=69$ at every triangle. Indeed the third link graph has at least 48 edges and incidence rank at least 36. Thus $450-231-69=150$. The other two dimension floors are $551-231-46=274$ and $551-231-52=268$.

To check the determinants work over $\mathbb F_2$ with $f(z)=\sum_{j=0}^{k-1}b_jz^j$. The equations for a kernel vector are zero coefficients in the listed positions of $(1+z)^a f(z)$. Use $(1+z)^{2^s}=1+z^{2^s}$.

* In the first line only $z^{32}(1+z)^3 f(z)$ can contribute. Vanishing means $(1+z)^3 f(z)=a_0+a_9z^9+a_{10}z^{10}$. Substitute $z=1+w$ modulo $w^3$. The linear and quadratic terms force $a_9=a_{10}=0$ and then $a_0=0$.
* For $a=52$ the possible exponents in the required range of differences are $20,32,36$. Rows 30 and 31 give $b_{10}=b_{11}=0$, and rows 32 through 41 are triangular in $b_0,\ldots,b_9$.
* In the last line the exponents are $17,18,19,32,33,34,35$. Rows 28 to 30 are triangular on the last three coefficients, and rows 32 to 40 are triangular on the first nine.

In particular the [triangle theorem](#three-zero-columns-at-once) supplies the last line unconditionally if $m\ge551$. One can prescribe the position of part of the kernel. For example, take $L_1\subset L_2\subset L_3\subset F_T$ of dimensions $29,30,31$. The kernel of $B^t$ meets them in dimensions at least $1,2,3$ respectively. For any $x\in T$ one can take $L_2$ to be the subspace of $F$ vanishing on $N[x]$. It has dimension 30 since the projections of the fourteen neighbors are independent (their Gram matrix is positive definite by the matching property) and $P_F e_x$ is a linear combination of them. The subspaces used in this argument can also be chosen independently without nesting.
