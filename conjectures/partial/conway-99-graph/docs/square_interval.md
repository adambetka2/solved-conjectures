# The square dimension

## Question on 30 December 2026

[Conway's Problem 2](https://oeis.org/A248380/a248380.pdf#page=1) is the existence question in the [locked statement](../lean/Conway99/MathlibStatement.lean). [Brouwer's table](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html) lists the parameter set as undecided. This note asks, for **every** finite simple graph with parameters $(99,14,1,2)$, including a graph with trivial automorphism group, whether
$$
450\le m\le550,\qquad
m=\dim_{\mathbb Q}\{X\in D:AX+XA+X=0\}.
$$
Here $A$ is adjacency, and $D$ consists of symmetric matrices supported on distinct nonadjacent pairs with opposite entries on the two diagonals of each square. This is [`squareSpace`](../lean/Conway99/ShiftTrace.lean) in the repository notation. The [lower estimate](../lean/Conway99/EdgeNine.lean) and [upper estimate](../lean/Conway99/RunTotal.lean) at the start of this analysis give $289\le m\le723$. The [balanced space](balanced_dimension.md) has dimension $b$ and uses different equations. The proposed interval for $m$ would still leave existence open. Contradictory bounds on the same dimension would answer the question negatively.

The question is which linear dependencies can be constructed and which can be excluded directly from the incidence geometry. The work here is on paper. Following Adam's direction of 30 December, this project has stopped using trace and moment estimates on either bound.


**Status.** The interval remains open. The [triangle theorem](#three-zero-columns-at-once) gives one triangle $T$ at which prescribing three zero columns costs at most 52 dimensions modulo rotations. It yields the following tests for the same $T$.

| Assumption | Consequence on paper |
|---|---|
| The existing $m\ge289$ | At least six independent classes have representatives with these columns zero. |
| $m\ge450$ | At least 167 independent classes have such representatives. |
| $m\ge551$ | At least 268 independent classes have such representatives. On any linear choice of these representatives, some nonzero [real member](#when-the-witness-can-be-real) has mixed block rank at most 29. |

At **every root**, [the 1008 squares that meet its closed neighborhood](#testing-only-at-the-boundary) give at least 808 independent equations even on a restricted space of forms. The full rank target is $1529$ to $1629$. A [comparison with commuting matrices](#comparing-the-two-spaces-on-the-same-columns) gives $2m\le1011+w_x$. Here $w_x$ counts independent pairs agreeing on the neighborhood columns. A choice of one diagonal on each of the 1071 exterior squares determines the pair from its difference. If $m\ge551$, at least 91 pairs are required at every root.

Separately, $m\le449$ requires at least 13 independent negative blocks missed by the [tests on any seven neighbors](#how-the-tests-bear-on-the-two-bounds).

The [binary test](#seventy-one-equations-at-a-vertex) gives $2m+r_x\le1897$ for the rank $r_x$ of all parity equations on the 1071 exterior variables. Rank 796 at one root would suffice. If $m\ge551$, at least 276 independent binary solutions survive at every root. [At most 43](#binary-perimeters-outside-a-neighborhood) come from adding edge weights around each square, leaving at least 233 independent classes. One can separately force [22 zero vertex columns](#a-square-and-three-of-its-tips) on a nonzero binary solution. A lift to rational matrices is not asserted.

The [equations on small sets](#binary-equations-on-a-triangle) have ranks 71 at a vertex, 131 at the two ends of an edge and between 172 and 180 at a triangle. The last estimate uses [a bound for a space of binary functions on triples](#a-bound-for-the-binary-triple-assignments). These ranks cannot be added without controlling their overlap.

The [compression to 84 sites](#compression-onto-the-84-sites) restricts the mixed block to eigenvectors vanishing on the root and its neighbors. Its kernel has dimension at most 309. The [neighbor tests](#tests-using-the-neighbors-of-one-vertex) give at least 592 independent square equations on two smaller families via a [restriction on signed triples of axes](#why-the-negative-kernel-needs-all-seven-axes). If $m\ge551$, at least 18 compressed classes modulo rotations and [at least 219 classes of positive forms](#how-the-tests-bear-on-the-two-bounds) admitting a local correction are required.

**A three-unit interval from a restriction of periods.** The [symmetric construction](#removing-columns-of-periods) gives $298+q-k\le m\le301+q-k$ for **any** two triangles sharing a vertex. Here $q$ counts period classes with a choice of representative vanishing on those five columns, in the enlarged space defined there. It remains to estimate $q$. The loss estimate holds separately for each pair of triangles.

**Allowing edge entries.** The [edge circulation construction](#removing-columns-by-edge-circulations) identifies the same quotient with one in which every class has a representative vanishing on any given triangle. For every two triangles through one vertex, at most eight dimensions are lost. Thus $m\ge551$ forces at least 312 independent classes on each such five-set. A [real representative](#consequences-for-real-representatives) can then be chosen with mixed block rank at most 26. The zero columns apply to the extended representative. Requiring all edge entries to vanish again could change them.

**The first possible rank.** For $X\ne0$ in the square space the block $P_F X P_E$ has rank at least two. The [classification at equality](#classification-at-rank-two) below gives exactly the 231 lines of single triangle rotations, even over $\mathbb C$. Thus the real witness in the last row has rank between three and 29. The classification does not exclude that range.

For the [lower-bound test](#a-test-for-the-lower-bound-at-the-same-triangle), impose just $P_E X P_E=0$ on the signed square matrices. Let $\nu_T$ be the dimension of their remaining negative blocks $P_F X P_F$ when both $X$ and that block vanish on the chosen three columns. Then $m\ge453-\nu_T$. Failure of the lower target would require at least four independent such blocks. Their exclusion is open.

There is also a [vanishing result for several triangles](#vanishing-on-several-triangles-through-a-vertex). At $m\ge551$, for any vertex of the selected triangle we can add two more triangles through that vertex. At least fourteen independent classes survive simultaneous vanishing on all seven vertices and on a projected neighborhood block. At $m\ge450$ the analogous count with one more triangle is at least seventeen.

The [completed square theorem](#a-square-and-its-four-triangles) gives one square whose four side triangles together cost at most 317 dimensions modulo rotations. It reduces $m\le550$ to an upper bound of **two** on the dimension of classes admitting eight vanishing columns at the selected square. The [eight-column count at a root](#eight-zero-columns-with-no-exterior-triangle) concerns another set and excludes only short combinations of rotations.

For any triangle let $a$ be the rank of reading the 36 neighbor columns and $c$ the number of components on those 36 vertices. The [column support theorem](#matrices-supported-outside-a-triangle) gives $a\le m\le a+16+3c\le a+34$ on paper, with an error at most 19 for a connected neighborhood. The [uniform bound in Lean](../lean/Conway99/OuterGram.lean) is 45. It would suffice to show $450\le a\le534-3c$ at one triangle. These bounds on $a$ are open.

A [test on 39 vertices](#testing-the-equations-on-39-vertices) starts with 2079 independent signed square variables. Impose $LX=0$ on the columns at a triangle and its 36 neighbors, then 153 scalar equations and $c-1\le5$ additional columns chosen as in (O2). If $h$ is the resulting nullity, then $h-15\le m\le h$ on paper. In particular $465\le h\le550$ would suffice. These bounds on $h$ remain open. A [shorter test](#a-smaller-set-of-scalar-checks) keeps 62 of the 153 scalar checks and has error at most 98. A [structural restriction](#low-ranks-on-the-positive-eigenspace) used here says that a nonzero symmetric form of rank at most three supported outside the triangle neighborhood, zero on the diagonal and edges and with image in $E$, requires at least three pairwise anticomplete prisms with the same three tips. On the lower side $m\le449$ would force at least $134+g$ independent [negative blocks with five-column lifts](#five-zero-columns-of-the-lift), where $g$ counts grids.

The [neighborhood calculation](#the-full-neighborhood-of-a-triangle) identifies a separate obstruction on sixty vertices. It remains to exclude such representatives at the selected triangle or establish the stated comparison of neighborhood ranks. Other sections study [solutions supported near a set](#shortening-on-a-set-of-vertices), [linear families of solutions](#families-indexed-by-vertices), and [how many periods grids can supply](#what-grids-can-supply).

## Linear algebra used throughout

Write $M$ for the square space. The adjacency relation is $A^2=12I-A+2J$ with $J$ the all-ones matrix. In addition to constants the vertex space has eigenspaces $E,F$ at $3,-4$, of dimensions $54,44$. Their projections are
$$
 P_E=(4I+A-2J/11)/7,\qquad P_F=(3I-A+J/9)/7.
$$
The mixed equation $AX+XA+X=0$ on symmetric matrices holds exactly when $X=B+B^t$ with $B=P_F X P_E$. This follows by restriction to the eigenblocks. Such matrices kill constants. For any set $S$, write $E_S,F_S$ for vectors in the respective eigenspaces vanishing on $S$. We work over the rationals unless another field is specified.

The neighborhoods are matchings of seven edges. Thus the 693 edges lie in 231 triangles and every nonedge determines its unique square. A triangle rotation is $[A,K]=AK-KA$ for a skew matrix with unit cyclic weights on that triangle and zero elsewhere. Its row sums vanish. The quadratic relation makes the commutator mixed, and the skew weights cancel at edges, on the diagonal and in the sum of the two opposite entries. These 231 matrices are [independent](../lean/Conway99/SquareSplit.lean). Write $R$ for their span.

## Small rank after prescribing columns

Write $M$ for the square space and $R$ for the independent [triangle rotations](../lean/Conway99/SquareSplit.lean), of dimension 231. Extend scalars to $\mathbb C$. For $X\in M$ write $B=P_F X P_E:E\to F$, so $X=B+B^t$. All ranks here are ranks of $B$. For $S$ a set of vertices put
$$
 M_S=\{X\in M:X e_i=0\text{ for }i\in S\},\quad
 R_S=R\cap M_S,\quad
 \lambda_S=\operatorname{codim}_M M_S-\operatorname{codim}_R R_S.
$$
This $\lambda_S$ is the number of independent conditions on the class modulo rotations. We require that **some representative** has the prescribed zero columns.

**Proposition.** Suppose the projections of $S$ into each eigenspace are independent. Put $s'=|S|$, $r\le44-s'$, and
$$
 C=(54-s'-r)(44-s'-r).
$$
For any linear complement $U$ of $R_S$ in $M_S$, if $m>231+\lambda_S+C+t$, some nonzero member of $U$ has rank at most $r$ and satisfies any $t$ prescribed polynomial equations on $U$ vanishing at zero.

**Proof.** Each zero column entails both $B P_E e_i=0$ and $B^t P_F e_i=0$, since the two summands belong to disjoint eigenspaces. Thus $B$ lies in a rectangle of size $(44-s')\times(54-s')$. The rank locus there has codimension $C$. Apply the [determinantal dimension inequality](../lean/Conway99/RankSection.lean) to $U$ of dimension $m-231-\lambda_S$, extending the polynomials by a linear retraction to $U$. The intersection through zero has dimension at least $m-231-\lambda_S-C-t>0$. No nonzero point of $U$ lies in $R$. $\square$

**Corollary.** If $m\ge551$, for **each** vertex $i$ there is $X\notin R$ with $X e_i=0$ and $\operatorname{rank} B\le30$. One may require the representative to lie in any chosen complement as above. For each adjacent pair $i,j$ the same conclusion holds with **both** columns zero and nine extra polynomial equations.

**Proof.** The projections are independent even on a triangle, by the principal matrices of $(4I+A-2J/11)/7$ and $(3I-A+J/9)/7$. For one column the [cycle argument](column_cycles.md) gives $\lambda_{\{i\}}\le83-63=20$. Briefly, there are 84 sites and their sum is zero. At each site the two common neighbors with $i$ give two links to other sites by completing a triangle with that neighbor. The links form a simple 2-regular graph with no triangles, since a link has its unique triangle vertex outside the sites. Rotating these triangles gives the edge differences on this graph, with rank at least $84-84/4=63$.

If the first column vanishes, the matrix vanishes on the whole closed neighborhood squared by the opposite-diagonal rule. The next adjacent vertex has only 72 available sites and their sum is zero. Each of its twelve neighbors outside the first closed neighborhood has at least ten neighbors paired among the available sites. Indeed the pair containing the second root and at most one more pair are lost from its local matching. These links preserve the first zero column. A simple graph of paths and cycles of length at least four has incidence rank at least three quarters of its number of edges. Hence the second rotation rank is at least $(3/4)(12\cdot10/2)=45$, giving $\lambda_{\{i,j\}}\le20+71-45=46$. The two tests are
$$
 20+23\cdot13=319,\qquad 46+22\cdot12+9=319.
 \qquad\square
$$

These witnesses are outside $R$. Orthogonal projection to the primitive space could change their rank and the prescribed columns. The [primitive rank test](rank_ceiling.md) gives a different witness of rank at most 31 without fixed columns. Neither argument excludes the matrices it forces.

## Three zero columns at once

**Theorem on paper.** Some triangle $T$ satisfies $\lambda_T\le52$. In particular, if $Q_T$ denotes the image of $M_T$ in $M/R$, then
$$
 \boxed{m\le283+\dim Q_T,\qquad \dim Q_T\ge6.}
$$
The second inequality uses the [existing lower bound](../lean/Conway99/EdgeNine.lean). If $m\ge551$, for this triangle **every** complement of $R_T$ in $M_T$ contains a nonzero **real** matrix with $\operatorname{rank} B\le29$, by the [parity calculation](#when-the-witness-can-be-real) below. Over $\mathbb C$ one can impose three further polynomial equations through zero since $52+(51-29)(41-29)+3=319$. The triangle may be chosen before the complement.

We prove the stronger bound $\widehat\lambda_T=213-\operatorname{codim}_R R_T\le52$, hence $\operatorname{codim}_R R_T\ge161$. Since $\lambda_T\le\widehat\lambda_T$, this gives the assertion and also the [lower-bound test](#a-test-for-the-lower-bound-at-the-same-triangle).

The proof starts with the [triangle column count](triangle_columns.md) and the [pairing cycles](column_cycles.md). It uses the cycle sums at all three vertices, the behavior of grids and a restriction on linear dependencies between signed cycles. No prior upper bound on the number of grids is needed.

### Pairing cycles and prisms

Fix a root $x$. Call its neighbors labels, their matched pairs axes, and its 84 nonneighbors sites. Each site has as parents two labels on different axes. This is a bijection from sites to unordered nonmate pairs. On the cycle graph $D_x$ of sites above, write the label on a link for the common parent completing the link to a triangle. A site is the pair of consecutive link labels on either side of it. Consecutive labels are on different axes and no unordered consecutive pair repeats.

Give opposite labels on axis $a$ the vectors $\pm e_a\in\mathbb Q^7$. On a cycle $C$ let $s_C$ be the sum of its link vectors, $j_C$ the number of axes used and $p_C$ the number of positions where the preceding and following labels are mates. Let $c_x$ be the cycle count and $r_x$ the dimension of the span of the $s_C$. For a triangle $T$ through $x$, let $c_{x|T}$ count cycles avoiding its axis. Write $p_T$ for the number of other triangles forming a prism with $T$, and $g_T$ for the number of grids containing $T$.

A position counted by $p_C$ gives a prism. The root and the two mates form one face, and the intervening link with its label forms the other. Conversely a prism on a triangle through $x$ specifies that position by its matching. Thus $\sum_{T\ni x}p_T=\sum_C p_C$. A grid through $x$ gives a four-cycle on two axes and conversely. Let $g_x$ count these cycles. Each such grid uses two triangles at $x$, so $\sum_{T\ni x}g_T=2g_x$.

### Counting the longer links by comparing three matchings

There is a direct lower bound for the number of links outside four-cycles. For any triangle $T$ at least $12-p_T$ of the 36 vertices in its wings have the following property. At such a vertex $a$ the edge of $T$ opposite its unique neighbor in $T$ is a link of $D_a$ on a cycle of length greater than four.

To prove this, identify the three wings $U_1,U_2,U_3$ with one twelve-element set by the matchings from $U_1$. Call the internal mate involutions $h,f,g$ in this order. Let the matching $U_2\to U_3$ be the permutation $p$, with $p_T$ fixed points. Write $d$ for Hamming distance on permutations.

If the indicated link at $a\in U_1$ belongs to a four-cycle, the other link at each endpoint goes to the internal mate of its neighbor in the corresponding wing. Hence $pf(a)=g(a)$ is necessary. For $a\in U_2$ one needs $h(a)=gp(a)$, and for $a\in U_3$ one needs $h(a)=fp^{-1}(a)$. Thus the number of longer links in these three tests is at least
$$
 d(p,gf)+d(p,gh)+d(p,hf)\ \ge\ d(p,I)=12-p_T .
$$
The inequality uses $(hf)(gf)^{-1}(gh)=I$, bi-invariance of $d$ and the triangle inequality. Every link at each root occurs exactly once over all $T$ and their wings. Consequently
$$
 \sum_x\sum_{C\subset D_x:\,\ell_C>4}\ell_C\ \ge\ \sum_T(12-p_T).
$$
Here and below the inner sum ranges over whole cycle components.

In particular it is impossible that all pairing cycles at all roots have length four. Otherwise $p=gf=gh=hf$ at every triangle, giving $p=I$ and $h=f=g$. Every pair of matched indices then completes the triangle to a grid, giving six grids at every triangle. This contradicts the [packing argument](#excluding-six-grids-everywhere), independently of any hypothesis on the column costs.

### A short-cycle restriction

A four-cycle has four distinct labels, since a repetition at distance two would repeat a site. It uses either two or four axes. We include the incidence argument excluding three, the special case of the [nine-vertex obstruction](../lean/Conway99/NineMoments.lean) needed here.

With three axes, the root, labels and sites induce a grid missing one edge $ab$, with $a,b$ the unmatched labels. There are no additional edges. In particular a chord of the site cycle would give a link a second triangle. The only possible common neighbors outside the nine-set $H$ are required by seven pairs inside $H$. Indeed in the full grid all common neighbors are accounted for. Removing $ab$ loses the common neighbor $a$ for the three pairs consisting of $b$ and another neighbor of $a$, likewise loses $b$ for three pairs, and the pair $ab$ itself now needs a second common neighbor. Thus exactly seven pairs of contacts of outsiders with $H$ are required, counting multiplicity.

There are 92 edges from $H$ to 90 outsiders. Each outsider with $d>0$ contacts uses at least $d-1$ of the seven pairs, so at most five outsiders have no contact. Put $v=(A-3I)\mathbf1_H-\mathbf1$. Then $Av=-4v$. The negative set consists of $a,b$ and the outsiders with no contact, all with value $-1$. Its size is at most seven. No entry can be at least two by the equation $Av=-4v$. Consequently the seven pairs are used by seven distinct positive outsiders, each with at least four neighbors in the negative set. These require at least $7\binom42=42$ pairs of negative neighbors. At most $2\binom72=42$ are available, and one occurrence of the pair $ab$ is already used by the root, where $v=0$. This is impossible.

### The rotation missed by separate readings

For an ordered triangle $(x,y,z)$ the rank on $M$ is at most $83+71+59=213$ by reading the columns in order. With the preceding columns zero the sites available number $84,72,60$ and the sum always vanishes. We claim the rank on $R$ is at least
$$
 (84-c_x+r_x)+(60-c_{y|T})+(48+p_T-c_{z|T})+g_T .
 \tag{1}
$$

For the first column the link differences have rank $84-c_x$. Modulo them one reads the cycle sums. A rotation on a triangle through $x$ contributes $\pm(A+I)(e_a-e_b)$ for the two other labels $a,b$. Hence the remaining cycle rows are $2s_C$ with consistent choices of orientations, of rank $r_x$.

For $w\in T$ write $U_w$ for its twelve neighbors off $T$ and $O$ for the sixty sites with no neighbor on $T$. Two distinct wings $U_w$ are joined by a perfect matching, by applying the common-neighbor rule to a label and another root. For $y$ use the links with labels in $U_y$ and both sites in $U_z\cup O$. Each label has five such links. Its local pair through $y$ and the pair containing its neighbor in $U_x$ are unavailable. For $z$ use labels in $U_z$ with both sites in $O$. Each gives four links and one more if its two neighbors in the other wings form a local pair. Those exceptions are exactly the $p_T$ prism mates. These rotations fix all earlier columns. Both link graphs are unions of paths and cycles, and their cycles are exactly the full cycles avoiding the axis of $T$. Indeed a site has the two incident link labels as parents, so avoiding both excluded labels is equivalent to retaining the whole cycle. This proves the first three terms of (1).

For the last term take one grid through $T$, with positions $(i,j)$ indexed modulo three and $T$ the row $(0,0),(0,1),(0,2)$ in the chosen order. Let the skew weights on increasing steps along rows and columns be $h_i,v_j$ respectively. For different rows and different columns the rotation has entry
$$
 X_{(i,j),(k,l)}=(v_l-v_j)\epsilon(k-i)+(h_k-h_i)\epsilon(l-j),
 \qquad \epsilon(1)=1,\quad \epsilon(2)=-1.
$$
This follows by summing the two paths around the square in $AK-KA$. Take $v_0=h_0=0$, $v_1=-v_2=1$ and $h_1=-h_2=-1$. The first column vanishes, including off the grid because the skew weight misses $x$. But the entry from $y=(0,1)$ to $(1,2)$ is $-3$. No selected second-step link touches this site. Its parents at $y$ are $z$ and $(1,1)$, and the link for the latter goes to $(1,0)\in U_x$. The third-step links fix the whole second column.

These entries distinguish the grids. Distinct grids through $T$ intersect only in $T$, since an additional vertex and its neighbor on $T$ would specify the two grid axes there. Each outside vertex has exactly one neighbor on a grid, because all common-neighbor slots within a grid are filled and there are 90 outgoing edges. The indicated site of one grid sees only $z$ in the other grid, where the edge $yz$ has weight zero. Thus every other grid rotation constructed here contributes zero at this entry. This proves (1).

### Averaging the rank

Use uniform ordered triangles and uniform roots. From (1),
$$
 \widehat\lambda_T\le21+c_x+c_{y|T}+c_{z|T}-r_x-p_T-g_T .
$$
A cycle using $j_C$ axes survives $7-j_C$ choices of the excluded axis. Hence
$$
 7\mathbb E_T\widehat\lambda_T
 \le147+\mathbb E_x\left[\sum_C(21-2j_C-p_C)-2g_x-7r_x\right].
 \tag{2}
$$

### Simultaneous readings

At each root $y$ choose $r_y$ pivot axes, meaning that the corresponding columns of the matrix with rows $s_C$ are a basis of its column space. For each cycle $C$ at $y$, let $a_C$ be the number of links whose labels belong to a pivot axis, counting occurrences. Put $b_C$ equal to the number of distinct labels on the cycle. In the next two sums omit grid cycles and set
$$
 A_y'=\sum_C a_C,\qquad H_y'=\sum_C(\ell_C-b_C).
$$
Here $\ell_C$ is the length. Restriction to the pivot axes is injective on the row space, by the definition of a column basis. In particular every nonzero $s_C$ has $a_C\ge1$.

Fix $(x,y,z)$ as in (1). For each nongrid cycle at $x$ which uses the axis of $T$, orient its links consistently around the cycle. Give each corresponding triangle rotation a sign so that the changes in the first column are the oriented link differences. Their sum fixes that column. Read the resulting changes by the cycle sums at **both** $y$ and $z$.

These changes supply additional rank beyond (1). To see this, after fixing the first column the second- and third-step link rotations have zero cycle sums at both remaining roots. Their triangles miss $T$, so each such column is a link difference or zero. The $g_T$ grid combinations used in (1) are distinguished by entries inside those grids. Each nongrid cycle combination vanishes at those particular entries. Indeed only rotations on sides of the corresponding grid square can contribute, and all its sides have triangles in the grid. The four grid triangles missing $x$ are the four links of its grid cycle, disjoint from the chosen nongrid cycle. Therefore the grid coefficients in any dependence vanish first, and the two cycle-sum measurements give a further lower bound on rank.

To count that rank, start with one slot per occurrence of $y$ or $z$ among these links. A slot labeled $y$ gives, up to sign, the column of the cycle-sum matrix at $y$ for a triangle through $y$ other than $T$, times two. It has zero cycle sums at $z$. The roles reverse for slots labeled $z$. The other links contribute zero to both readings. Let $P_{x,T}$ count the slots corresponding to pivot axes at their respective roots. If the slot coefficients were free, their image would have dimension at least $P_{x,T}$ because no link triangle repeats for a given root. In fact a single parameter operates all slots from one cycle, each with a nonzero sign. This restriction costs at most the number of slots minus the number of cycles used. If we project to the $y$ reading alone it costs at most the number of occurrences of $y$ minus the number of cycles containing $y$, and likewise at $z$. The joint rank is at least the average of these last two projected ranks.

Sum over the seven choices of $T$ at fixed $x$. Each nongrid cycle contributes total cost $\ell_C-b_C$ in the two separate counts before averaging. Also
$$
 \sum_x\sum_{T\ni x}P_{x,T}=\sum_y A_y' .
$$
Indeed a slot for $y$ represents a triangle $L$ through $y$ distinct from $T$, selected when $L$ is a pivot at $y$. For fixed $y,L$ there are twelve choices of $x$ adjacent to $y$ off $L$, giving one slot each. It is omitted precisely when $T$ and $L$ belong to a grid. The same number of occurrences counts the two labels of $L$ on nongrid cycles at $y$. There are twelve links on those labels, and each grid through $L$ removes two, one for each choice of $x$ on the other line at $y$.

Thus we can subtract, **after averaging over roots**, $(A_x'-H_x')/2$ inside the bracket in (2). Only the average of the two separate projections was used.

### Cost of the longer cycles

After this subtraction a nongrid cycle costs
$$
 21-2j_C-p_C-\tfrac12 a_C+\tfrac12(\ell_C-b_C).
$$
Every cycle of length at least five costs at most $5\ell_C/2$.

* At length five the labels are distinct and $s_C\ne0$ by odd length, so $a_C\ge1$. Each of the $5-j_C$ matched pairs has a unique intervening position on the shorter arc. The cost is at most $16-j_C-1/2\le25/2$.
* At length six with three axes, a repeated label must be at distance three. Two such repetitions would repeat a consecutive pair. If there is a repetition the signed sum is nonzero, because the two other axes need at least one label each and zero sum would require exactly one of each sign on every axis. Thus $b_C=6$ or $b_C=5$ with $a_C\ge1$. Either way the cost is at most 15. For four or more axes already $b_C\ge j_C\ge4$ suffices.
* For length at least seven, $b_C\ge j_C\ge3$ gives at most $27/2+\ell_C/2\le5\ell_C/2$. Two axes supply only four sites.

At one root abbreviate $g=g_x$, $r=r_x$. Let $n$ count the four-cycles on four axes and $A_4$ be their total $a_C$. A grid costs 11 and a nongrid four-cycle costs $13-a_C/2$. Charging $5/2$ for each of the 84 sites gives
$$
 7\mathbb E_T\widehat\lambda_T\ \le\ 147+\mathbb E_x D(x),\qquad
 D(x)=210+g+3n-7r-\tfrac12 A_4 .
 \tag{3}
$$

The $n$ signed sums are distinct. Equal sums would specify the same four signed labels and two cycles using four of the same six pairs each, hence a repeated site. The projections to the pivot axes are therefore distinct and nonzero. At most $2r$ have just one nonzero entry. Also each nonpivot axis has only twelve links. Consequently
$$
 A_4\ge 2n-2r,\qquad A_4\ge 4n-12(7-r).
 \tag{4}
$$
In a line there are at most two of the signed sums, since all have squared length four. In a plane there are at most six. Choose two coordinates projecting the plane injectively. Among the eight nonzero pairs in $\{0,\pm1\}^2$ all four directions cannot occur. Otherwise the lifts of $(1,0),(0,1)$ and their sum and difference would all have squared length four, violating the parallelogram identity.

In case of equality in the plane bound the support of the plane has **six** coordinates. If both diagonal directions occurred together with a coordinate direction, the lift of the latter would be the midpoint of two different vectors of the same norm, impossible. Thus, up to changing a sign, the lifts are $\pm u,\pm v,\pm(u+v)$. Each overlap of the supports of $u$ and $v$ must cancel in $u+v$, since the entries are ternary. All three weights are four, so there are two overlaps and the union has size six.

### Missing grids at a root

We use the [cell identity of Zhang, section 1](https://github.com/mxym/math/blob/f3c75aaec08c6c1f43c3d064af69a3bad85809c6/research/conway-99/unpublished-neighbor-sieve/grid-bound-12.md#1-cell-identities). Here is a derivation. For a pair of axes $e$, let $H_e$ consist of the root, the four labels and the four sites formed by taking one label on each axis. Put
$$
 w_e=(A-3I)\mathbf1_{H_e}-\mathbf1.
$$
This vector vanishes exactly for a grid. One direction is the one-contact property. For the converse a site has to see two other sites of its cell. On each of its axes it has exactly one site neighbor with the same parent and one with the opposite parent. This follows by counting common neighbors with the parent and with its mate. A neighbor differing on both axes would fill both opposite slots, leaving no possible second neighbor in the cell. So both single flips must occur, giving the grid.

For the triangle $L$ through $x$ on axis $a$,
$$
 \sum_{e\ni a}\mathbf1_{H_e}=(A+4I)\mathbf1_L,\qquad
 \sum_{e\ni a} w_e=0
$$
by counting entries and using $(A-3I)(A+4I)=2J$. The graph on seven axes whose edges are the missing grids thus has no vertex of degree one and no component that is an odd cycle. On such a cycle the nonzero vectors would have to alternate in sign.

### What six grids on one triangle would force

Assume towards a contradiction that $\widehat\lambda_T\ge53$ at **every** triangle. Each triangle has at most six grids since their two labels at a given vertex off that triangle are disjoint. Suppose $T$ has six, and order its vertices $(x,y,z)$. In each $D_w$ for $w\in T$ the six grid cycles use every occurrence of the axis of $T$, and all the sites outside $O$. The remaining $c_w-6$ cycles on sixty sites have link differences of rank $60-(c_w-6)$. The corresponding triangles meet only the wing at $w$ and $O$. Thus they affect only column $w$ among the three columns, and only on $O$.

In the notation of the grid formula above keep the four weights $h_1,h_2,v_1,v_2$ in each grid and set $h_0=v_0=0$, omitting the line through $x$ in all six grids. These four variables are detected independently in the entries between $T$ and that grid off $T$. Indeed vanishing for fixed $k=1,2$ and $l=j+1$ gives
$$
 \epsilon(k)(v_{j+1}-v_j)+h_k=0.
$$
Summing over $j$ forces $h_k=0$, then all $v_j=0$. The inner entries have no contribution from another grid with $h_0=0$. This gives 24 more independent readings. All rotations used so far miss $x$, so we can also use the $r_x$ cycle sums there. Consequently
$$
 \operatorname{rank}(R\to\text{columns on }T)
 \ge222-\sum_{w\in T}c_w+r_x,\qquad
 \widehat\lambda_T\le\sum_{w\in T}c_w-9-r_x .
$$
Since $c_w\le21$, the hypothesis implies $c_x-r_x\ge20$ for **any** of the three choices of $x$.

If $c_x=21$, all cycles have length four and $r_x\le1$, so $n\le2$. Any nongrid four-cycle requires four distinct missing axis pairs. There are only $21-g=n$ such pairs, so $n=0$. If $c_x=20$ then $r_x=0$. All lengths are even, all four-cycles are grids, and the total length excess over four is four. Thus $g=18$ or $19$. Two or three missing edges are impossible by the preceding cell identity, since a simple graph with three edges and no degree one can only have a triangle as its nontrivial part. Hence every vertex on a triangle in six grids has $g_x=21$.

At such a vertex every incident triangle lies in six grids. Connectedness would therefore make **every** triangle lie in six grids.

### Excluding six grids everywhere

For completeness the following uses the [common prism mate argument of Zhang](https://github.com/mxym/math/blob/7a7086ac3dbfb4f92fcd3bbe2629403b1f627694/research/conway-99/rook-array-exclusion/triangle-pair-packing.md#the-39-vertices-and-the-15-subsets). Only its direct packing argument is needed. There is no use of the separate exclusion of a nine-triangle array.

Call two triangles partners if they are parallel lines of one grid. A pair of partners specifies its grid, since the third line is given by the third vertices on the three connecting edges. Two different grids containing a line meet exactly in that line. Hence two partners of a triangle coming from different grids are disjoint and anticomplete, by the rule of one contact with a grid from outside.

Two anticomplete triangles $A,B$ have at most three common partners. Their 36-element sets of outside neighbors intersect in 18 vertices, two distinct witnesses for each cross pair. Let $Z$ be the 39 vertices outside $A,B$ seeing neither. For each common partner $C_i$, write $E_i,F_i$ for the third parallel lines in the grids on $A,C_i$ and $B,C_i$. Then $E_i,F_i$ are anticomplete. Of their 18 common neighbors, exactly the three in $C_i$ see $A$ or $B$, by one contact with a grid. The remaining 15 form $S_i\subseteq Z$.

For $i\ne j$, $E_i$ avoids $B$ and $C_j$. Indeed $E_i$ avoids $B$ by the grid on $A,C_i$ and the common contacts of $B$ with $C_i$. The two partners $E_i,C_j$ of $A$ come from different grids, since $C_j$ sees $B$. Therefore $E_i$ sees $F_j$ in a perfect matching, by applying the grid rule on $B,C_j,F_j$ and its counterpart on $A,C_i,E_i$. A point in $S_i\cap S_j$ sees both faces of that prism, so it must be one of the three third vertices on the matching edges. The other cross pairs already have both common neighbors internally. Thus four common partners would use at least $4\cdot15-6\cdot3=42$ vertices of $Z$, impossible.

For a fixed triangle $A$, each of its twelve partners would have ten partners in grids other than its grid with $A$. This gives 120 paths of length two from $A$ to anticomplete triangles. There are only $32-p_A$ such triangles, by the [outside count](#the-full-neighborhood-of-a-triangle) below, and at most three paths to each by the packing argument. This is impossible.

Thus under the standing assumption $\widehat\lambda_T\ge53$ no triangle lies in six grids. At every root the graph of missing grids has minimum degree at least two. Seven edges would force a union of cycles on seven vertices, including an odd cycle. Hence
$$
 g_x\le13\quad\text{for every }x.
 \tag{5}
$$

### Finishing the dimension estimate

We now choose the pivot axes at each root so that $D(x)\le223$. They may be chosen independently since the slot count holds for any fixed choices. From (4),
$$
 D(x)\le\min(210+g+2n-6r,\ 252+g+n-13r).
$$
For $r=0,1,2$ use respectively $n\le0,2,6$ and (5). For $r\ge4$ use $g+n\le21$ in the second bound. For $r=3$ the first suffices if $n\le10$.

Suppose then $r=3$ and $n\ge11$. These $n$ rows already span a three-dimensional space by the plane bound. If they use at most six axes, each occurring axis appears at most ten times among them. Every use consumes two sites involving it and another occurring axis. All pivots must occur, so $A_4\ge4n-30$. The missing axis has at least two incident missing grids, accounting for eight sites in neither kind of four-cycle. Thus $g+n\le19$ and $D(x)\le204+g+n\le223$.

If all seven axes occur, put $m_i$ equal to the number of these rows using axis $i$. The rows missing $i$ lie in a plane. Thus $n-m_i\le6$ and $\sum m_i=4n$, so $3n\le42$. We rule out equality geometrically. At $n=14$ each axis is missing from six rows. Two proportional coordinate functionals on the row space would give six rows in a plane supported on at most five axes, contrary to the equality case of the plane bound. We therefore have seven distinct points in the real projective plane of coordinate functionals. Each row specifies a line containing exactly its three missing axes. At most two rows give the same line since their norms are fixed, so at least seven lines occur. Their triples use disjoint sets of pairs, hence account for all $\binom72=21$ pairs.

This contradicts the existence of an ordinary line through exactly two of seven noncollinear real points. To see it, choose an affine chart containing all the points, then minimize the positive distance from a point to a spanned line. If that line contains at least three points, two lie on the same closed ray from the perpendicular foot. The distance from the nearer one to the line joining the farther one to the off-line point is strictly smaller, by comparing the two base-height expressions for area. This proves $n\le13$.

For $11\le n\le13$ we need $189+g+3n-A_4/2\le223$. Recall that $g+n=20$ is impossible since it would leave four sites for cycles of length at least five. When $g+n=21$, each $m_i$ is even, since a grid using axis $i$ consumes two of its twelve links.

* For $n=13$ every $m_i\ge7$ and their sum is 52. They cannot all be even. Thus $g\le6$. Take a pivot with $m_i\ge8$ and extend to a basis. This gives $A_4\ge22$.
* For $n=12$ every $m_i\ge6$. If $g\le7$, $A_4\ge18$ suffices. Otherwise $g=9$ and all $m_i$ are even. If one is at least ten, include it to obtain $A_4\ge22$. Otherwise three axes occur eight times and the other four occur six times. Two of the three high axes must be independent. If all three were proportional, the same eight cycles would use all three with fixed relative signs. Each such cycle uses two consecutive pairs among those three labels, yet there are only $2\binom32=6$ possible signed pairs and no pair repeats. Choosing two independent high axes gives $A_4\ge22$.
* For $n=11$ use (4) if $g\le9$. Otherwise $g=10$ and evenness gives $m_i\ge6$, hence $A_4\ge18$.

This proves the bound on $D(x)$ in every case. Equation (3) now gives
$$
 7\mathbb E_T\widehat\lambda_T\le147+223=370<7\cdot53.
$$
This contradicts the standing assumption and proves the triangle theorem. $\square$

## When the witness can be real

The rank test [above](#small-rank-after-prescribing-columns) uses complex matrices. Here a parity argument gives real witnesses, allowing positive definite inner products on both sides. For background on parity of determinantal degrees see [Friedland and Krattenthaler](https://arxiv.org/abs/math/0508498). We use a product of projective spaces so that the vectors in a kernel can be prescribed to lie in different subspaces.

**Lemma.** Let $V$ be a real linear space of maps $\mathbb R^n\to\mathbb R^a$. Fix $k$ distinct integers $0\le d_i<n$ and put
$$
 h=ak+\binom k2-\sum_i d_i .
$$
Suppose $h\ge0$, $\dim V>h$, and the matrix
$$
 \left(\binom a{d_i-j}\right)_{1\le i\le k,\ 0\le j<k}
$$
is invertible modulo two, with out-of-range coefficients zero. For arbitrary real subspaces $L_i\subseteq\mathbb R^n$ of dimensions $d_i+1$, some nonzero member of $V$ kills mutually orthogonal nonzero vectors $v_i\in L_i$. Its rank is at most $n-k$.

**Proof.** Pass to a subspace of dimension $h+1$. The equations $B v_i=0$ and $v_i^t v_j=0$ for $i<j$ form a square system on $\mathbb P^h\times\prod_i\mathbb P(L_i)$. For a generic perturbation of these equations preserving the multidegrees, the complex root count is the coefficient of $t^h\prod z_i^{d_i}$ in
$$
 \prod_i(t+z_i)^a\prod_{i<j}(z_i+z_j)
$$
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

## Classification at rank two

**Theorem on paper.** Over $\mathbb C$, the nonzero elements of $M$ with $\operatorname{rank}(P_F X P_E)\le2$ are exactly the nonzero scalar multiples of single triangle rotations. In particular every representative of a nonzero class modulo rotations has block rank at least **three**. The remaining interval up to rank 29 in the real witness test is substantial.

In fact the classification holds in the [larger space](#a-test-for-the-lower-bound-at-the-same-triangle)
$$
 \mathcal B=\{X\in D:P_E X P_E=0\}
$$
when we ask for ordinary matrix rank at most **four**. Thus every lift in $\mathcal B$ of a nonzero negative block has rank at least five. In $M$ the ordinary rank is twice the mixed block rank. The [earlier calculation](rank_ceiling.md#the-step-that-fails) gets the minimum from a single square. We give the equality case without any hypothesis on symmetries or grids.

### Two projective coordinates

A nonzero entry gives a square on which $X$ has a nonsingular principal matrix of order four. Hence suppose the rank is four. Write
$$
 X=p s^t+s p^t-r q^t-q r^t,\quad
 Z_x=\begin{pmatrix}p_x&r_x\\q_x&s_x\end{pmatrix}.
$$
Indeed any nondegenerate complex symmetric form in dimension four is congruent to the polarization of the determinant. The four functions are independent. They span the image of $X$ and are centered by the [centering argument](#a-test-for-the-lower-bound-at-the-same-triangle). We have
$$
 \det Z_x=0,\qquad X_{xy}=\det(Z_x+Z_y).
$$
We can arrange that $q,s\in F$. Indeed all matrices $\sum_x e_x' Z_x$ for $e'\in E$ form a linear subspace on which the determinant vanishes by $P_E X P_E=0$. Such a subspace has a common left or right null direction. Fix a rank-one member. Every other nonzero member shares either its column direction or its row direction, since their sum is singular. Two members sharing only different directions with the fixed one would have nonsingular sum. This proves the assertion, including the trivial subspace. By transposing if necessary and applying a change on the left of determinant one, make the bottom row vanish throughout that subspace. Centering now puts both bottom functions in $F$.

For $M$ one can take $p,r\in E$ as well, by factoring the mixed block. Then $\sum_{y\sim x}Z_y=D_*Z_x$ with $D_*=\operatorname{diag}(3,-4)$. In the proof for $\mathcal B$ only the bottom-row equation is available.

Write $S=\{x:Z_x\ne0\}$. Factor the nonzero matrices as $Z_x=t_x a_i b_j^t$ for $x$ in a cell $C_{ij}$. Here $a_i,b_j$ are fixed representatives of the two projective coordinates, with distinct directions within each list, and $t_x\ne0$. Let $a,b$ count the directions in the two lists. Both are at least two. The four independent vertex functions in the entries of $Z$ would otherwise be dependent.

An entry $X_{xy}$ is nonzero exactly for two occupied cells in different rows and different columns. Such vertices are nonadjacent. Their two common neighbors have nonzero mutual entry by the square sign. They must be in the two other corners of the rectangle, one in each, since each is adjacent to both original vertices. In particular **every cell is occupied**. To get a missing cell, start from any point in its row and any point in its column. The sign also gives
$$
 t_x t_y=t_z t_w
$$
when $x,y$ and $z,w$ are the two opposite pairs of such a rectangle. This follows by expanding the two determinants.

Within $S$ call edges changing just the column horizontal, those changing just the row vertical, and those within one cell internal. These are all the edges there. Denote the three graphs by $H,V,W$.

**Cell sizes.** There are positive integers $v_i,h_j$ such that
$$
 |C_{ij}|=v_i h_j,\qquad
 |N_H(x)\cap C_{ik}|=h_k,\qquad |N_V(x)\cap C_{\ell j}|=v_\ell
 \qquad(x\in C_{ij},\ k\ne j,\ \ell\ne i).
$$
In particular put $v=\sum_i v_i,\ h=\sum_j h_j$. Then $|S|=vh$.

To prove this, a horizontal edge from $x$ to $y$ induces a bijection of their vertical neighbors in any given other row. For each vertical neighbor $z$ of $x$ the rectangle for $z,y$ has $x$ as one common neighbor. Its fourth corner gives the required neighbor of $y$, and the reverse rule inverts this map. The ratio of the two vertical weights $t_z/t_x$ is preserved by this bijection. Interchanging the roles of the coordinates gives the corresponding property for a vertical edge.

Thus the vertical counts are constant on each horizontal component and conversely. Every horizontal component in row $i$ meets every vertical component in column $j$. Indeed each point sees points in every other row vertically and every other column horizontally, by completing rectangles. Choose a point of the first component outside column $j$ and one of the second outside row $i$. Their common neighbor in $C_{ij}$ is in both components.

At a point $x\in C_{ij}$ the number of paths taking a horizontal step to column $k$ followed by a vertical step to row $\ell$ is exactly $|C_{\ell k}|$, by uniqueness of the specified common neighbor for every endpoint. By transport it is the product of the horizontal count to $k$ and vertical count to $\ell$ at $x$. The components just considered can be chosen independently, and both counts are positive. Hence each count is constant on the cell. The horizontal count depends only on $j,k$ by vertical transport, and the vertical one only on $i,\ell$. The product $|C_{\ell k}|$ is independent of $i,j$ for all $i\ne\ell,j\ne k$, proving the formulas.

### Three restrictions on the cells

Two elementary counts and one eigenvalue comparison will be used. For $j\ne k$ and $i\ne\ell$,
$$
 h-h_j-h_k\le2v_i-1,\qquad v-v_i-v_\ell\le2h_j-1. \tag{R1}
$$
From a point in $C_{ij}$ there are $h_k(h-h_j-h_k)$ two-step horizontal paths to $C_{ik}$. There are at most $2v_i h_k-h_k$ common neighbors counted over those endpoints because $h_k$ of them are adjacent to the starting point. The vertical proof is identical.

Put $w(x)=\deg_W(x)$. For $x\in C_{ij}$, the paths of length two from $x$ to other points of its own cell give
$$
 \begin{split}
 R_{ij}&=2(v_i h_j-1)-(v-v_i)(v_i-1)-(h-h_j)(h_j-1)\\
 &=\sum_{y\sim_W x}w(y)
   +\sum_{z\sim x,\ z\notin S}\big(|N(z)\cap C_{ij}|-1\big)\ \ge0. \tag{R2}
 \end{split}
$$
Indeed their count is $2(v_i h_j-1)-w(x)$. Vertical and horizontal paths give the subtracted products, while internal paths give $\sum_{y\sim_W x}(w(y)-1)$. In particular $R_{ij}=0$ forbids internal edges in the cell.

Let $c_i=(a_i)_2$ be the bottom coordinate of the row direction. At most one $c_i$ is zero. The two-vector
$$
 f_x=c_i t_x b_j\quad(x\in C_{ij}),\qquad f_x=0\quad(x\notin S)
$$
satisfies $Af=-4f$. In a row with $c_i\ne0$, projecting off the direction $b_j$ gives a scalar $\lambda_x$ with
$$
 \sum_{y\sim_H x} t_y b_{j(y)}=\lambda_x t_x b_j .
$$
The ratio transport across vertical edges gives the formula with the same scalar throughout each vertical component, since such a component meets every row. If $b=2$ then $\lambda_x=0$, since all horizontal neighbors lie in the other column. In that case $h_1,h_2\ge2$ by nonvanishing of the weights. Each column separately supports a nonzero $-4$-eigenvector by applying a linear functional to $f$ that kills the other direction.

### A support bound for the two-column case

A set supporting a nonzero vector of each of $E,F$ has size at least fifteen. It suffices to prove this over $\mathbb R$ by taking real or imaginary parts. For a $-4$-eigenvector let its positive and negative supports have sizes $u,w$ and absolute entries $f,g$. Their coordinate sums agree, say $s>0$. Let $P,Q$ be their two induced adjacency matrices and $C$ the incidence across. Thus
$$
 Cg=4f+Pf,\qquad C^t f=4g+Qg .
$$
Taking the sum of the entries of $CC^t f=16f+4Pf+CQg$ and bounding the off-diagonal entries of $CC^t$ by two gives
$$
 16s+4\mathbf1^t Pf\le 4s+\mathbf1^t Qg+2(u-1)s.
$$
Here the diagonal contribution on the right is $\mathbf1^t C^t f$. Adding the reversed estimate gives $u+w\ge14$. At equality $P=Q=0$, $u=w=7$ and all distinct pairs in either part have two common neighbors across. Moreover all cross degrees are four. Indeed $CC^t$ and $C^t C$ both have off-diagonal entries two. Multiplying $CC^t C$ in the two orders gives $(d_i-d_j)(C_{ij}-2)=0$ for the degrees at any row and column. The common degree satisfies $d(d-1)=12$ by counting length-two paths. Thus $CC^t$ is $2J$ plus a diagonal matrix with entries at most five. A vector at eigenvalue three supported on those fourteen vertices would give $CC^t y=9y$ on the first part. Consequently $(11-d_i)y_i=2\sum y_j$ where $d_i$ is the cross degree. A nonzero $y$ has constant strict sign, as does $C^t y/3$ on the second part. This contradicts zero total sum.

### When all factors are at least two

Set $p=\min_i v_i,\ q=\min_j h_j$, reusing the letters locally for integers. Assume first that $p,q\ge2$.

If $a\ge3$, (R2) at the two minima gives
$$
 0\ge 2p(p-1)+q(q-1)-2pq+2
    =(q-p)(q-p-1)+(p-1)(p-2)\ge0 .
$$
Hence $p=2$, $q=p$ or $p+1$, there are exactly three rows with all $v_i=2$ and two columns with both $h_j=q$, and $R_{ij}=0$ everywhere. In a column the vertical graph is four-regular and supports the $-4$-eigenvector above. On every component it is nonzero somewhere since that component meets every row. It alternates in sign with constant magnitude by summing squared absolute values of the endpoint sums. Each component has size at least fourteen, since the eigenvector restricted to that component alone attains the least adjacency quotient of the full graph when extended by zero. The column has $6q$ vertices. Thus $q=3$ and the column is connected. But then the three horizontal neighbors of a point in a row with $c_i\ne0$ have values equal up to sign, contradicting their zero sum.

If $b\ge3$, interchanging the counts gives two rows with both factors $p=2$ or both $p=3$, and three columns with all factors two. Again $R_{ij}=0$ everywhere. Outside vertices can touch at most one point of each cell by (R2) and only cells in a single row or column, by the rectangle rule. For $p=3$ the 36 vertices each have seven outside neighbors, more than the $63\cdot3$ available incidences. For $p=2$, in each column the two cells have four points apiece and eight edges between them. The pairs across have $2\cdot16-8=24$ common-neighbor occurrences, all outside. A point seeing both cells sees exactly those two vertices of $S$. We have used 72 of the 75 outside points. Yet the 24 vertices require $24\cdot8=192$ incidences, exceeding $2\cdot72+3\cdot3$.

### Counting the contacts of four cells

It remains here to exclude $a=b=2$, $p,q\ge2$. The support has size $n=vh\ge28$ by the two column bounds. Write
$$
 \{v_1,v_2\}=\{p,p+u\},\qquad \{h_1,h_2\}=\{q,q+w\}.
$$
The minimum cell in (R2) gives
$$
 (p-1)u+(q-1)w\le p+q-2-(p-q)^2 . \tag{R3}
$$
In particular $u+w\le2$, since the right side is at most $2(\min(p,q)-1)$. Also $s=p+q\le10$ by $s^2-s+2\le4pq\le99$, so $|p-q|\le2$. Put
$$
 \alpha=v/2,\quad \gamma=h/2,\quad \delta=u/2,\quad \eta=w/2,\quad z=\alpha+\gamma .
$$
Then $|\alpha-\gamma|\le2$. To check the only issue, when $q=p+2$ one has $p\le4$ from $4pq\le99$ and $w=0$ from (R3). The reversed ordering gives the same bound. Thus $n\ge z^2-4$, so $z\le10$ since $z$ is half-integral. We also have $z\ge11/2$ by $28\le n\le z^2$.

Let $\bar R$ be the average of $R_{ij}$ over the vertices of $S$. Averaging (R2) by cell size gives
$$
 \bar R=z-2-(\alpha-\gamma)^2+
 \frac{\alpha+2\gamma-1}{\alpha}\delta^2+
 \frac{2\alpha+\gamma-1}{\gamma}\eta^2+
 \frac{2\delta^2\eta^2}{\alpha\gamma}
 \ \le\ z-2+3(\delta+\eta)^2\ \le z+1 .
$$
For instance the average vertical degree is $\alpha-\delta^2/\alpha$, and the average row factor is $\alpha+\delta^2/\alpha$. For the inequality each coefficient of a single square is at most $3+(\alpha-\gamma)^2$ by $2t-1\le t^2$, and $\delta+\eta\le1$.

Write $t$ for the average internal degree and $e$ for the average outside degree. Thus $e\ge14-z-t$. For an outside vertex $y$ put $k_y=|N(y)\cap S|$. Its neighbors lie in at most two cells. Summing (R2), the internal contribution is $\sum_{x\in S}w(x)^2\ge nt^2$, and an outside point contributes at least $k_y^2/2-k_y$. Therefore
$$
 n e^2\le 2(99-n)(e+\bar R-t^2),\qquad \bar R\ge t^2 .
$$
In particular $14-z-t\ge4-\sqrt{11}>0$. The function $e^2/(e+\bar R-t^2)$ is increasing for $e>0$, so we may substitute the lower value $14-z-t$. Completing the square in $t$ gives the necessary bound
$$
 n(14.5-z)^2\ \le\ (198-n)(14.25-z+\bar R). \tag{R4}
$$
Indeed, writing $L=14-z$, the quadratic to be nonpositive is $(198-n)t^2-2(nL-99+n)t+nL^2-2(99-n)(L+\bar R)$.

For $13/2\le z\le10$ this implies
$$
 (z^2-4)\big((14.5-z)^2+15.25\big)\le198\cdot15.25 .
$$
The left side is concave on that interval, since its second derivative is $12z^2-174z+443<0$. Both endpoint values exceed the right side. At $z=11/2$, $\delta+\eta\le1/2$ gives $\bar R\le17/4$, contradicting (R4) with $n\ge28$. At $z=6$ either $\delta+\eta=0$ and $\bar R\le4,\ n\ge32$, or $p+q=5$ and (R3) forces both increments onto the smaller factor, giving $n=36,\ \bar R\le7$. Both contradict (R4). This finishes the four-cell count.

### A factor equal to one

Suppose $p=1$ and $q\ge2$. By (R1) there are just two columns. Within the row with $v_i=1$ the horizontal graph is complete bipartite, so $h_1=h_2=2$ since any two vertices have at most two common neighbors. If there are at least three rows, remove the two smallest row factors in (R1). The rest sum to at most three, so the second smallest is at most three as well. Then $v\le7$, making each column have at most fourteen vertices. Equality would require degree four throughout the column by the [support calculation](#a-support-bound-for-the-two-column-case), but a point of the smallest cell has six vertical neighbors.

There are therefore two rows, with factors $1,P$. Fix a column. The small cell has two points $x,x'$, both adjacent to both points of the small cell in the other column. Hence they have no other common neighbors. Each of the $2P$ vertices in the larger cell belongs to a set $V_x$ or $V_{x'}$ according to its unique vertical neighbor. Inside the large cell each vertex has at most one neighbor in its own set by the matching at its parent, and at most two in the other set by the common-neighbor bound with the other parent.

Take the $-4$-eigenvector on this column. The small row must be active since a graph of maximum degree three cannot support this eigenvector. The values at $x,x'$ are opposite by the horizontal sum, so normalize them to $1,-1$. At a point $u$ of the large cell let the eigenvector value be minus the value at its parent times $d_u$. Then
$$
 d_u=\tfrac14\left(1-\sum_{y\sim u\text{ in its set}}d_y+
                      \sum_{y\sim u\text{ in the other set}}d_y\right).
$$
This affine operator is a contraction in the maximum norm with factor at most $3/4$, even over $\mathbb C$. It preserves the real box $[1/8,1/2]^{2P}$, so its unique fixed point is there. An outside neighbor of $x$ cannot see $x'$ and can see at most one point of $V_x$, since it and $x$ are adjacent. The contribution $1$ from $x$ therefore cannot be canceled, as the values on $V_{x'}$ are positive. So $x$ has no outside neighbor. But its two horizontal neighbors are nonadjacent by (R2) and neither can be adjacent to a vertical neighbor. This leaves an edge without a triangle.

Finally let $q=1$. Then $b\ge3$ by the horizontal sum rule for two columns. If $a\ge3$, (R1) gives three row factors all equal to one, and then three column factors all equal to one. Nine vertices cannot support $f$. Thus $a=2$.

Suppose both row factors are at least two. In a column with $h_j=1$ the complete bipartite vertical graph forces both to equal two. A linear functional on the two coordinates of $f$ killing a largest column gives a nonzero eigenvector on at most $4(h-h_{\max})$ vertices. Therefore $h-h_{\max}\ge4$. For ordered factors $1=h_1\le h_2\le\cdots\le h_b$, (R1) gives $h-h_2\le4$. Hence all except the first are equal and $(b-2)h_2=3$.

If there are five columns, all factors are one. In either row the horizontal graph has ten points and twenty edges. The horizontal path count in (R1) is an equality between any two columns. Thus every horizontal edge has its unique triangle inside this row, using horizontal edges alone. This contradicts $3\nmid20$.

Otherwise the column factors are $1,3,3$. Formula (R2) gives no internal edges anywhere. Every vertical component has degree two. On it $f$ is a nonzero eigenvector in the direction of the column with eigenvalue $-4-\lambda_x$, so $d_x=-\lambda_x\ge2$. Scale the three $b_j$ so their sum is zero, absorbing the change into the $t_x$. Then at any vertex $x$, the sum of the $t_y$ over horizontal neighbors in **each** other column is $d_x t_x$ by the unique dependence on the three directions. Take $x$ in the first column and consider its three neighbors in the second. Each such $y$ has $x$ as its only horizontal neighbor in the first, so $t_y=t_x/d_y$. Summing back gives $d_x\le3/2$, a contradiction.

Thus the row factors are $1,P$. Equation (R1) forces $b=3$ and all $h_j=1$. The three points $x_j$ in the small row form a triangle $T$. The horizontal equations imply
$$
 \sum_{j=1}^3 t_{x_j} b_j=(1+\lambda_{x_i})t_{x_i} b_i\quad(1\le i\le3).
$$
Since these three directions are distinct the sum is zero. Thus $\lambda=-1$ on $T$ and by transport throughout $S$. The small row is active since the large row alone has maximum degree three, two horizontal neighbors and at most one internal neighbor.

Every vertex $y$ of the large cell in column $j$ has vertical parent $x_j$. Its internal neighbors come from the matching at this parent. By the equation for $f$ after removing the horizontal contribution,
$$
 -3 f_y=f_{x_j}+\sum_{z\sim_W y} f_z .
$$
Thus $f_y=-f_{x_j}/4$ on a matched pair and $-f_{x_j}/3$ at an unmatched point. An outside neighbor of $x_j$ could see at most one such point and no other vertex of $S$, by the matching and the rectangle rule. This cannot cancel $f_{x_j}$. Hence $P=12$ and all twelve points are matched.

The ratio $t_y/t_{x_j}$ is now common to all large-cell vertices in all three columns. The three vectors $t_{x_j}b_j$ sum to zero, so their determinants in cyclic order are equal and nonzero. The only possible nonzero entries of $X$ join a point $x_i$ of $T$ to an outside neighbor of a different $x_j$ of $T$. By the determinant formula they are a common nonzero multiple of the cyclic signs, exactly the entries of a multiple of the triangle rotation. Conversely, for a single triangle its skew circulation has rank two, giving mixed block rank at most two after projection, and its rotation has a nonzero entry. This proves the classification. $\square$

### First-order deformations

The 231 projective points in the classification are also isolated to first order. At a block $B_0$ of rank two a necessary condition on a tangent vector $B$ to the locus of rank at most two is
$$
 f^t B e=0\qquad (e\in\ker B_0,\ f\in\ker B_0^t).
$$
Indeed choose bases putting $B_0$ in standard rank form and differentiate each minor of order three containing the two pivot rows and columns. For a rotation at $T$ we have $B_0=-7P_F K_T P_E$ so these kernels contain $E_T,F_T$. By the [compression theorem](#compression-of-the-full-space), $X=B+B^t\in M$ satisfying this condition is proportional to the same rotation. This gives zero projective tangent space at each point.

The same isolation holds at the ordinary rank-four points of $\mathcal B$. We record two consequences for lifting because they do not follow from the minimum rank for $M$ alone.

**Support of a lift.** For $X\in\mathcal B$, let $S$ be the set of its nonzero columns. Then
$$
 2\dim\big(\operatorname{im} X\cap F\big)\ \ge\ \operatorname{rank}X .
$$
Indeed $X E\subseteq F$, and its dimension equals the rank of $P_E X$ by transposition. Since $X$ is centered the kernel of $P_E$ on the image of $X$ is precisely the intersection on the left. Consequently, unless $X$ is zero or a single rotation, at least **three independent** $-4$-eigenvectors are supported on $S$. This uses the new rank-four exclusion. It does not require the image of $X$ to be invariant under adjacency.

For example, the only members of $\mathcal B$ supported on the closed neighborhood of a triangle $T$ are multiples of its rotation. Indeed a $-4$-eigenvector supported there is determined by its three entries at $T$ because the three wings induce a cubic graph. These entries must sum to zero. To see this, write $b$ for their sum and $s$ for the sum on the wings. Centering gives $b+s=0$ and summing the eigenvector equation over $T$ gives $-4b=2b+s$, forcing $b=0$. Hence the supported space has dimension at most two. A different triangle rotation cannot fit because its support is its whole closed neighborhood, and the only vertices of degree fourteen in the original closed neighborhood are those of $T$.

**Tangent space of the lift.** At a rotation on $T$ the tangent equations for rank at most four force $X$ to vanish as a bilinear form on the kernel of the rotation times itself. This follows by the same differentiation of minors. That kernel contains $E_T\oplus F_T$ since the defining circulation is supported on $T$. The rectangular-block argument in [the compression theorem](#compression-of-the-full-space) uses only this vanishing and the square and support rules to deduce that the principal block outside $T$ is zero. In fact the support is in the closed neighborhood. A diagonal joining $T$ to an exterior vertex has both opposite vertices outside $T$. The preceding paragraph therefore applies. This proves zero projective tangent space also for the larger system.

## The positive pair cut space

The [cut construction](pair_cuts.md#why-the-difference-is-231) gives a different space $M_*$ of dimension $m-231$, by [`pairCut_dimension`](../lean/Conway99/PairCutRank.lean). Extend its scalars to $\mathbb C$. As in $M$, its elements are mixed symmetric matrices with zero diagonal and opposite signs on square diagonals. The edge entries are now allowed to be nonzero. We use two conditions from that construction,
$$
 X_{xy}+X_{yz}+X_{zx}=0\quad(xyz\text{ a triangle}),\qquad
 (X(I+2A))_{xy}=0\quad(x\sim y).
$$

**Theorem on paper.** Every nonzero $X\in M_*$ has $\operatorname{rank} B\ge3$ for $B=P_F X P_E$. This is a minimum-rank constraint in a space intrinsically of dimension $m-231$. The result for $M$ alone would not give it.

**Proof.** Since $X(I+2A)=7(B-B^t)$, $B$ is symmetric on every edge. If $B$ has rank one, $B=f e^t$ and $f_x e_x=0$ everywhere. On an edge $B_{xy}=B_{yx}$ therefore implies that both entries vanish. This puts $X$ in $M$, ruling out rank one. Suppose henceforth that the rank is two. If the edge entries of $X$ all vanish, the [classification](#classification-at-rank-two) gives a rotation. For a single rotation $X=[A,K_T]$, the entries of $XA$ on the edges of $T$ are $-12(K_T)_{xy}$ by $A^2=12I-A+2J$. Thus no nonzero multiple is in $M_*$.

### The two directions in a row

Use the matrices $Z_x$ and $D_*$ from the classification. Put $J_*=\operatorname{diag}(1,-1)$, so $D_*=(-I+7J_*)/2$. Write $Z_x=t_x a_x b_x^t$ on the support. Edge symmetry of $B$ says
$$
 \big((a_x)_2(a_y)_1+(a_y)_2(a_x)_1\big)\det(b_x,b_y)=0\qquad(x\sim y).
$$
Hence either the second projective directions coincide or the first ones are interchanged by $J_*$. Define a row to be an **orbit** of first directions under $J_*$, and a column to be one second direction as before. Call a row pure if its direction is a coordinate axis. There is at least one nonpure row since some edge has nonzero entry.

There are at least two columns by independence of the four functions in $Z$. There are at least two rows as well. If there were only a single nonpure orbit, its two directions would be independent. At vertices with one fixed first direction and column, the coefficient of that direction in the equation $\sum_{y\sim x}Z_y=D_*Z_x$ gives the adjacency eigenvalue $-1/2$ on the induced graph of those vertices. Indeed a neighbor with the same first direction must have the same column. A rational root of a monic integral polynomial is an integer.

For two vertices in different rows and columns, the entry of $X$ is nonzero and the vertices are nonadjacent. Their common neighbors have nonzero mutual entry by the square sign. Each common neighbor must share the column of one endpoint and belong to the row of the other. The common neighbors have distinct columns, so the two missing corners are uniquely specified. Consequently the [cell counts](#two-projective-coordinates) and inequalities (R1), (R2) hold unchanged. The proof of the counts uses only the bijections of neighbors in rectangles, without their weight ratios. Keep the notation $H,V,W$ for horizontal, vertical and internal edges, $a,b$ for the numbers of rows and columns, and $p=\min v_i,\ q=\min h_j$.

Every horizontal edge in a nonpure row has nonzero $X_{xy}$ and joins opposite first directions. Its triangle must have a third point in the support by the triangle sum. It must lie in one of the two columns, having the exact first direction of the point in that column. The triangle sum now says their two matrices are negatives of each other. Thus every such triangle has a **paired edge** within one cell and a **center** in the other cell. An internal edge can be paired in only one triangle.

When $b=2$, applying the eigenvalue equation at a point in one column and projecting onto the other column gives
$$
 \sum_{y\sim_H x} Z_y=0.
$$
It follows that $q\ge2$. Each column separately supports both a nonzero $3$-eigenvector and a nonzero $-4$-eigenvector by applying a dual column vector on the right, since the nonpure row meets it. In particular its size is [at least fifteen](#a-support-bound-for-the-two-column-case).

### Reducing to two rows and two columns

If $p,q\ge2$ and either $a$ or $b$ is at least three, the [equality argument](#when-all-factors-are-at-least-two) using (R2) gives no internal edges anywhere. This contradicts the paired edge in a horizontal triangle of the nonpure row.

If $p=1$ and $q\ge2$, (R1) gives $b=2$. In the smallest row the horizontal graph is complete bipartite, so $h_1=h_2=2$. With three or more rows (R1) gives $v\le7$ as in the classification, too few vertices in each column.

If $q=1$ then $b\ge3$. When $p\ge2$, (R1) gives $a=2$, and the complete bipartite vertical graph in a smallest column gives both row factors equal to two. By (R2) this column has no internal edges. At each point of a nonpure row in this column, all horizontal triangles must be centered at that point. Their contributions therefore cancel. Only the two vertical neighbors contribute to $D_* Z_x$. The other row cannot be pure, as both coordinates of the first factor of $D_* Z_x$ are nonzero. But if both rows are nonpure the vertical graph in this column supports the eigenvalue $-4$ at degree two.

Finally, if $p=q=1$, (R1) implies that there are three columns with all factors one. If $a\ge3$ it also gives three row factors all one, leaving no internal edge. For $a=2$ the smallest row is a horizontal triangle. It must be pure, since the two directions of a nonpure row cannot alternate on a triangle. In the other row all the vertices in a cell share their unique vertical neighbor, so their internal degree is at most one by the neighborhood matching. Each vertex has horizontal degree two. The edges where it is a center occur in pairs, so the number where it is a paired endpoint is even. That number is at most the internal degree, hence zero everywhere. This is impossible in a nonpure row.

### Counting the two directions separately

We now have $a=b=2$, with column factors $q,Q$ where $2\le q\le Q$. Fix any nonpure row of factor $P$. Use representatives $u,J_*u$ for its first directions, and $b_1,b_2$ for the column directions. At an edge $x\sim_H y$ write $Z_x=t_x u b_1^t$, $Z_y=t_y(J_*u)b_2^t$, interchanging $u,J_*u$ if needed. Let a matched pair of vertical neighbors in the other row have matrices $r b_1^t,s b_2^t$. These two are horizontal neighbors, so $s$ is proportional to $J_*r$. The square sign gives
$$
 t_x\det(u,s)=t_y\det(J_*u,r),\qquad
 s=-(t_y/t_x)J_*r,
$$
since the last determinant is nonzero. After dividing the first factors at $x,y$ by $t_x,t_y$ respectively and applying $J_*$ on the $y$ side, the two vertical contributions therefore cancel. The horizontal sums are zero.

Let $s_x,d_x$ be the sums of $t_z/t_x$ over internal neighbors $z$ with the same and the other first direction respectively. Adding the two eigenvalue equations after these normalizations and using $2D_*u=-u+7J_*u$ gives
$$
 s_x+s_y=-1,\qquad d_x+d_y=7. \tag{R3}
$$
In particular somewhere there is an internal edge with distinct first directions. Taking horizontal neighbors shows that both directions occur in both columns of this row.

Divide this row into two types. One consists of $L$ in column one with direction $u$ and $H'$ in column two with direction $J_*u$. The other reverses the directions. In either type, horizontal degrees $Q,q$ imply $|L|=dq,\ |H'|=dQ$ for a positive rational $d$. For $x\in L$ let $w_s(x)$ count neighbors in $L$, and let $e_x$ count horizontal edges at which $x$ is a paired endpoint. Then
$$
 0\le e_x\le w_s(x),\qquad e_x\ne1,\qquad
 Qw_s(x)=(d-1)Q+e_x. \tag{R4}
$$
The first two assertions use uniqueness of triangles and the zero horizontal sum after canceling all pairs centered at $x$. To prove the last assertion count paths from $x$ through $L$ to $H'$. Each nonadjacent endpoint in $H'$ has exactly one common neighbor with $x$ in $L$. Indeed $X$ is nonzero on this pair so the two common neighbors have distinct columns, with their first directions specified by the opposite endpoint. For adjacent endpoints the common neighbor lies in $L$ exactly when $x$ is paired. At vertices in $H'$ use (R4) with $q$ in place of $Q$.

There is some $e_x>0$ in each type because the paired edge in a horizontal triangle has equal first directions. Then $2\le w_s(x)\le d$. If $2<d<3$, (R4) gives $w_s=2$ everywhere and $e_x>0$ everywhere, hence $e_x=2$. All same-direction internal edges are then paired, giving $s_x=-2$ throughout the type, contrary to (R3). At $d=2$, a positive $e_x$ likewise requires $w_s(x)=e_x=2$ and forces $q=2$. Adding the two values of $d$ for the two types gives
$$
 P\ge4,\qquad P\ge6\quad\text{if }q\ge3 .
$$

### The size obstruction

Write $p'$ for the factor of the other row, without assuming $p'\le P$. On that row in the first column, (R2) requires
$$
 0\le R=2p'q-2-P(p'-1)-Q(q-1).
$$
For $q=3$ this gives $R\le-2$. For $q\ge5$, $(p'+P)(q+Q)\le99$ gives $p'\le3$, whence $R\le3(2q-6)+4-q(q-1)<0$.

For $q=4$ we have
$$
 R=2p'-8-(P-6)(p'-1)-3(Q-4).
$$
Hence $p'\ge4$. If $P\ge7$ then $p'\ge7$, exceeding the total size limit. If $Q\ge5$ then $p'\ge6$, also exceeding it. Thus $P=6,\ Q=4,\ p'\le6$. There are $o=99-8(p'+6)$ vertices outside the support, with $1\le o\le19$. In the cell under consideration there are $n=4p'\ge16$ vertices, each having ten horizontal and vertical neighbors in total. Let $w$ be its mean internal degree. Averaging (R2) and applying Cauchy's inequality to the internal degrees and the degrees from the $o$ vertices into this cell gives
$$
 4\ge R\ge w^2+\frac no(4-w)^2-(4-w)
 \ge16-\frac{81o}{4(n+o)}>4.
$$

For $q=2$ we have $R=-(P-4)(p'-1)-(Q-2)$. Thus $Q=2$ and $P=4$ or $p'=1$. At $P=4$ the column size bound gives $p'\ge4$. Equation (R2) on the nonpure row gives $12-3p'\le0$, leaving no paired edge there.

It remains that $p'=1$, so this row must be pure. Each column has two points of the pure row. Each point in the nonpure cell sees exactly one of these two points. Of its internal neighbors, at most one sees the same point by the neighborhood matching and at most two see the other by the common-neighbor bound. Hence each nonpure cell has internal degree at most three. Project $Z$ to this column on the right and to the coordinate vanishing on the pure row on the left. The result is a $3$- or $-4$-eigenvector supported precisely on this cell. The latter is impossible by the maximum degree. In the former case the values must agree on every internal edge, by adding the squared absolute differences along the edges and the terms $(3-w(x))|f_x|^2$ for this eigenvector $f$. This holds in both columns. A paired edge gives opposite nonzero values, the last contradiction. $\square$

## The commuting space at rank four

The same rectangle argument has a different conclusion on the other side of the dimension identity. Let $C$ be the [dual square space](../lean/Conway99/BalancedMargins.lean) over $\mathbb C$. This consists of symmetric matrices $Y$ zero on the diagonal and edges, **equal** on opposite square diagonals, with $AY=YA$. Its dimension is $m+67$. We use ordinary matrix rank here.

**Theorem on paper.** Every nonzero $Y\in C$ has rank at least five. This includes all nonzero periods and all nonzero edge shifts in $C$.

Again a nonzero square forces rank at least four. Suppose equality holds. The matrix commutes with $A$, so its row sums are constant. If they were nonzero the constant vector would be in its image. We do not need to exclude this beforehand.

Represent $Y$ by points $Z_x$ of the four-dimensional space of two-by-two matrices with the symmetric bilinear form
$$
 [U,V]=\det(U+V)-\det U-\det V .
$$
Thus $Y_{xy}=[Z_x,Z_y]$ and $\det Z_x=0$. This is possible by quotienting the vertex space by the radical of $Y$. Every nondegenerate symmetric form of dimension four over $\mathbb C$ is equivalent to this form by diagonalization and rescaling. Since $A$ preserves that radical it induces a self-adjoint operator $D$ with
$$
 D Z_x=\sum_{y\sim x}Z_y,\qquad
 \operatorname{spec}(D)\subseteq\{14,3,-4\}.
$$
The operator is diagonalizable as its annihilating polynomial has distinct roots. At every occupied point $[D Z_x,Z_x]=0$ by the edge zeros.

Use the cells in the [rank-two proof](#two-projective-coordinates). Now the weight equation is $t_x t_y=-t_z t_w$ on opposite corners. The cell sizes and both counts (R1), (R2) still hold. Transport along a vertical edge now **negates** every horizontal weight ratio and likewise in the reverse roles.

Suppose first that both lists have at least three directions. Inequality (R2) excludes $p,q\ge2$ by the preceding calculation. If one minimum is one, (R1) forces three factors all one on the other side, and then the same on the first. Thus $S$ is a single grid. Its adjacency has eigenspaces of eigenvalues $4,1,-2$, by separating constants and zero sums in each of the two coordinates. This is impossible since the vector functions obtained by composing $Z_x$ with a nonzero left eigenvector of $D$ are supported there and have eigenvalue $14,3$ or $-4$.

Suppose next that there are two rows and at least three columns, interchanging the factors if needed. Let $U_i=\{a_i b^t:b\in\mathbb C^2\}$ for $i=1,2$. On each $U_i$ the quadratic form $[D Z,Z]$ vanishes on at least three distinct projective points, hence identically. Self-adjointness and polarization show that $D U_i\subseteq U_i^\perp=U_i$. Write $D_i$ for its action there in the $b$ coordinate. The pairing of the two planes is a nonzero multiple of the alternating determinant on the two $b$ coordinates. Hence $D_2$ is the adjoint of $D_1$ for that determinant. In two dimensions this gives
$$
 D_1+D_2=(\lambda+\mu)I
$$
for the two eigenvalues of $D_1$, with multiplicity. For example, on a diagonalizing basis the adjoint interchanges the diagonal entries. No two allowed eigenvalues sum to zero.

At each vertex the vertical neighbors contribute zero since their sum is in the other plane. Thus both $v_i\ge2$. There is a vertical edge whose ends have no incident internal edges. When $q=1$ the column with this factor is complete bipartite, forcing $v_1=v_2=2$, and (R2) gives the assertion there. When $q\ge2$ equality in the count for $b\ge3$ in the preceding proof gives the assertion everywhere. On the chosen edge the horizontal contributions alone give $D_i b_j$ after division by the endpoint weight. These are opposite by transport. This contradicts invertibility of $D_1+D_2$.

Finally let $a=b=2$. Suppose both minima are at least two. The four matrices $a_i b_j^t$ are a basis. For every $z\notin S$ the equation $\sum_{x\sim z} Z_x=0$ requires a zero sum of weights separately in each cell. Thus every cell seen contributes at least two neighbors. At most two cells can contribute by the rectangle rule.

Write the two row factors as $p,p+u$ and the two column factors as $q,q+w$. Let $s=p+q$ and
$$
 \varepsilon=2s-16-(p-q)^2 .
$$
For $x$ in a smallest cell, the last sum in (R2) is at least the outside degree $14-(p+u)-(q+w)-w(x)$. The internal sum is at least $w(x)$. Thus
$$
 0\le(p-2)u+(q-2)w\le\varepsilon,\qquad
 s^2-96\le(p-q)^2\le2s-16 ,
$$
since $4pq\le vh\le99$. In particular $8\le s\le10$ and $\min(p,q)\ge4$. For the latter, if the minimum were at most three we would have $(s-6)^2\le 2s-16$, impossible for $s\ge8$. Also $\varepsilon\le1$. Indeed the bounds at $s=8,10$ give zero and at $s=9$ the difference is odd. It follows that $u=w=0$.

All cells now obey (R2) with the same $R_{ij}$. Subtracting $14-s$ gives the exact equality
$$
 \sum_{y\sim_W x}(w(y)-1)
 +\sum_{z\sim x,\ z\notin S} (|N(z)\cap C_{ij}|-2)=\varepsilon.
$$
The summands are nonnegative, so each internal degree is at most $1+\varepsilon$ by considering a neighbor. Each outside vertex has at most $2(2+\varepsilon)$ neighbors in $S$. Counting crossing edges gives
$$
 (13-s-\varepsilon)|S|\le 2(2+\varepsilon)(99-|S|).
$$
But $|S|=4pq\ge s^2-2s+16\ge64$. For $\varepsilon=0$ this would give $3\cdot64\le4\cdot35$. For $\varepsilon=1$ we have $s=9$, $|S|\ge79$ and would need $3\cdot79\le6\cdot20$. Both are impossible.

We can therefore take $v_1=1$ after interchanging the two projective coordinates if needed. In the basis $a_i b_j^t$ the operator $D$ has zero entries between opposite cells, since no graph edge goes between them and $D Z_x$ is a sum over neighbors. Its diagonal coefficients on opposite cells agree by self-adjointness. Each such coefficient at $C_{ij}$ equals $\sum_{y\sim_W x}t_y/t_x$ there.

If $q\ge2$, the horizontal complete bipartite graph in the first row forces $h_1=h_2=2$. Equation (R2) gives no internal edges in the row, so all diagonal coefficients of $D$ vanish. In this case $D$ interchanges the spans of the two opposite pairs of cells. Conjugating by the sign on one span negates $D$, which contradicts its spectrum.

Otherwise take $h_1=1$. The cell $C_{11}$ is a singleton so its diagonal coefficient and that of $C_{22}$ vanish. Each vertex of $C_{12}$ sees this singleton. The coefficient of $a_1 b_1^t$ in $D(a_1 b_2^t)$ is therefore the ratio of the singleton weight to the vertex weight. Thus weights on $C_{12}$ are constant. Its internal graph is a matching with possible isolated vertices, since it is in the neighborhood of a single vertex. Its diagonal coefficient is consequently $d=0$ or $1$, and the same holds with the same $d$ on $C_{21}$. In the order of the two opposite pairs,
$$
 D=\begin{pmatrix}0&L\\M&dI\end{pmatrix}.
$$
The characteristic polynomial is $\det(z(z-d)I-ML)$. Thus eigenvalues come in pairs summing to $d$, impossible for $14,3,-4$. This proves the theorem. $\square$

## Products on squares

Here is a support classification for individual product tests. It also describes the equations of degree two on the union of their coordinate pieces. Write
$$
 \mathcal V=\{z\in\mathbb C^{99}:z_i z_j=z_u z_v\text{ on every square }iujv\}.
$$
Every $X\in M$ satisfies $z^tXz=0$ on this set. Equivalently $(P_F z)^t B(P_E z)=0$ for the mixed block $B$ of $X$.

**Proposition.** Every nonempty proper support of a vector of $\mathcal V$ is a vertex, edge, triangle, square, triangular prism or grid. On such a support identify the induced graph with $K_r\square K_s$ for $1\le r,s\le3$. The entries of $z$ are of the form $\alpha_i\beta_j$ in its rectangular coordinates. Conversely every such product extended by zero belongs to $\mathcal V$.

**Proof.** The support $S$ is convex for graph distance. For a nonadjacent pair in $S$ both common neighbors belong to $S$. This property alone suffices to classify the induced graph.

First $G[S]$ is connected and regular. Across any edge $xy$ the neighbors of $x$ off its triangle are matched to the neighbors of $y$ off it. Membership in $S$ is preserved by this matching, by applying convexity to the two opposite pairs in turn. The two counts on the triangle are identical at $x,y$. This proves regularity, say of degree $d$.

At any vertex in $S$ let $t$ be the number of its neighbors in $S$ paired within that neighborhood by a triangle in $S$. Counting paths of length two from it to its nonneighbors in $S$ gives
$$
 n=|S|=1+\frac{d(d+1)-t}{2}.
$$
In particular $t$ is constant and even. An outsider sees a clique in $S$, so at most two points. The outsiders seeing two points correspond bijectively to the $n(d-t)/2$ internal edges of $S$ whose triangle is incomplete. Thus the number seeing just one point is $n(14-2d+t)$. We obtain
$$
 \max(0,2d-14)\le t\le d,\qquad
 \left(1+\frac{d(d+1)-t}{2}\right)
 \left(15-\frac{3d}2+\frac t2\right)\le99. \tag{P3}
$$
This eliminates $5\le d\le13$ without a graph search. The left side is concave in $t$, so it suffices to consider the endpoints. At $t=d$ it exceeds $99$ since twice the excess is $(14-d)(d^2-d-12)$. For $5\le d\le7$ at $t=0$ it is at least $120$ by concavity in $d$ on that interval. For $7\le d\le13$ at $t=2d-14$ four times the excess is $(14-d)(d^2-3d-10)$.
Degree fourteen would give the full graph.

For $d=4$ the two endpoints give equality, so $t=0$ or $4$. The first case would be a triangle-free graph on eleven vertices with two common neighbors per nonedge. At a vertex the other six nonneighbors correspond to the pairs of its four neighbors. Two of these six can be adjacent only for disjoint pairs, by triangle-freeness. Each has at most one possible neighbor among the six but needs two. For $t=4$ one has a grid. Indeed each of the two axes at a vertex is a pair, and the other four points are the unique completions across the axes. Their paired edges at each label supply the other row and column edges, exhausting the degree.

For $d=3$ each point lies on one triangle since $t=0$ would give odd order seven with odd degree. The six vertices are two triangles matched across. For $d=2$ the connected graph is a cycle of length three or four by the formula for $n$. The cases $d=1,0$ are immediate. In rectangular coordinates all two-by-two minors of the value matrix vanish, giving the factorization. Conversely every such induced rectangle is convex, since all its nonadjacent pairs already have both common neighbors there. This also proves sufficiency of the products. $\square$

### Full support

The remaining vectors in $\mathcal V$ are constant. To see this, regard the nonzero coordinates as labels in the multiplicative abelian group $\mathbb C^\times$. [`label_order`](../lean/Conway99/SquareLabels.lean) implies that every ratio has order dividing 120. Indeed in additive notation summing over the twelve squares on an edge makes $(A-11I)f$ constant. Multiplication by $A+12I$ gives the assertion. Normalize one coordinate to one. If the exponent of this group of coordinate values is $N>1$, raising all coordinates to $N/p$ for a prime $p\mid N$ gives a nonconstant solution taking values in the $p$th roots of unity. The cases $3,5$ are excluded by [`cube_labels`](../lean/Conway99/CubeRigidity.lean) and [`fifth_labels`](../lean/Conway99/LabelRigidity.lean). The binary case is also in [`sign_labels`](../lean/Conway99/SignLabels.lean). Here is an independent proof of this case from common neighbors.

Write $\epsilon_i=\pm1$ for the signs, $S=\sum_i\epsilon_i$, and $d_i$ for the number of opposite signs among the neighbors of $i$. Across an edge, neighbors off the triangle match with identical relative signs by the product law. Thus like signs give equal degrees $d_i$. For opposite signs, the value at the singleton sign in their triangle is one higher than at either of the other two. Since the diameter is two, the range of $d_i$ has width one or two for nonconstant signs, and $\epsilon_i(-1)^{d_i}$ is constant.

Put $h_i=14-2d_i$, and let $a_i,b_i$ count neighbors at levels $d_i-1,d_i+1$ respectively. Then $a_i+b_i=d_i$. Evaluating $A^2\epsilon$ at $i$ and multiplying by $\epsilon_i$ gives
$$
 h_i^2+2(b_i-a_i)=12-h_i+2S\epsilon_i.
$$
Write $d=7-r$ for the minimum level, $d+w=7-s$ for the maximum. At these levels respectively the formula gives
$$
 S\epsilon_{\min}=2r^2+1,\qquad
 S\epsilon_{\max}=2s^2+2s-13.
$$
At $w=2$ this gives $6r=-10$. At $w=1$ it gives $(r-2)(2r+3)=0$. Thus the two levels have opposite degrees five and six, with 54 and 45 vertices respectively.

Let $B$ be the adjacency from the lower to the higher level and $Q$ the adjacency inside the higher one. For a cross pair, the common neighbors inside the higher level number zero on edges and one on nonedges. This uses the singleton rule on triangles and the opposite signs on the other diagonal of a square whose first diagonal has different signs. Therefore
$$
 BQ=J-B,\qquad B^tB=12I-Q-Q^2+2J.
$$
Since $Q$ has degree eight and $B$ has row sum five and column sum six these give
$$
 B(B^tB)=12B+2J,\qquad (B^tB)^2=12B^tB+12J .
$$
For two higher vertices the number of common lower neighbors is zero or two. Indeed it is zero on edges, and on nonedges the common neighbors have the same sign. Hence $B^tB=6I+2H$ for a simple graph $H$. Substitution gives $H^2=9I+3J$.

The five higher neighbors of any lower vertex form a clique of $H$. An edge in that clique lies in a unique five-clique, because it has just three common neighbors in $H$. Yet its two endpoints have two lower neighbors in common by the definition of $H$. Both lower vertices must therefore see the same five vertices, impossible. This finishes the full-support argument. At a nonzero constant solution the first-order equations reduce to the additive label equations over $\mathbb C$, so the tangent space is just the constant line.

### First derivatives of product tests

For nonzero $z\in\mathcal V$ with proper support, let $L_z$ be the space of $u$ satisfying
$$
 z_i u_j+u_i z_j=z_a u_b+u_a z_b
$$
on the two diagonals of every square. The counts in the middle column below concern the linearized equations, so we do not require a smooth point. In the triangle case $c$ counts cycles using the three cross matchings of its wings, with the mate edges within wings omitted. For a square $l$ counts the pairs of opposite sides whose two triangle tips are adjacent. For a prism $g$ is one when it extends to a grid and zero otherwise.

| Support | $\dim L_z$ | Upper bound on $\dim\{Xz:X\in M\}$ |
|---|---:|---:|
| Vertex | 15 | 83 |
| Edge | 15 | 83 |
| Triangle | $3+c$ | $95-c$ |
| Square | $3+l$ | $94-l$ |
| Prism | $4+g$ | $93-g$ |
| Grid, nonconstant on it | 5 | 92 |
| Grid, constant on it | 5 | 40 |

Here is the count. Inside the rectangle divide $u_{ij}$ by the nonzero product $z_{ij}$. The resulting matrix is the sum of row and column potentials, of dimension $r+s-1$. An outside vertex without a contact in $S$ must have zero variation, by using its diagonal with any member of $S$. For clique supports, the common tip of an edge is free. At a single contact $x$, transport $u$ divided by $z_x$ unchanged over the matchings between the wings. These are precisely the equations from diagonals between an outside point and an inside point. They give twelve free parameters for an edge and one per cycle for a triangle. At a vertex all fourteen neighbors are free.

For the other supports a single contact $x$ forces zero variation by using a point of $S$ nonadjacent to $x$. Neither common neighbor on this diagonal lies in $S$. A double contact can occur only at the triangle tip of an edge along a factor of size two. To see the remaining equations, label the endpoints of such edges by $(1,j),(2,j)$ and denote the outside tip by $z'_j$. The second common neighbor of $z'_j$ and $(1,k)$ for $k\ne j$ must have nonzero variation if the tip does. The first is $(1,j)$, so the second is outside, adjacent to $(1,k)$, and must itself be a double contact. It can only be $z'_k$. In the square case the other potential tip at $(1,k)$ already has $(1,j)$ as a neighbor, and adjacency to $z'_j$ would give their common edge with $(1,j)$ a second triangle. Thus all parallel tips in this direction must be pairwise adjacent, and the equations then make $u_{z'_j}/\beta_j$ constant. Such tips give precisely a prism extending a square or a grid extending a prism. No other equations occur, since a pair of outside vertices cannot be opposite a pair in $S$ by convexity. This proves the middle column.

For the final column, differentiating the quadratic identity gives $Xz\perp L_z$. Also $Xz\perp\mathbf1,Az$ by centering and the mixed equation. For a clique the all-ones vector adds a constraint and $Az\in L_z$. For a square or prism, an outsider without contacts and an outsider with just one contact show the two constraints are independent modulo $L_z$. They exist by the counts in (P3). For a nonconstant grid use two outside points with different values at their unique contacts. For a grid indicator $\psi$, $A\psi=3\psi+\mathbf1$, so $X\psi\in F$. On $L_\psi$ the kernel of $P_F$ consists of just the multiples of $\psi$. Indeed $P_F u=0$ implies $Au=3u+(\sum u_i)\mathbf1/9$, and the outside equations force $u$ constant on the grid. This leaves $44-4=40$ dimensions as claimed.

**Scope of the product tests.** For a proper nonempty support the equation $Az=\theta z+c\mathbf1$ on a product vector is possible only for a constant multiple of a grid indicator, with $\theta=3$. For smaller rectangles some outside point sees no contact, forcing $c=0$, and another sees exactly one contact, a contradiction. On a grid the outer equations give the claim. In particular these supports give no further tests of this rank-one kind beyond the grids. For the related global classification in the positive eigenspace see [product forms](product_forms.md).

The degree-two information does have an exact converse. A symmetric matrix $Z$ with $z^tZz=0$ on all vertex, edge and square products belongs to $D$. Singletons kill its diagonal, edges kill its edge entries and the constant product on each square gives the required sign. In particular the linear span of $(P_F z)(P_E z)^t$ on those three families has dimension $2376-m$. The upper target asks for dimension at least $1826$ and the lower target for dimension at most $1926$. Classifying the individual supports does not by itself count this span.

## Removing columns by edge circulations

In this section representatives can have edge entries. This change permits simultaneous zeros at **every** triangle and leads to a different dimension test. We use the [edge extension and skew commutator](pair_cuts.md#why-the-difference-is-231). Put
$$
 \widetilde M=\{X=X^t:LX=0,\ X_{ii}=0,\ X_{ij}=-X_{uv}\text{ on square diagonals}\},
 \qquad LX=AX+XA+X,
$$
$$
 H=\{[A,W]:W^t=-W,\ W\mathbf1=0,\ W\text{ supported on edges}\}.
$$
By the [extension calculation](../lean/Conway99/ResidueSections.lean) and [pair cut rank](../lean/Conway99/PairCutRank.lean), $\dim\widetilde M=m+364$ and $\dim H=693-98=595$. On an edge of a triangle, $[A,W]$ is the difference of the other two cyclic weights. Thus $H\cap M=R$, and inclusion induces an isomorphism
$$
 M/R\simeq\widetilde M/H.
$$
Write $\widetilde Q_S$ for the image in this quotient of the matrices in $\widetilde M$ vanishing on columns $S$, and $\widetilde\lambda_S=m-231-\dim\widetilde Q_S$. These quantities refer to a choice of representative. The canonical representative in the [positive pair cut space](#the-positive-pair-cut-space) need not have the same zero columns.

### Any triangle

**Theorem on paper.** For every triangle $T$,
$$
 \widetilde\lambda_T=0.
$$
In fact the edge circulation can be taken to vanish at the three vertices.

**Proof.** Start with $X\in M$. For $i\in T$ write $U_i=N(i)\setminus T$ for its twelve private neighbors. Denote the other sixty vertices by $O$. Take $W$ skew and supported on edges outside $T$, with zero weights on edges inside each $U_i$. To remove the columns by subtracting $[A,W]$ we require
$$
 \sum_{p\in U_i,\ p\sim t} W_{pt}=X_{it}\qquad(i\in T,\ t\notin T).
 \tag{F}
$$
The equations on the three vertices themselves are automatic. Between $U_i,U_j$ there is a matching, since each $t\in U_j$ has the common neighbor $j$ with $i$ and needs exactly one more. Prescribe its weights by (F). The two prescriptions on an edge agree by the square sign. For $o\in O$ take weights summing to $X_{io}$ on the two edges from $U_i$ to $o$.

By centering of $X$, the sum of the divergences $(W\mathbf1)_p$ over each wing is zero. At $o$ we may change the two weights from $U_i$ by opposite amounts. This transfers divergence between their endpoints. Two nonmate points in $U_i$ have exactly one common neighbor in $O$ since they already share $i$ and neither another wing nor $U_i$ can supply one. Thus transfers are available on a connected graph, the complete graph on twelve points minus a matching. They can kill the entire divergence in each wing by elimination up a spanning tree. The remaining divergence on $O$ sums to zero. The graph on $O$ is 8-regular and connected. In fact two components of minimum degree four would give a nonzero centered linear combination of their indicators with Rayleigh quotient at least four, impossible since the largest eigenvalue off constants is three. Transfers on edges of $O$ finish the construction without changing (F). $\square$

The proof requires only the square signs, centering and the original zeros on the diagonal and edges. In particular it works for the one-sided space used [below](#a-test-for-the-lower-bound-at-the-same-triangle).

### Two triangles through a vertex

Let $S$ consist of a root $x$ and two matched pairs $I,J$ in $N(x)$. Write $\bar a$ for the mate of a leaf $a$. Each vertex outside $S$ is in exactly one of the following sets.

* The sets $P_i$ of points with just one neighbor $i\in S$, each of size ten.
* The four points $D=\{d_{ab}:a\in I,\ b\in J\}$ with two neighbors $a,b$ in $S$. We allow either order of the subscripts.
* The forty points $O$ with no neighbors in $S$.

Indeed these are the labels and sites at $x$ with the respective parent sets. Write $U_i=N(i)\setminus S=P_i\cup D_i$, where $D_i$ consists of points of $D$ incident with $i$ and $D_x=\varnothing$. Let $f_i$ indicate an edge between the two points of $D_i$ for a leaf $i$, and put $f=\sum f_i$. Let $j$ count edges between points of $D$ with disjoint subscripts. If $j>0$, then $f=0$. For instance if $d_{ab}\sim d_{\bar a\bar b}$, then the common neighbors of $d_{ab}$ and $\bar a$ are already $a,d_{\bar a\bar b}$. This rules out the edge to $d_{\bar a b}$. Apply the same argument at both ends and with both labels. Put $g=1$ if $f=4$, and $g=0$ otherwise. Three edges of the first kind force the fourth by the [nine-vertex obstruction](#a-short-cycle-restriction), applied to this grid with one edge missing.

For $a\in I,\ b\in J$, let $H_{ab}$ be the bipartite graph of the edges between $P_a,P_b$, with all twenty vertices retained. Write $h_{ab}$ for its number of components, $c_{ab}$ for its number of cycles and $l_{ab}$ for its number of paths, counting isolated vertices as paths. Finally let $e$ count the points of $O$ adjacent to all four members of $D$. Then $e\le1$ and $ef=0$ since two members with a common subscript already have a common neighbor in $S$.

**Theorem on paper.** For every such $S$,
$$
 \widetilde\lambda_S\ \le\ 5g+f+j+e+\sum_{a\in I,\ b\in J}(h_{ab}-1)
 \ \le\ 17.
 \tag{G}
$$

**Proof.** First change $X\in M$ by rotations until $X_{S,S}=0$. Only the four entries $X_{ab}=-X_{x,d_{ab}}$ are at issue. On the sites at $x$ the rotations give edge differences on the [pairing cycles](#pairing-cycles-and-prisms). Restricted to $D$ these differences span all coordinates unless a full cycle lies in $D$, which can only be the four edges counted by $f=4$. Thus at most $g$ conditions on the class suffice. All the choices here and below can be made linearly, by taking a section on the image of each linear map. Bounding the number of additional scalar conditions on any such section bounds the codimension in the quotient.

Again take $W$ supported on edges off $S$, zero on every edge whose endpoints share a neighbor in $S$. The equations are (F) with $i\in S,\ t\notin S$, and there is nothing to check for $t\in U_i$.

1. For the edge $xa$ the matching between $P_x,P_a$ prescribes weights with consistent signs. The equations for $x$ on $D$ are already satisfied because both common neighbors are in $S$. For $a,\bar a$ there is a matching between all twelve points of $U_a,U_{\bar a}$. Again the two prescriptions for each match agree. A match with a common subscript in $D$ has forbidden weight and costs one zero condition. A match between two members of $D$ with disjoint subscripts occurs twice and costs one equality. This accounts for at most $f+j$ conditions. All equations with $t\in D$ are now satisfied, since each missing leaf has its mate at $t$. All permissible weights between $D$ and the private points are now fixed as well. A private leaf label absent from the subscripts is the mate of a subscript, and no member of $P_x$ sees $D$.
2. For $a,b$ in different pairs, the residual demands at $P_b$ for row $a$ and at $P_a$ for row $b$ are the signed incidence equations on $H_{ab}$. Their total sum is zero. Indeed
$$
 \sum_{q\in U_b}X_{a q}+\sum_{p\in U_a} X_{b p}=0
$$
by $(LX)_{ab}=0$ and $X_{S,S}=0$. The assigned weights cancel from this sum by skew symmetry, and the demands on $D$ have been met. A solution exists exactly when the sum is zero on each component, hence costs at most $h_{ab}-1$ further equations.
3. At each $o\in O$ every $i\in S$ has two common neighbors with $o$. A weight from $P_i$ supplies coordinate $i$ alone, and one from $d_{ab}$ supplies $a,b$ with the same sign. The row at $x$ is independent. A dependency on the leaves has zero coefficient at each leaf seeing a private supplier. Each remaining leaf with nonzero coefficient must have both of its double suppliers present, and both opposite coefficients are its negative. This propagates around the four-cycle, giving precisely one dependency if all four double suppliers occur and none otherwise. Hence the cost is at most $e$.

We now correct divergence. Each $d\in D$ has at least eight neighbors in $O$. Besides two in $S$, it has at most two mates in the neighborhoods of its two subscripts and one match for each of the other two leaves. Of the neighbors in $O$ at most $1+1+2$ also see another point of $D$, by common-neighbor counts. Choose one that sees $d$ alone among $D$. At this point change the weight from $d$ freely and compensate from one private point at each subscript. Thus we can set every divergence on $D$ to zero.

The total divergence on each $P_i$ is now zero by summing (F) and using centering. Transfers through $O$ are available between any two points in $P_i$ with a common neighbor there. At $x$ the transfer graph is the complete graph minus mates. At a leaf $i$, a point $p\in P_i$ has at least six neighbors in $O$. It sees $i$, one mate in $U_i$, one point of $P_x$, one match in $U_{\bar i}$ and at most two points for each leaf on the other axis. At most two of the six or more transfers would use $D_i$, since $p$ and each such double point already share $i$. The remaining partners in $P_i$ are distinct. Hence the transfer graph on ten points has minimum degree four. It is connected unless it is two copies of $K_5$.

In the latter case every $p\in P_i$ must share a neighbor in $O$ with each of the two points of $D_i$. Therefore no $p$ is adjacent to either, and the two points of $D_i$ are mates. Each of them sees ten distinct points of $O$, leaving only two neighbors outside $S\cup O$. For $d_{ib}$ one is $d_{i\bar b}$. Its mate in $U_b$ and its match in $U_{\bar i}$ must coincide, hence must be $d_{\bar i b}$. Doing this for both subscripts on the other axis gives at least three edges in $D$ with a common subscript at their ends. This forces $g=1$. At most $4g$ further scalar conditions therefore suffice to make every private divergence zero. The graph on $O$ has minimum degree at least four since each of its vertices has at most $2|S|$ neighbors outside. It is connected as before, so all remaining divergence can be removed.

To evaluate the bound, the graphs $H_{ab}$ have maximum degree two and no four-cycle, since two private points on the same side already share a leaf. Thus $c_{ab}\le3$. With $j_{a\bar b}$ indicating the edge $d_{a\bar b}d_{\bar a b}$,
$$
 l_{ab}=20-|E(H_{ab})|=2-f_a-f_b-j_{a\bar b},\qquad
 \sum_{a,b} l_{ab}=8-2f-2j.
$$
Indeed every point of $P_a$ has two neighbors in $U_b$. The point $d_{ab}$ contributes one contact to $P_a$ unless $f_a=1$, and $d_{\bar a b}$ contributes its match unless it is taken by $d_{ab}$ or $d_{a\bar b}$. These two exceptions are indicated by $f_b,j_{a\bar b}$ and cannot occur together. This proves the formula. Thus the first bound of (G) is
$$
 5g+4-f-j+e+\sum_{a,b}c_{ab}\le17
$$
using $f=4,e=0$ if $g=1$, and $e\le1$ otherwise. $\square$

### Rotations preserving the central block

**Sharpening of (G).** With the same hypotheses, for every two triangles through one vertex,
$$
 \boxed{\widetilde\lambda_S\le8.}
 \tag{H}
$$
In this argument a rotation may change a column outside its five central entries. We only require the rotations to preserve $X_{S,S}=0$ before solving (F).

**The remaining rotations on private points.** Join the two ends of each mate pair lying entirely in $P_a$ or entirely in $P_b$ to the graph $H_{ab}$, and write $d_{ab}'$ for the number of components of the resulting graph. These extra edges encode rotations on triangles containing a leaf and two private points. Call the sum of residual demands in step 2 of (G) on a component of $H_{ab}$ its component sum. Varying the rotation at $a$ on a private pair $p,r$ changes this vector of sums by twice the difference of the component vectors of $p,r$ up to sign.

Indeed set $K_{ap}=1,K_{ar}=-1$ and complete the skew cycle. For each of the two contacts of $p$ in $U_b$, the contribution to the component of $p$ is $-1$. A private contact $q$ gives $[A,K]_{a q}$ the contribution $-1$. A double contact can only be $d_{\bar a b}$, since $p$ already has mate $r$ in $U_a$. In that case subtracting the assigned weight $[A,K]_{\bar a,p}=1$ gives the same contribution. The signs for $r$ reverse. The rotation has no effect on a pair missing leaf $a$, or on the conditions counted by $g,f,j,e$. For the last assertion when $e=1$, all the suppliers at the affected point for leaf rows belong to $D$.

It follows from incidence rank that for a given $a,b$ the rotations have rank $h_{ab}-d_{ab}'$ on the component sums. Write $r$ for their simultaneous rank. The four pairs are the union of two matchings. Within either matching the variables are disjoint, so
$$
 2r\ \ge\ \sum_{a,b}(h_{ab}-d_{ab}').
 \tag{I}
$$

**Components made only of cycles.** Such a component after adding the mate edges contains at least five points of each side. To see this, on side $P_a$ there is at most one point of the cycles without a private mate. If $f_a=0$, the private mate of $d_{ab}$ has lost a contact to $P_b$, hence lies on a path. Only the mate of $d_{a\bar b}$ could be left. If $f_a=1$, every mate is private. A six-cycle has three points on each side and any two on one side share a point on the other. They cannot be mates since they already share the leaf. This excludes size three. At size four all mates are internal by parity. More generally, suppose $k$ points on each side form a union of cycles closed under mates. Together with $a,b$ they induce a set $W$ with $2k+2$ points, $5k$ edges and degrees $k,k,4,\ldots,4$. For each outsider let $s_v=|N(v)\cap W|$. Counting contacts and then pairs of contacts gives
$$
 \sum_{v\notin W}s_v=28+18k,\qquad
 \sum_{v\notin W}\binom{s_v}2
 =2\binom{2k+2}2-5k-2\binom k2-12k=3k^2-10k+2 .
$$
Since $\binom{s_v}2\ge s_v-1$, we obtain $3k^2-30k+71\ge0$, excluding $4\le k\le6$. In particular two components made only of cycles are impossible. They would require at least ten vertices on either side, leaving no paths, and an odd side of size five is impossible with all mates private. In the case $l_{ab}=0$ one has $f_a=f_b=1$ by the formula for $l_{ab}$ and the exclusion of simultaneous edge types. Therefore
$$
 d_{ab}'\le l_{ab}+1 .
$$

We next prove
$$
 h_{ab}+d_{ab}'\ \le\ 4+l_{ab}+2\epsilon_{ab},
 \tag{J}
$$
where $\epsilon_{ab}=1$ only if $l_{ab}=2,\ d_{ab}'=3,\ c_{ab}\ge2$, and is zero otherwise. For $l_{ab}=0$ this follows from $c_{ab}\le3$. For $l_{ab}=1$ the only concern would be three cycles and a separate path. They would use eighteen points and two points respectively, so the path is a single edge. If one side has all mates private, its endpoint joins a cycle by its mate. Otherwise $f_a=f_b=0$ and $j_{a\bar b}=1$. The endpoints are the two private mates of $d_{ab}$. They cannot be adjacent since they belong to different pairs in the neighborhood of that point. For $l_{ab}=2$, three cycles would leave two isolated points, one on each side. They have no private mates since each sees $d_{ab}$, so $d_{ab}'=3$. This proves (J).

**Separate paths.** Suppose $\epsilon_{ab}=1$. Write $d=d_{ab}$, $d'=d_{\bar a b}$, $d''=d_{a\bar b}$. Then $f_a=f_b=j_{a\bar b}=0$. In $P_a$ the two missing contacts with $P_b$ occur at the mate $p_0$ of $d$ and the match $p_1$ of $d'$ into $U_a$. These may coincide. Use $q_0,q_1$ in the same way for $P_b$, with $d''$ replacing $d'$. There are three components after adding mates and only two paths. At most one component consists solely of cycles, so exactly one does, and the paths are in distinct components. At least six points on each side are used by cycles.

We claim that the paths separate $p_0$ from $q_0$. Otherwise one path joins these vertices and has at least two points on each side, since $p_0,q_0$ cannot be adjacent. The second joins $p_1$ to $q_1$, with at most two points per side. Neither path can be joined to another cycle by the mates in this case. Indeed a component made of cycles uses at least five points per side, the two paths use at least three, and a further cycle would require three more. If the second path uses two per side, the two points on each side have a common neighbor on the path and cannot be mates. Yet at most one lacks a private mate on either side, since $p_0,q_0$ are on the first path. If there is one, $p_1$ must be the mate of $d''$ and $q_1$ the mate of $d'$. These two points would have both $d',d''$ as common neighbors, impossible for an edge. This proves the claim.

The component sum for the path containing $p_0$ is unchanged by all private rotations. There is one further variable for each pair with $\epsilon_{ab}=1$. Take the two rotations on $a,d,p_0$ and $b,d,q_0$, oriented to have $K_{ad}=s_{ab}, K_{bd}=-s_{ab}$ and zero entries at $x$. These preserve $X_{S,S}=0$. Their joint map to the indicated path sums for all such pairs is invertible over the rationals. We give the parity check, including the contributions at the ends of the paths.

Let $K$ be a sum of these skew cycles. Write $u_{it}=K_{it}$ for a leaf $i$. At each $d_{ij}$ one has $u_{i,d_{ij}}+u_{j,d_{ij}}=0$. On a path component, group the contributions to its sum from the private weights $u_{ap},u_{bq}$. A private neighbor contributes the negative of that weight through the opposite row. For $p\sim d$ there is also $K_{dp}=u_{ad}=-u_{ap}$ in $[A,K]_{bp}$ and the term $-u_{bd}$. For $p\sim d'$ subtract the previously allocated weight
$$
 [A,K]_{\bar a,p}=u_{ap}-u_{\bar a,d'}
$$
and include $-u_{bd'}$ from row $b$. Thus every private weight contributes $-2$ times itself using both contacts. The remaining contributions from the $P_a$ side are $-u_{bd}$ at $p_0$ and $u_{\bar a,d'}-u_{bd'}$ at $p_1$, with both included in case of coincidence. The latter is even for integer weights. The $P_b$ side is symmetric. Modulo two a component sum therefore changes by $s_{ab}$ times the number of $p_0,q_0$ on it. On the chosen paths this matrix is the identity modulo two. In particular these sums can all be set to zero with no condition on the class. Their formulas need only the prescribed private matches, so one may impose the $f+j$ conditions on the adjusted representative afterwards.

**The nongrid case.** Put $b_0=\sum\epsilon_{ab}$. Using (I), (J), and the $b_0$ additional independent adjustments, the cost of the component sums is at most
$$
 \sum(h_{ab}-1)-r-b_0
 \ \le\ \frac12\sum(h_{ab}+d_{ab}'-2)-b_0
 \ \le\ 8-f-j .
$$
If $e=1$ the indicators $\epsilon_{ab}$ cannot involve three cycles, since $d,d'$ already share $b$ and the exterior point, so they cannot have an isolated $p_0=p_1$ as well. Each positive $\epsilon_{ab}$ therefore needs only $1$ in place of $2$ in (J). With $b_0>0$ the last upper bound improves by at least $1/2$, hence by one by integrality. With $b_0=0$ and $e=1$ one may directly remove the exterior condition. Here $f=0$, so choose the two rotations at any $d$ as above. At the exterior point seeing all four double points, the difference between the sums of the two leaf rows on the two axes changes by $-2s_{ab}$. First kill this difference, then impose the $j$ conditions and the component sums using the private rotations. Consequently $f+j$ and any exterior cost included, at most eight conditions suffice when $g=0$.

**The grid case.** Suppose $g=1$. The nine points $S\cup D$ induce a grid and each outsider has precisely one contact with it. Indeed no pair inside needs an additional common neighbor and there are ninety outgoing edges. The starting cost is one on $X_{S,S}$. For the four forbidden matches counted by $f$ only three more conditions are needed. Orient the four-cycle on $D$, putting weight one along it and completing each edge to the skew cycle through its common leaf. The two incident weights at each $d$ from leaves sum to zero. This change preserves $X_{S,S}=0$ and has a nonzero effect on the four conditions. Specifically if $d=d_{ab}$ points to $d'=d_{\bar a b}$, then the entry of $[A,K]$ at $(\bar a,d)$ is
$$
 K_{ad}+K_{d'd}-K_{\bar a,d'}=-3 .
$$

Here $h_{ab}=c_{ab}\le3$ and $d_{ab}'=1$. If $\sum h_{ab}\le11$, (I) makes the remaining cost of component sums at most $\lfloor(11-4)/2\rfloor=3$. If all four counts are three, each graph has cycles of lengths $6,6,8$. The two-dimensional space of equations from each pair on the private rotations projects with rank at least one to each of its two leaf variable spaces. Indeed the points of a six-cycle on one side cannot be mates with each other. At least one of the two projections has rank two. Otherwise on either side the three cycle names joined by the mate edges have two components, so the eight-cycle is isolated on both sides. This is the excluded closed case $k=4$. To see that the joint rank is at least five, start with the two pairs in one matching, contributing four. Choose this matching to contain a pair with a rank-two projection at leaf $a$. The crossing pair at its opposite endpoint $b$ projects nontrivially there. The initial matching equations supported on that crossing pair have zero projection to $b$, since having zero projection to $a$ kills the entire initial $ab$ summand. Hence the crossing pair increases rank. Again the cost is at most $8-5=3$.

Finally the possible four costs for disconnected private transfer graphs in (G) reduce to at most one together. For a double point $d_{ab}$, its ten neighbors in $O$ each have one private contact in $P_a$ and one in $P_b$ supplying those leaf coordinates. At each end these ten contacts run bijectively through the private points. Indeed a private point and $d_{ab}$ already share their leaf. Vary the ten weights from $d_{ab}$ with total change zero, compensating at the two private contacts each time. This changes no prescribed row, nor the divergence at $d_{ab}$. On an end with two components of five points the component imbalance varies nontrivially, since five contacts are in each component. Thus each pair gives a space of variations supported on its ends with nonzero projection to each disconnected end. If all ends are disconnected, take the three edges of a spanning tree on the four leaves. Taking one variation per edge with a nonzero value at its child gives three independent changes by elimination from the leaves of the tree. If any end is connected, use it as root of the tree, taking variations only for disconnected children, and the same elimination covers all the required imbalances. This proves the claimed total cost $1+3+3+1=8$ and finishes (H). $\square$

### Consequences for real representatives

As a result, $\dim\widetilde Q_S\ge m-239$ for **every** pair of triangles through one vertex. This is at least 50 unconditionally. The projections of these five vertices into both $E$ and $F$ are independent. Indeed the adjacency matrix on $S$ has eigenvalues $-1,-1,1,(1\pm\sqrt{17})/2$, and the displayed projectors in the [linear algebra section](#linear-algebra-used-throughout) are positive definite on $S$, using $\|2J_S/11\|=10/11$.

If $m\ge551$, each such choice gives at least 312 independent classes. In any linear choice of their representatives with those five columns zero one can force mixed block rank at most **26** over the complex numbers even after twelve further polynomial equations through zero, since
$$
 (49-26)(39-26)+12=311.
$$
Over the reals the [parity lemma](#when-the-witness-can-be-real) applied to $B^t$ gives the following. Each row allows any linear choice of vanishing representatives for the entire indicated image, followed by the indicated number of arbitrary homogeneous linear conditions.

| Hypothesis | Columns | $n,a$ | Values $d_i$ | $h$ | Rank at most | Extra conditions |
|---|---|---|---|---:|---:|---:|
| $m\ge450$ | Any two triangles through one vertex | $39,49$ | $24,25,32,\ldots,38$ | 183 | 30 | 27 |
| $m\ge551$ | Any triangle | $41,51$ | $28,\ldots,40$ | 299 | 28 | 20 |
| $m\ge551$ | Any two triangles through one vertex | $39,49$ | $24,\ldots,28,32,\ldots,38$ | 279 | 27 | 32 |
| $m\ge551$ | Any two triangles through one vertex | $39,49$ | $24,\ldots,29,32,\ldots,38$ | 311 | 26 | 0 |

For $a=49$ the exponents involved are $16,17,32,33$. The rows starting at 24 eliminate the coefficients starting at index seven in descending order, and rows 32 through 38 then eliminate the first seven in ascending order. For $a=51$ the exponents are $16,17,18,19,32,33,34,35$ in the relevant range. Rows 28 to 31 eliminate the last four coefficients starting with the last, and rows 32 through 40 eliminate the first nine. This proves the required parity. Every witness represents a nonzero class. The representatives here are in $\widetilde M$, so the minimum-rank statements for $M$ and $M_*$ cannot simply be applied to them.

### A lower limit on rank with free edge entries

**Theorem on paper.** Even over $\mathbb C$, no member of $\widetilde M$ has mixed block rank one. Thus the real rank-26 witness above has rank between two and 26. The next rank occurs in $\widetilde M$ on triangle rotations.

**Proof.** Suppose $B=f g^t$ with $Af=-4f,\ Ag=3g$ and both vectors nonzero. The zero diagonal of $X=B+B^t$ makes their supports disjoint. Take any connected component $R$ of the support of $f$ and any component $S$ of the support of $g$. Throughout this proof $R,S$ refer only to these two vertex sets. At a nonedge $iu$ with $i\in R,\ u\in S$, the entry $f_i g_u$ is nonzero. The square sign forces one of the common neighbors to belong to $R$ and one to $S$, since each is adjacent to both endpoints. At a crossing edge the third vertex of the triangle also belongs to one of these sets. Indeed $LX=0$ at the edge reduces to zero sum on the triangle by cancellation on the squares. Say the edge has type $R$ or $S$ according to the set containing the third vertex. In the first case that vertex has value $-f_i$, and in the second it has value $-g_u$.

**Transport along an internal edge.** Suppose $i,v\in R$ are adjacent. For each neighbor $u$ of $i$ in $S$, pair it with the same vertex if $u\sim v$, and otherwise with the second common neighbor $w$ of $u,v$ besides $i$. In the second case $w\in S$ and $f_v g_u=-f_i g_w$. The reversal interchanges the assignments, so this is a bijection between the neighborhoods in $S$. Consequently every point of $R$ has a common number $k>0$ of neighbors in $S$. Positivity follows also from the rule for nonedges. Moreover the multiset
$$
 \{g_u/f_i:u\in S,\ u\sim i\}
$$
is negated on passage from $i$ to $v$, including the shared-neighbor case. The symmetric statement holds on $S$, with a common number $l>0$ of neighbors in $R$.

**The two possible degrees.** Write $a_i,b_u$ for the degrees inside $R,S$. At a crossing edge the matching on the remaining twelve neighbors at either end takes internal neighbors to internal neighbors. In fact for a neighbor $v\in R$ of $i$ off the triangle, the preceding square condition puts its match in $S$, and the converse follows in the same way. Hence $a_i=b_u+1$ at type $R$ and $a_i=b_u-1$ at type $S$. Also
$$
 |S|=\sum_{u\sim i,\ u\in S} b_u+\#\{\text{crossing edges of type }R\text{ at }i\}
     =k a_i+\#\{\text{crossing edges of type }S\text{ at }i\}.
$$
For the first equality count two-step walks from $i$ through $S$ to $S$. Every vertex of $S$ occurs once except the neighbors on edges of type $R$. Similarly $|R|=l b_u+\#\{\text{crossing edges of type }R\text{ at }u\}$. By counting crossing edges, the number
$$
 d=|R|/l=|S|/k
$$
lies in both intervals $[a_i,a_i+1],[b_u,b_u+1]$ at a crossing edge. They meet at a single integer. Thus at every crossing edge the internal degrees are $d,d-1$ in the order putting the larger degree on the type of the edge. In particular every vertex has only one type of crossing edge. At a vertex of maximum $|f_i|$ in $R$ the equation $Af=-4f$ forces $a_i\ge4$, so $d\ge4$.

**The size obstruction.** Let $z$ be the fraction of crossing edges of type $R$. By the constant crossing degrees, the average internal degrees are $d-1+z,d-z$. Set $\alpha=d-4+z,\ \beta=d-3-z$. Testing $3I-A+J/9=7P_F$ on the two normalized indicators gives
$$
 \begin{pmatrix}
 dl/9-\alpha & (d/9-1)\sqrt{kl}\\
 (d/9-1)\sqrt{kl}&dk/9-\beta
 \end{pmatrix}\succeq0 .
$$
By its determinant and Cauchy's inequality applied to the two summands in each diagonal total $dl/9,dk/9$,
$$
 \left(\frac d9-\left|1-\frac d9\right|\right)\sqrt{kl}
   \ \ge\ \sqrt{\alpha\beta}\ \ge\ \sqrt{(d-4)(d-3)} .
 \tag{K}
$$
This excludes $d=4$. For $d\ge5$ both $k$ and $l$ are even. For instance, if any crossing edge has type $S$, then at its $R$ endpoint all $k$ neighbors in $S$ are paired in triangles. Otherwise the induced graph on $R$ is $d$-regular and cannot be bipartite, since alternating signs would give adjacency quotient $-d<-4$. Transport around an odd cycle shows that the multiset of nonzero complex ratios is invariant under negation, so again $k$ is even. Interchanging the roles proves the same for $l$.

Write $t=k+l$. By (K),
$$
 dt\ge\frac{18d\sqrt{(d-4)(d-3)}}{2d-9}>84 .
$$
Indeed the square root exceeds $d-18/5$ for $d\ge5$, and $15d^2-194d+630>0$. On a crossing edge the two total degrees within $R\cup S$ add to $2d-1+t\le28$, hence $t/2\le14-d$ by parity. If $t/2\le13-d$, then $dt\le2d(13-d)\le84.5$, impossible for an integer bigger than 84. Therefore $t/2=14-d$.

Count edges out of $R\cup S$. Their number is
$$
 d\big((14-d)t-2kl+l(1-z)+kz\big)
 \ \ge\ d\left(\frac{(k-l)^2}{2}+\frac{t-|k-l|}{2}\right)
 \ \ge\ \frac{dt}{2}.
$$
It is at most $14(99-dt)$, giving $dt<96$. As $dt=98-2(d-7)^2$, either $d=5$ or $d\ge9$. At five the left side of (K) is at most $(t/2)/9=1$ but its right side is at least $\sqrt2$. At nine or above the left side is at most $14-d\le5$ and the right side is at least $\sqrt{30}$. This contradiction proves the claim. $\square$

## Removing columns of periods

There is a second use of the two triangles. This time the auxiliary edge weights are **symmetric** and a single compatibility check over all four pairs of leaves suffices. We obtain a loss of at most three dimensions of periods.

Let $C_0$ be the centered symmetric matrices commuting with $A$, vanishing on the diagonal and edges, and **equal** on opposite square diagonals. Write $\mathcal Z_0$ for the centered symmetric matrices supported on the diagonal and edges, and put
$$
 \widehat C=C_0+L\mathcal Z_0,\qquad
 \widehat H=L\mathcal Z_0,\qquad LZ=AZ+ZA+Z.
$$
Every member of $\widehat C$ commutes with $A$ by the adjacency equation. On a nonedge $LZ$ is the sum of the four side weights of the square. For $Z\in\mathcal Z_0$ the diagonal of $LZ$ is minus the diagonal of $Z$. On an edge $ij$ of a triangle $T$,
$$
 (LZ)_{ij}=Z_{ii}+Z_{jj}+\lambda_T,\qquad
 \lambda_T=\sum_{uv\text{ edge of }T}Z_{uv}.
$$
Hence $C_0\cap\widehat H$ consists of the shifts of thin edge weights, those of sum zero at vertices and triangles. Thus $\widehat C/\widehat H$ is the [period quotient](balanced_periods.md) of dimension $p=m+k-298$. In particular the quotient removes the diagonal and edge freedoms that were added.

**Theorem on paper.** For any triangle the entire quotient has representatives vanishing on the three columns. For every $S$ consisting of two triangles through one vertex, write $\widehat Q_S$ for the quotient image of representatives vanishing on $S$. Then
$$
 \boxed{p-3\le\dim\widehat Q_S\le p .}
$$

For a single triangle start with $X\in C_0$ and use the proof of [the circulation construction](#any-triangle), making the weights symmetric. The matched prescriptions now agree without a minus sign. Transfers at an exterior point still change the two private row sums by opposite amounts. At the end take the diagonal on $O$ to center $Z$, since it does not affect the specified columns of $LZ$.

For two triangles use $x,I,J,P_i,D,O,H_{ab},f,j,g,e$ from [the five-vertex construction](#two-triangles-through-a-vertex). Put $\mathscr H=\bigcup_{a\in I,b\in J}H_{ab}$ on the forty private **leaf** points and write $h$ for its component count. We will control the cost by $h$, with a correction depending on the paths in the four separate graphs.

### Prescribing the entries at the center

Start with $X\in C_0$. We seek $Z$ as above with $(LZ)_{it}=X_{it}$ for $i\in S$. In each step $Z$ denotes the partly assigned matrix, with remaining weights to be filled. Set the diagonal to zero at $S$ and put weight $c$ on the edge in $I$, $-c$ on the edge in $J$, and $-c/2,+c/2$ on the edges from $x$ to $I,J$ respectively. This gives zero sums on the central triangles and at $x$. Set the edges from $x$ to $P_x$ to zero. On the edges from the two leaves to $d=d_{ab}$ prescribe
$$
 Z_{ad}+Z_{bd}=X_{ab},\qquad Z_{ad}-Z_{bd}=\eta_d .
$$
Here $a\in I,b\in J$, and this order is retained in defining $\eta$. Complete the row sums at the leaves to zero by choosing $Z_{ip}$ on private points $p\in P_i$. Thus one can still vary these ten weights by an arbitrary vector of sum zero per leaf. All entries on $S\times S$ and from $x$ to $D$ are correct.

For triangles through one vertex of $S$ choose the remaining edge for triangle sum zero. The only exception allowed is when $g=1$, in which case use a common triangle sum $\lambda$ on the four triangles containing an edge of $D$. Set the diagonal to zero on all private points and to $-\lambda$ on $D$, taking $\lambda=0$ if $g=0$. This gives the prescribed edge entries of $LZ$ incident with $S$. The edge formula used here does not require the unfinished row sums to vanish. The diagonal entries of $LZ$ at $S$ are already zero by the row sums there.

For the matching edges from $P_x$ to a private leaf set, and between mate wings, fill their weights by the sums around the corresponding squares. As before, consistency under reversing a match follows from the sign rule, here with equal entries. At the exceptional matches the following equations remain.

* For an edge $dd'$ with $d=d_{ab},d'=d_{\bar a b}$ the required value is
$$
 X_{\bar a,d}=c+\lambda+\eta_d+\eta_{d'}.
$$
For an edge from $d$ to $d_{a\bar b}$ it is $X_{\bar b,d}=-c+\lambda-\eta_d-\eta_{d_{a\bar b}}$.
* For a diagonal edge $d d'$ with $d'=d_{\bar a\bar b}$ its two prescriptions agree precisely when
$$
 X_{\bar a,d}-X_{\bar b,d}=2c+\eta_d+\eta_{d'} .
$$
* At any $o\in O$ take the remaining weights from its private and double neighbors by the supplier equations in step 3 of (G), subtracting the already chosen edges from $S$. If it sees all of $D$, the single required compatibility is
$$
 \sum_{a\in I}X_{ao}-\sum_{b\in J}X_{bo}=\sum_{d\in D}\eta_d .
$$

These equations are always soluble. For $f>0$ we have $j=e=0$. With fewer than four edges the pair sums on a forest are independent. In the four-cycle the only consistency relation is equality of the two sums on opposite edge pairs after solving for $\eta_d+\eta_{d'}$. The parameter $\lambda$ has opposite signs on the two pairs, so this fixes it and the pair sums can be realized. For $f=0$ there are only disjoint diagonal pairs and possibly the total sum. If both pairs and the total are prescribed, vary $c$ to make the two pair sums add to the total. The leaf row sums can always be completed again. This proves that none of these exceptional matches costs a dimension.

### A single graph for the four pairs

The residual equations for each $a,b$ on the unassigned edges of $H_{ab}$ are now unsigned demands at their two endpoints. Use the difference of the sums on its two sides as the component condition. As in (G), the total difference is zero, this time by commutation. More explicitly, $X-LZ$ commutes with $A$ on the entry $ab$ even before centering away from $S$, because $[A,LZ]=2[J,Z]$ and both row sums of $Z$ at $a,b$ vanish. All the demands at double points have been met.

Changing the ten weights from $a$ to $P_a$ by a sum-zero vector $u$ changes the component conditions in both graphs at $a$ by the signed sums of $2u_p$ on the components. To see the coefficient, each $p$ has two contacts with $U_b$. A private contact $q$ changes the side weight contribution to $(LZ)_{a q}$ by $u_p$. A contact with $d_{ab}$ changes $Z_{p,d_{ab}}$ by $-u_p$ by the triangle sum. A contact with $d_{\bar a b}$ changes $Z_{p,d_{\bar a b}}$ by $-u_p$ by its match at $\bar a,p$. In both latter cases the change is read on the other side of the component difference. This proves the coefficient including possible isolated vertices. The same calculation holds at $b$ with reversed sign. These variations preserve all exceptional equations above. Private suppliers at $O$ may be retaken after the variations.

Here is a bound for the dimension left by these adjustments. A functional on the demands amounts to a function $w_{ab}$ constant on each component of $H_{ab}$, modulo constants on the whole pair. To annihilate every private adjustment, the two functions incident at each leaf must add to a constant on its ten points. Shift each $w_{ab}$ by a constant so that these sums are zero at three of the four leaves. This is possible by solving along the four-cycle of leaf names. The fourth sum is then a scalar $t$. If $t=0$, alternating the signs of the four functions gives one function constant on each component of $\mathscr H$, modulo a global constant. Thus the remaining cost is at most $h-1$, with at most one extra condition if $t\ne0$ is possible.

To see when this extra condition can occur, order the leaf names cyclically, alternating the axes. At a private point record the value of the function on the forward pair. Passing across an edge to the next leaf changes this value to its negative, plus the leaf sum at the new point. Four consecutive forward steps thus translate the value by $t$ or $-t$. Any closed walk with nonzero winding around the four leaf names forces $t=0$. Reversing a step uses the inverse transformation, proving this for walks with either direction of traversal.

### The number of components

For a component of $\mathscr H$ let $n$ count its points and $s$ count all its path components in the four separate pair graphs, including isolated points in those graphs. Then
$$
 2s=\sum_{p\ \text{in the component}}(4-\deg_{\mathscr H}p),\qquad
 \sum s=8-2f-2j .
$$
No point is isolated in $\mathscr H$. A private point at $a$ loses at most one of its four contacts to its mate in $D_a$ and at most two to double points with subscript $\bar a$. There is also no component consisting of a single edge $p q$ with $p\in P_a,q\in P_b$. Both ends would need to lose all three contacts. They would both see $d_{\bar a\bar b}$. Then $p$ could not see $d_{a\bar b}$ since $q$ sees it and the edge has only one common neighbor. Likewise $q$ could not see $d_{\bar a b}$. They would therefore both see $d_{ab}$, a contradiction.

Each component meets at least three leaf sets. In fact if it meets only $P_a,P_b$, the two other pair graphs meeting these sets each lose two contacts per point in the component on the occupied side, with at most two lost on that side in the entire graph. That would give a single edge. Consequently each of the four pair graphs has vertices in the component. A pair with no path there must use at least three vertices on each side for a cycle. Therefore
$$
 n+\tfrac94s\ge12 .
$$
For $s\le1$ at least three pairs have cycles, covering all four leaf names with at least three points each. For $s=2$ two such pairs cover at least three names. For $s=3$ there is still a cycle of length at least six. For $s\ge4$ use $n\ge3$. Summing gives $12h\le40+18=58$, hence $h\le4$.

If $t\ne0$ is possible then each component lifts to a graph on integer levels, with levels reducing modulo four to the leaf names and forward steps adding one. This follows by assigning levels along paths, since every closed walk has zero winding. Each nontrivial component loses at least two contacts at its lowest level and two at its highest, so $s\ge2$. Equality requires a single point at each extreme, all other contacts present. If there are intermediate levels the neighbors of the bottom point cannot have two contacts to that single point. With just two levels the component would be a single edge. So $s\ge3$, whence $h\le2$. In particular the cost in all cases is at most three. In the grid case $s=0$ everywhere, so $h\le3$ and the cost is at most two.

After setting the component sums correctly, solve the unsigned edge demands on each bipartite component. To center $Z$, let $r=Z\mathbf1$. At this stage $r_i=0$ on $S$, and $(A+15I)r=(LZ)\mathbf1$ vanishes there by the prescribed columns. The sum of $r$ on each $U_i$ is therefore zero. The same transfers through $O$ as in (G) kill the sums at double points first and then at private points. Symmetry does not change the transfer between two private points since the two weights are varied by opposite amounts at their common exterior neighbor. In the grid case it costs at most one further condition by the [spanning tree argument](#rotations-preserving-the-central-block). Finally use the exterior diagonal to set all remaining row sums to zero. This proves the theorem. $\square$

The implication for the two targets, for every $S$ in the theorem, is
$$
 298+\dim\widehat Q_S-k\ \le\ m\ \le\
 301+\dim\widehat Q_S-k .
$$
Thus $m\ge551$ forces $\dim\widehat Q_S\ge250+k$, and $m\le449$ forces $\dim\widehat Q_S\le151+k$. The representatives in this result need not have zero entries on edges away from $S$. The two thresholds do not settle either test.

## A test for the lower bound at the same triangle

A one-sided version of the mixed equation has more solutions for dimension reasons. We use the [positive block calculation](edge_readings.md#reading-one-eigenspace-first), with extra column conditions on **both** the matrix and its remaining diagonal block. Define
$$
 \mathcal B=\{X\in D:P_E X P_E=0\},\qquad
 Y(X)=P_F X P_F,\qquad
 n_+=\dim\mathcal B-595 .
$$
Here $n_+\ge0$. There are 2079 signs and at most $\binom{55}2-1=1484$ independent equations, because $\langle X,P_E\rangle=0$ on $D$. Every $X\in\mathcal B$ is centered. Indeed $\operatorname{diag}(AXA)=-2X\mathbf1$ by summing the opposite diagonals at each vertex. Taking the diagonal of $49P_E X P_E$ then gives $(19I+2A)X\mathbf1=0$, whose coefficient is invertible. Therefore
$$
 LX=-7Y(X),\qquad Y(X)\in\mathcal F_0
   =\{Y=Y^t:AY=-4Y,\ Y_{ij}=0\text{ on the diagonal and edges}\}.
$$
The zeros follow by cancellation of the opposite entries in $LX$ at every edge. Also $\ker(Y|_{\mathcal B})=M$.

For a triangle $T$ put
$$
 \mathcal B(T)=\{X\in\mathcal B:X e_i=Y(X)e_i=0\ (i\in T)\},\qquad
 \nu_T=\dim Y(\mathcal B(T)).
$$
The two sets of zero columns say equivalently that $X$ kills $e_i$ and $Ae_i$ for each $i\in T$. In particular these matrices kill the three wing indicators as well. Unlike $X$, the matrix $Y(X)$ need not have opposite signs across squares.

**Theorem on paper.** The triangle selected in the [triangle theorem](#three-zero-columns-at-once) can be taken to satisfy
$$
 \boxed{m\ge453+n_+-\nu_T.}
$$
In particular $\nu_T\le3+n_+$ at this triangle would give the lower target. If $m\le449$, at least $4+n_+$ linearly independent negative blocks survive **with lifts having the same three zero columns**. Only this implication is established.

**Proof.** The column cost in $\mathcal B$ at any triangle is at most 213 since the three readings use only signs and centering. Each $Y e_i$ belongs to $F_{N[i]}$, of dimension 30. Thus
$$
 \dim\mathcal B(T)\ge595+n_+-213-90=292+n_+,\qquad
 \dim M_T=\dim\mathcal B(T)-\nu_T .
$$
In the triangle proof every upper estimate for $\lambda_T$ used the rank cap 213 on $M$. The proof in fact gives $213-\operatorname{codim}_R R_T\le52$ for the selected triangle. Hence $\operatorname{codim}_M M_T\ge161$ there. Adding proves the bound. $\square$

The precise balance at the selected $T$ uses the nonnegative numbers
$$
 a_T=\dim\mathcal B(T)-292-n_+,\qquad
 b_T=213-\operatorname{codim}_M M_T\le52 .
$$
Then
$$
 m=505+n_++a_T-\nu_T-b_T,\qquad
 450\le m\le550\iff -45\le\nu_T+b_T-a_T-n_+\le55 .
$$
The lower test discarded both $a_T$ and $52-b_T$. It does not assume surjectivity of the column maps.

If $m\le449$, we can also prescribe two homogeneous linear equations on $Y$ and still obtain a nonzero **real** $Y=Y(X)$ in this family with at most twenty positive and at most twenty negative eigenvalues. On $F_T$ the matrices have order 41. Choose a real two-plane of surviving matrices and join one member of its unit circle to its negative along the circle. The middle eigenvalue is continuous by the min-max characterization and changes sign or is already zero. The resulting block has rank at most forty. This statement concerns the symmetric negative block, independently of the real rank bound for the rectangular mixed block.

### A second necessary condition for failure of the lower target

Without asking the lift $X$ to vanish on $T$, one can force more zeros on $Y$. Let $I_-=Y(\mathcal B)$. If $m\le449$, then $\dim I_-\ge146+n_+$. At **every** $x$ and every triangle $T$ through it,
$$
 \dim\{Y\in I_-:Y_{N[x],N[x]}=0,\ Y e_i=0\ (i\in T)\}\ \ge\ 8+n_+ .
$$
At **every pair** $x,y$ there are at least $6+n_+$ independent members vanishing on both principal blocks $N[x],N[y]$.

To check the count, the block on $N[x]$ of any $Y\in\mathcal F_0$ is given by 84 entries on nonmate pairs. Their fourteen sums vanish by $AY=-4Y$ on the edges at $x$. These sums are independent by connectedness and an odd cycle, giving a cost of 70. This proves the assertion for two neighborhoods. After imposing one block, killing $Y e_x$ costs at most 30. Each of the two remaining columns at $a\in T\setminus\{x\}$ lies in $F_{N[x]\cup N[a]}$, of dimension 19. Thus the cost is at most $70+30+2\cdot19=138$.

For the last dimension, the 27 vertices of $N[x]\cup N[a]$ are $T$ and the two wings $U_x,U_a$. A vector $w$ supported there and orthogonal to $F$ satisfies $(3I-A+J/9)w=0$. On the two wings, projection to the subspace centered on each wing removes all terms from $T$ and $J$. Their induced adjacency has degree two and preserves this subspace. Thus the centered part of $w$ there is zero. At an exterior vertex of $T$, the adjacency sum is twice the sum of the two wing constants. At a vertex of the third wing it is the sum of those two constants plus the entry on the third root. Comparing fixes that entry. More directly, subtract multiples of $(4I+A)e_x,(4I+A)e_a$, both orthogonal to $F$, to kill the constant entries on the two wings. A vector remaining on $T$ alone must vanish by independence of its negative projections. The kernel therefore has dimension two, the projection rank is 25 and the vanishing space has dimension $44-25=19$.

### Real ranks on the lower side

In [Friedland and Krattenthaler, §1, (1.4)–(1.5) and Theorem 3.1](https://www.sciencedirect.com/science/article/pii/S0024379507001693), the symmetric rank locus of corank $q$ in order $n$ has odd degree if $n\equiv\pm q\bmod 2^{\lceil\log_2(2q)\rceil}$. In that case any real space of dimension greater than $\binom{q+1}2$ contains a nonzero matrix of corank at least $q$. We apply this to the negative blocks, which are symmetric.

If $m\le449$, choose **any** triangle $T$. Requiring $Y e_i=0$ on $T$ leaves at least $146+n_+-90=56+n_+$ dimensions in $I_-$. Restrict to $F_T$ and use $n=41,q=9$. Then $41-9=32$ and the threshold is 46. So a real $Y\ne0$ of rank at most **32** exists even after $10+n_+$ further homogeneous linear equations. Here the lift need not have zero columns on $T$.

A different choice allows a pinned lift. For **any** edge $xy$, require $Y e_x=Y e_y=0$ and require a lift $X$ with $X e_x=0$. The latter costs at most twenty more dimensions, since a column of the lift is centered on 84 sites and the rotations account for at least 63 of those dimensions. Thus we still have $66+n_+$ dimensions, and $n=42,q=10$ needs just 56. This gives rank at most 32 with the same allowance of further equations and with $X e_x=0$. In particular the resulting $Y$ has $12$ or more independent null vectors in $F$, and $X$ kills both $e_x$ and $Ae_x$.

There is also a mixed block test independent of the value of $m$. For the selected triangle with rotation rank at least 161,
$$
 \dim(\mathcal B(T)/R_T)\ge292+n_+-(231-161)=222+n_+ .
$$
Choose any real complement and apply the [real lemma](#when-the-witness-can-be-real) to $B^t:F_T\to E_T$ for $B=P_F X P_E$. If the map from the complement to these blocks has a kernel, a nonzero kernel element already works. Otherwise use $k=10$, $d_i=28,32,33,\ldots,40$. The index is $h=203$. Row 28 modulo two picks out $b_9$ and the last nine rows are triangular on $b_0,\dots,b_8$ in the notation of the lemma. This forces a nonrotation $X\in\mathcal B(T)$ with $\operatorname{rank} B\le31$, even with $18+n_+$ further homogeneous linear equations on $X$. It may have $Y\ne0$. Proving this last block vanishes is a separate issue from finding the small mixed rank.

### Independent positive forms from grids

Write $g$ for the number of grids. The one-sided dimension obeys
$$
 \boxed{n_+\ge g.}
$$
This is a statement about $\mathcal B$ before the negative block is imposed. That distinction matters for the lower bound on $m$.

For a grid $D_0$ let $v$ be its indicator, $\phi=v-\mathbf1/11$. By [grid closure](grid_tests.md), $Av=3v+\mathbf1$, and $v_i v_j$ is equal on opposite diagonals. Use the pure positive form
$$
 Z_{D_0}=\phi\phi^t-\frac{49}{25}P_E\operatorname{diag}(v) P_E .
$$
On a nonedge $ij$ with opposite $u w$ its entry is
$$
 v_i v_j-\frac{v_i+v_j+v_u+v_w}{25}+\frac3{275},
$$
and its diagonal is $4v_i/25-8/275$. Both formulas follow by expanding $7P_E=4I+A-2J/11$. Hence it annihilates $D$ under entrywise pairing. The dimension of all pure positive forms annihilating $D$ is $1485-(2079-\dim\mathcal B)=1+n_+$. It includes the projector $P_E$.

Suppose $\sum c_{D_0}Z_{D_0}$ is a multiple of $P_E$. The diagonal formula makes $\sum c_{D_0}v_{D_0}$ constant. Therefore $\sum c_{D_0}v_{D_0,i}v_{D_0,j}$ is constant over nonedges. A nonedge belongs to at most one grid, as distinct grids intersect in at most a point or triangle. Some nonedge belongs to no grid. Otherwise every cell at every root is a grid, contrary to the [packing argument](#excluding-six-grids-everywhere). Thus the constant is zero. Evaluating at a nonedge of each grid gives $c_{D_0}=0$, proving the assertion.

### Five zero columns of the lift

Call $\widetilde X=X-[A,W]$ an extended lift of $Y=Y(X)$ when $X\in\mathcal B$ and $W$ is an edge circulation. It has $P_E\widetilde X P_E=0$, $P_F\widetilde X P_F=Y$, and $L\widetilde X=-7Y$. Allowing edge entries preserves both pure blocks. Use $S=\{x\}\cup I\cup J$ as in the [two-triangle construction](#two-triangles-through-a-vertex). Define $I_-(S)$ to consist of $Y\in I_-$ with an extended lift vanishing on columns $S$.

**Proposition.** If the lower target fails, then at every such $S$
$$
 \dim I_-(S)\ge134+n_+\ge134+g.
$$
Moreover for $T=\{x\}\cup I$ and $b\in J$ we have the following simultaneous bounds.

| Additional zeros on $Y$ | Dimension remaining in $I_-(S)$ at least |
|---|---:|
| Columns $T$ | $48+n_+$ |
| Columns $T\cup\{b\}$ | $20+n_+$ |
| Columns $S$ | $n_+-8$ |

To prove this choose a linear lift in $\mathcal B$. For the construction to work, first require $Y_{ab}=0$ at the four pairs $a\in I,b\in J$. This is necessary, since a symmetric matrix with zero columns on $S$ has zero $L$-image on $S\times S$. It suffices for the use of $(LX)_{ab}=0$ in step 2 of (G). All the other steps including [the sharpening](#rotations-preserving-the-central-block) need only the signs, original edge and diagonal zeros and centering. Hence an additional cost of at most eight suffices. Subtracting these twelve conditions from $146+n_+$ proves the first assertion.

For the table impose the desired zeros of $Y$ first. The three columns on $T$ cost at most 90, automatically including all four entries across $I,J$. A further column at $b$ costs at most 28 since it belongs to $F_{N[b]}$ and vanishes on the two nonneighbors $I$. Indeed the corresponding evaluations are independent on $F_{N[b]}$. To check this, view the members of $I$ as sites at $b$. On all sites the principal projector to $F$ has matrix $(3I-C+J/9)/7$ with $C$ the site adjacency. For the subspace $F_{N[b]}$ one must also remove the part coming from the fourteen labels. The following direct calculation checks that this removal leaves independence.

Multiply the projector throughout by seven. The label block is $K=3I-P+J/9\ge2I$ for the matching $P$. The two columns of the label-to-site block $Q$ have squared length $2-4/9+14/81=140/81$ each. The two-site principal matrix is at least $2I$. Subtracting $Q^tK^{-1}Q$ lowers it by at most $140/81$ times the identity, by Cauchy's inequality. This is precisely the removal in question since the projection of the root lies in the span of the label projections. This proves independence. The other leaf on the second axis costs at most 28 as well. Finally subtract eight for the lift. The bound for $T\cup\{b\}$ is therefore $146+n_+-90-28-8=20+n_+$.

The table concerns the extended lift, and each row refers to its own subspace. At a single triangle with no other columns prescribed for the lift, there is no further cost by [the triangle construction](#any-triangle). Thus in the first real rank test above one can require the extended lift to vanish on $T$ as well. For the five-column lift with no additional columns required of $Y$, take $n=44,q=12$ in the same parity test. This gives a nonzero real $Y$ of rank at most **32** even with $55+n_+$ extra homogeneous linear conditions. Over $\mathbb C$ one can instead force rank at most **29**, since symmetric forms with kernel dimension at least fifteen have codimension $15\cdot16/2=120$ in order 44.

## Tests using the neighbors of one vertex

Here we compare two families of symmetric forms using the **same local squares**. The first uses vectors at eigenvalue $3$, the second at $-4$. The main calculation is a norm inequality for a single list of vectors. It proves injectivity for as many as 228 parameters of the second family using only squares at the root and at selected neighbors. It also bounds the kernel with both families present.

Fix any vertex $x$, write $N=N(x)$ and use labels $a\in N$, mates $\bar a$, and sites $ab$ as in [the cycle argument](#pairing-cycles-and-prisms). Let $K_a$ be the twelve sites with parent $a$. Let $O_a$ be the sixty sites with neither $a$ nor $\bar a$ as a parent. For symmetric $Z$ let $\Delta Z$ give the differences $Z_{ij}-Z_{uv}$ on opposite square diagonals, in any fixed order. Put $v\odot w=vw^t+wv^t$.

For a set $L\subseteq N$ of $n$ labels take
$$
 u_a\in E_{N[x]\cup N[a]},\qquad f_a\in F_{N[x]\cup N[a]}\qquad(a\in L).
$$
These spaces have dimensions 29 and 19 by [restriction on an edge](neighbor_modes.md#prescribing-pairs). In particular $f_a,u_a$ vanish on $N[x]$ and on $K_a$. Set the vectors at all other labels to zero. Define
$$
 U(u)=7\sum_{a\in N}P_E e_a\odot u_a,\qquad
 V(f)=7\sum_{a\in N}P_F e_a\odot f_a .
$$
Let $b$ count axes contained in $L$, meaning both labels are chosen. Use
$$
 \tau(b)=\max\{0,\tbinom b3-\tbinom b2\}.
$$
This is zero through five axes, then five and fourteen.

**Theorem on paper.** Even on just the squares containing $x$ or a label in $L$,
$$
\begin{aligned}
 \operatorname{rank}(u\mapsto\Delta U(u))&=29n,\\
 \operatorname{rank}(f\mapsto\Delta V(f))&\ge19n-\tau(b),\\
 \operatorname{rank}((u,f)\mapsto\Delta(U(u)+V(f)))&\ge48n-11b-\tau(b).
\end{aligned}
$$
In the last bound $11b$ can be reduced if a matched pair of readings has further constraints. For all fourteen labels the three lower bounds are 406, 252 and 581. For twelve labels omitting one label on each of two different axes the second map is injective on its 228 parameters. When at most one label per axis is chosen, **the joint map is injective**.

### Comparison at a square

Suppose $\Delta(U+V)$ vanishes on the specified squares. All entries on $N\times N$ vanish by construction. Thus the squares at $x$ give, on the sites,
$$
 0=(U+V)_{x,*}=\tfrac9{11}\sum_a u_a-\tfrac89\sum_a f_a.
$$
This equality also holds on $N[x]$, so orthogonality makes both sums zero. Put
$$
 y_a=u_a-f_a,\qquad z_a=4u_a+3f_a.
$$
Each vector has sum zero on every $K_d$, by the eigenvector equations at $d$ for its summands.

For $o\in O_a$ the other diagonal of the square on $a,o$ is a pair $p=ab',q=ac'$ of nonmatched sites of $K_a$. Conversely every such nonmatched pair arises once. In fact $K_a$ is paired by the triangles through $a$ other than $xa\bar a$. The other common neighbor of a nonmatched pair cannot be $x$ or a label. Nor can it be in $K_a$, by the internal matching, or in $K_{\bar a}$, by the perfect matching across $K_a,K_{\bar a}$. Thus it belongs to $O_a$. There are $\binom{12}2-6=60$ pairs.

Since the constant terms of the two projections disappear, the square equation reads
$$
 z_a(o)+y_{\bar a}(o)=y_{b'}(q)+y_{c'}(p) . \tag{L1}
$$
Indeed in the entry on $a,o$ only the label $a$ and its mate contribute. On $p,q$ only their parents contribute, with the two terms from $a$ zero.

Write $D$ for $\sum_a\sum_{o\in O_a}y_a(o)^2$ and $B$ for $\sum_a\sum_{o\in K_{\bar a}}y_a(o)^2$. Thus $\sum_a\|y_a\|^2=D+B$. In (L1) summed over $a\in L$, each ordinary coordinate $y_d(rs)$ with $rs\in O_d$ can occur on the right at most twice. The center must be $r$ or $s$, and then the other site is forced. A mate coordinate on $K_{\bar d}$ occurs at most once since the center $\bar d$ is impossible. Consequently the sum of squares of the individual right-hand terms is at most $2D+B$.

### Using both eigenvalues

For $p\in K_a$ matched across to $q\in K_{\bar a}$, the square on the edge $a\bar a$ gives
$$
 z_a(q)=z_{\bar a}(p).
$$
The extra terms $y_{\bar a}(q),y_a(p)$ vanish. Hence making all $z_a$ vanish on $K_{\bar a}$ costs at most $11b$ dimensions, since each common list sums to zero and it is already zero if one label is absent.

With these zeros, square (L1) after moving $y_{\bar a}$ to the right. Cauchy's inequality on the three terms gives
$$
 9(D+B)+7\sum_a\|u_a\|^2
  =\sum_a\|z_a\|^2
  \le 3(D+2D+B).
$$
Here the equality uses orthogonality of $u_a$ and $f_a$. This forces $u_a=0$ for every $a$ and $B=0$. To use this conclusion it remains to bound the pure $V$ kernel. We can do so without the extra $11b$ conditions.

### A bound for the mate coordinates

In the pure $V$ case (L1) reads
$$
 3f_a(o)-f_{\bar a}(o)=-f_{b'}(q)-f_{c'}(p).
$$
The sum of the squares on the right is at most $4D+2B$. The left side has squared sum at least
$$
 4D+\tfrac{12}{5}B . \tag{L2}
$$
In fact, for two selected mates the excess above four times their contribution to $D$ is
$$
 6\|(f_a-f_{\bar a})|_{O_a}\|^2.
$$
The difference lies in $F$, sums to zero on each wing $K_a,K_{\bar a}$ and is supported on these wings and $O_a$. On the two wings the projector onto $F$ has principal matrix $(3I-C+J/9)/7$, with $C$ of degree two. The restriction of a vector in $F$ of zero sums on these wings has squared norm there at most $5/7$ of its total squared norm. Indeed pair the vector with its restriction extended by zero, projecting the latter back to $F$ before Cauchy's inequality. Thus the squared norm on $O_a$ is at least $2/5$ of that on the wings, which gives (L2) for this pair. For a single selected label the excess is five times its ordinary squared norm. Its one possible mate wing has a matching, so the same argument gives the stronger fraction $4/7$ on the wing. Hence the ordinary squared norm is at least $3/4$ of the mate contribution, enough again.

We conclude $B=0$. All inequalities are equalities, so $f_a=f_{\bar a}$ on all sites, including the zero vectors at omitted labels. Every nonzero ordinary coordinate must occur exactly twice on the right. Moreover equality in squaring the two terms requires $f_{b'}(ac')=f_{c'}(ab')$ for every pair in (L1).

For completeness consider the pure $U$ case. Here the left side is $4u_a(o)+u_{\bar a}(o)$ and its squared sum is at least $9D$ by the reverse triangle inequality. Again the right side is at most $4D+2B$. The single-wing projector to $E$ has bound $5/7$, so $B\le(5/2)D$. Thus equality holds. In the reverse triangle inequality this forces $u_{\bar a}=-u_a$ on the ordinary sites, since the mate permutation restricted to the selected labels is a contraction. This forces zero ordinary entries also for an unpaired selection. Now $u_a+u_{\bar a}$ is an eigenvector at three supported on the two wings. Their induced degree is two, so this sum vanishes. Hence both mate restrictions vanish too. This gives $B=0$ and $9D\le4D$, as required.

### The remaining coefficients at eigenvalue minus four

For three labels $a,d,e$ on distinct axes consider $f_d(ae),f_e(ad)$. If $a$ is omitted, or if $ae,ad$ are paired in $K_a$, the two coordinates must vanish since they cannot occur twice on the right of (L1). Otherwise they agree by the equality just proved. Permuting the three labels shows that $f_a(de)$ is symmetric in all three labels. It is unchanged by replacing a label by its mate, and zero unless all three axes are fully selected. Thus the kernel injects into the space of functions $t_{ABC}$ on unordered triples of the $b$ fully selected axes, subject to
$$
 \sum_{C\ne A,B} t_{ABC}=0
$$
for each pair. The sums follow from $\sum_a f_a=0$.

For $b\ge5$ these equations are independent. If coefficients $w_{AB}$ satisfy $w_{AB}+w_{AC}+w_{BC}=0$ on all triples, fix two letters $C,D$. Subtraction gives $(w_{AC}-w_{AD})+(w_{BC}-w_{BD})=0$ for all different $A,B$ off those two letters. There are at least three remaining letters, so every difference is zero. Thus $w$ is constant and then zero. For $b<5$ one can extend a solution $t$ by zero to five letters, where the system is square and nonsingular. The dimension is $\tau(b)$ as claimed. This finishes all three estimates. $\square$

Only the injection is needed at this step. For instance $t_{ABC}=0$ if sites $ad,ae$ on these three axes are paired in $K_a$ for any choice of signs. Also if $o$ has axes $D,E$ and is opposite $a$ to $ad,ae$, the two corresponding values of $t$ have opposite signs by (L1). A repeated axis here gives the value zero.

### Why the negative kernel needs all seven axes

In fact the test $f\mapsto\Delta V(f)$ on the listed local squares is **injective whenever any label is omitted**. We give the proof because the entries on edges are free here and the [later exclusion for mixed matrices](#excluding-the-last-fourteen-parameters) uses their vanishing. We still write $t$ for the symmetric triple weights just obtained, setting a repeated index to zero.

For every axis $A$ the link has weights $t_{ABC}$ on pairs $BC$ of the other axes. Its sums at vertices vanish. Each nonzero weight occurs as often as its negative. Indeed fix a label $a$ on $A$. The sixty sites in $O_a$ correspond to the sixty nonmatched pairs of sites in $K_a$. The formula (L1) says that the value of $f_a$ on the site corresponding to $ab,ac$ is the negative of $t_{ABC}$. Matched pairs contribute only zeros. Thus each nonzero link weight occurs four times on the pair side and four times with the opposite sign on the site side, counting all edges carrying it.

**No link can have just four edges.** Such a link would be a four-cycle with alternating weights. The vector $f_a$ would take a common positive value on two cells $BC,DE$ and its negative on two other cells $BD,CE$, with zeros elsewhere. Here and below a cell is the set of four sites formed by choosing one label from each of the indicated axes. At a positive site all possible negative neighbors must use one of its two axes. The site has exactly two site neighbors on each of its axes, one for each sign. Hence the equation at $-4$ forces exactly four negative neighbors, two on each axis, and no positive neighbors. The same applies with the signs reversed.

The eight positive sites form an independent set. Their pairs have $2\binom82=56$ common-neighbor occurrences, of which $8\binom42=48$ are at negative sites. The eight labels on $B,C,D,E$ account for the remaining eight. The same holds for the pairs of negative sites.

For two cells of opposite signs sharing an axis, let $L$ be their four-by-four adjacency block. It has row and column sums two. Each row sees one vertex of either sign on the shared axis, and likewise for each column. Two rows having the same sign on the shared axis thus have disjoint supports. Two rows with equal sign on the other axis have **one** common column. Indeed they have one common site after counting their common label. In the other cell of opposite value they cannot have a common neighbor because they have equal sign on its shared axis.

Write $L_{PQ}$ for this block from cell $P$ to cell $Q$. For the two positive cells $P=BC,P'=DE$ and the negatives $Q=BD,Q'=CE$, all common neighbors across the positive cells are in the negative cells, so
$$
 L_{PQ}L_{QP'}+L_{PQ'}L_{Q'P'}=2J .
$$
Multiply on the left by the row of signs on $C$ in $P$. It kills $J$ and $L_{PQ'}$. On $L_{PQ}$ it gives the difference of the sums of two rows with each $C$ sign. The two positive-coefficient rows overlap in one column, and the column sums are two. Thus the product has one entry $2$, one $-2$ and two zeros. Its two nonzero entries in $Q$ have the same $B$ sign, since each row of $L_{PQ}$ meets either $B$ sign once. The corresponding rows of $L_{QP'}$ have just one common column, since the shared axis there is $D$. They cannot cancel. This contradicts the displayed identity.

**Six active axes.** If the kernel is nonzero and a label is omitted, there are exactly six active axes by the [pair-sum calculation](#the-remaining-coefficients-at-eigenvalue-minus-four). On these six axes complementary triples have opposite coefficients. This follows by summing $t$ on triples avoiding a given triple and using inclusion and exclusion with the zero single and pair sums. Every link therefore has the same number $d$ of edges, half the size of the support. It is even and at most ten. A nonzero link needs at least four edges since its minimum degree on its support is two and an odd cycle cannot have all sums zero. The preceding argument gives $d\ge6$.

For a pair of axes $AB$ let $s_{AB}$ count nonzero triples on it. It is either zero or between two and four. On a nonzero triple $ABC$,
$$
 s_{AB}+s_{BC}+s_{CA}=d+2. \tag{L4}
$$
In the link of $A$ the edges missing $B,C$ correspond by complementation to all other nonzero triples on $BC$. There are $d-s_{AB}-s_{AC}+1$ such edges, proving (L4).

Choose a triple $ABC$ of maximum absolute weight and scale it to one. If $s_{BC}\le3$, none of the other coefficients on $BC$ is positive. They sum to $-1$ with at most two nonzero terms of absolute value at most one. For the vector $f_a$, the weights on cells disjoint from $BC$ are therefore nonnegative, by complementation, including the zero cells using an inactive axis or $A$. Thus a site in $BC$ can have negative neighbors only with axis $B$ or $C$. All four available contacts must have weight $-1$ by the eigenvector equation. This requires a $-1$ on each of the pairs $AB,AC$. Neither can have count three, since a third nonzero term would violate the pair sum.

For $d=6$, (L4) gives sum eight. The rule just proved excludes two counts of three, so the counts are $4,2,2$, say $s_{AB}=4$. In the link of $A$, $B$ sees all four remaining axes. Each of the four needs another contact, so the two edges off $B$ are a perfect matching. The pair sums force the weights at $B$ to be equal within each matched pair and opposite across them. Name the six axes $A,B,C,D,E,F$ so that
$$
 t_{ABC}=t_{ABD}=1,\quad t_{ABE}=t_{ABF}=-1,\quad
 t_{ACD}=-1,\quad t_{AEF}=1 .
$$
The other nonzero terms are their complements with opposite sign. Now at a site of cell $AC$, $f_b$ has value $1$ and its negative cells are $AE,AF,CD$. Both contacts using $A$ must go to $AE$ or $AF$. But $f_d$ has value $-1$ there and its positive cells are $AB,CE,CF$. Both contacts using $A$ must go to $AB$. This is impossible.

For $d=8$ there are just two complementary pairs of missing triples. By swapping a triple for its complement within either pair, the two selected triples meet in two letters. Thus the missing triples can be written $ABC,ABD,DEF,CEF$. A maximum triple cannot have two counts of three. By (L4) its counts must therefore be $2,4,4$, since three positive counts at most four have sum ten. Only $AB,EF$ have count two. A nonzero triple containing $AB$ has third letter $E$ or $F$, and its complement contains $CD$ and that remaining letter of $E,F$. The latter triple has two counts of three. The same applies with $AB,EF$ interchanged. Both complementary triples attain the maximum, a contradiction.

For $d=10$ all triples on the six axes are nonzero. No cell on these axes can form a grid. Indeed the indicator of a grid belongs to $\langle\mathbf1\rangle+E$ by [grid closure](grid_tests.md), so its pairing with every $f_a$ vanishes. At a third axis this pairing would be four times a nonzero triple weight. Thus each such cell has at most two edges flipping one label, by the [nine-vertex obstruction](#a-short-cycle-restriction). But for each of the twelve active labels $a$ there are ten sites in $K_a$ on active axes. In their matching at most two can be paired outside these ten. The remaining pairs must each flip the second label since a pair on distinct other axes would force a zero coefficient of $t$. This gives at least $12\cdot4=48$ distinct single flips, against at most $2\binom62=30$. This ends the proof for an omitted label. $\square$

**All seven axes.** The dimension of the kernel on all labels is at most **three**. Indeed projection to the link of any axis is injective by the omitted-label result. In addition every pair of axes lies in a triple of zero weight. Otherwise both signs of either axis would have to pair the two sites on the other axis in their local matching, since every other pairing would force a zero weight on this pair. This would give all four flips of a grid, already excluded when a weight on the pair is nonzero. Taking a member of the kernel outside the finitely many proper coordinate hyperplanes gives a support containing every triple which occurs in any member. Each link has at most twelve edges on this support, since each of its six vertices misses an edge.

In that link the nonzero coordinate functionals on the kernel pair up as $\phi,-\phi$ by the negative-value multiplicity proved above. Indeed one can evaluate on a vector separating every two linear functionals which are distinct up to sign, by the same finite hyperplane argument. Choose one coordinate for each such pair with repetitions, giving $r\le6$ coordinates. Every nonzero vector has at least three nonzero coordinates here since its link has at least six edges. Thus the image has dimension at most $r-2$ if it is nonzero. If the dimension were four then $r=6$, and the six coordinates would satisfy just two independent linear equations. The six vertex-sum equations give a matrix with entries $0,1,-1$ in the paired coordinates. Its rank is at most two. Each column is the difference of the incidence vectors of two distinct link edges.

To finish without assuming that all such relations lift, observe that if the incidence matrix of the differences has rank at most one, the twelve link edges could not be covered. If all differences are on the same line, they either use the same four vertices with two fixed disjoint edges, or they exchange the same two vertices, which allows at most four pairs of edges on six vertices. Hence the rank is two. The four-dimensional image must then exhaust the nullspace. Now any two columns are independent by the minimum support of three. Project the column span onto two independent rows. The nonzero vectors in $\{0,1,-1\}^2$ lie on only four lines, contradicting the six pairwise independent columns. This proves the claimed bound.

Consequently in the local theorem one may replace $\tau(b)$ by zero for $b<7$ and by three for $b=7$. In particular the last two estimates on all labels increase to 263 and 592.

### How the tests bear on the two bounds

Use $I_-$ and $n_+$ from [the one-sided test](#a-test-for-the-lower-bound-at-the-same-triangle). For this root and label set define
$$
\begin{aligned}
 \mathcal D(L)
 &=\{(U,f):U\in\operatorname{Sym}^2 E,\quad
          f_a\in F_{N[x]\cup N[a]}\ (a\in L),\quad
          \Delta(U+V(f))=0\}/\langle(P_E,0)\rangle,\\
 \mathcal I(L)
 &=\{Y\in I_-:Y e_a\perp F_{N[x]\cup N[a]}\text{ for every }a\in L\}.
\end{aligned}
$$
Here $U$ is now **arbitrary** in $\operatorname{Sym}^2 E$, and the conditions use **all** the squares. Denote the dimensions by $d(L),\eta(L)$. Then
$$
 \boxed{m=595-19n+d(L)-\eta(L).} \tag{L3}
$$

To see this, project the defining pairs of $\mathcal D(L)$ to $f$. The kernel has dimension $n_+$. To decide if $f$ occurs, test $\Delta V(f)$ against the annihilator of $\Delta(\operatorname{Sym}^2 E)$. A functional on the square differences is represented by a signed square matrix $X\in D$, using the entrywise pairing. It belongs to this annihilator precisely when $P_E X P_E=0$, so $X\in\mathcal B$. Pairing with $V(f)$ gives $14\sum_a f_a^t Y(X)e_a$. The rank of these tests is $\dim I_- -\eta(L)=595+n_+-m-\eta(L)$. Subtract this rank from $19n$ and add $n_+$ to obtain (L3).

This gives the following implications at **every** root. The second column lists the interval required for the difference $d(L)-\eta(L)$. In the third column we count independent classes of positive forms $U$ modulo $P_E$ for which a correcting $f$ exists if $m\ge551$. The count subtracts the [sharpened bound](#why-the-negative-kernel-needs-all-seven-axes) on invisible $f$, at most three if every label is present, zero otherwise.

| $n$ | Target for $d(L)-\eta(L)$ | Positive classes required if $m\ge551$ |
|---:|---:|---:|
| 3 | $[-88,12]$ | 13 |
| 7 | $[-12,88]$ | 89 |
| 8 | $[7,107]$ | 108 |
| 12 | $[83,183]$ | 184 |
| 14 | $[121,221]$ | 219 |

With all labels chosen, at least **142** of the required classes remain independent even modulo the whole 406-dimensional family $U(u)$ and $P_E$. Indeed $d(L)\ge222$ and the kernel of projection to this quotient has dimension at most $11\cdot7+3=80$ by the sharpened joint bound. Here $P_E$ is independent of $U(u)$ since $U(u)$ vanishes on the principal block on $N[x]$.

With seven labels, $m\le449$ requires $\eta(L)\ge13+n_+$ for every choice. For every $Y\in\mathcal I(L)$ the column $Y e_a$ at a chosen label is uniquely determined by its eleven-dimensional restriction to $N[x]$. In fact it belongs to $F_{N[a]}$ of dimension 30 and is orthogonal to the kernel of this restriction, of dimension 19. These consequences are structural tests. The local independence just proved does not show how many tests survive against the full space of positive forms, or how many members of $I_-$ they detect.

## Vanishing on several triangles through a vertex

The following on-paper consequence uses the same $T$ as the [triangle theorem](#three-zero-columns-at-once). Choose **any** of its vertices $x$ and write $N=N(x)$. One can find sets $S$ that are unions of two or three triangles through $x$, including $T$. They need not be nested. Write
$$
 Z_S=\{X\in M:X e_i=0\ (i\in S),\ (P_F X)_{N,N}=0\}.
$$
The second equation is stronger than $X_{N,N}=0$, which already follows from the vanishing column at $x$. It requires that the two spectral components of every neighbor's column vanish separately on the neighborhood.

| Set | Lower bound on $\dim Z_S/(Z_S\cap R)$ | Hypothesis | Real rank at most |
|---|---:|---:|---:|
| Two triangles, five vertices | $m-433$ | $m\ge450$ | 38 |
| Three triangles, seven vertices | $m-537$ | $m\ge551$ | 36 |

In the last column a nonzero real member of **any** chosen complement is meant. Thus excluding all nonrotations with the seven prescribed columns and this neighborhood condition would suffice for the upper target. More precisely, it suffices to bound the quotient dimension by 13 for the selected seven-set.

### Cost at one root

Write $s=1,2$ for the number of additional axes chosen at $x$. In $M_T$ the block $B_{N,N}$, where $B=P_F X$, is skew since $X_{N,N}=0$. Its row sums vanish since $BA=3B$ and $B e_x=0$. The two labels on $T$ are zero rows and columns. Killing this block therefore costs at most $\binom{11}2=55$.

On its kernel the column $Y_a=X e_a$ for each label $a$ vanishes on $N[x]$, as do both $B e_a$ and $B^t e_a$. Thus $A Y_a$ vanishes on $N[x]$ as well. In the 84 site coordinates this says that the sum over pairs containing each label is zero. The twelve pairs containing $a$ already vanish by adjacency, leaving 72 coordinates and 13 independent sums. Indeed the remaining graph on thirteen labels is complete except for a matching, hence connected with an odd cycle. On such a graph the only relation with coefficients adding to zero along all edges is trivial. So killing $Y_a$ costs at most 59.

Once $Y_a=0$, the column at its mate vanishes on all pairs containing either label, by the zero principal block on $N[a]$ and adjacency. On the sixty remaining sites there are twelve independent sums. Hence the cost for two mates is at most $59+48=107$. This argument works after any earlier vanishings, proving
$$
 \operatorname{codim}_{M_T}Z_S\le55+107s.
 \tag{6}
$$

### Rotations seen on the new columns

There are $N_0=32-p_T\ge20$ triangles outside the closed neighborhood of $T$, by the [count below](#the-full-neighborhood-of-a-triangle). For the inequality, a prism mate requires one vertex in each of the three wings, and each vertex in a wing can occur at most once by the matchings. The $N_0$ rotations belong to $R_T$. In the site coordinates at $x$, each such triangle consists of three disjoint label pairs among the remaining six axes. Any two of its sites having a label in common would put their edge in two triangles.

Choose $s$ axes uniformly from those six. Each triangle uses at least three axes. Let $t$ count triangles avoiding the chosen axes. By averaging, we can choose the axes so that
$$
 t\le N_0/2 \quad(s=1),\qquad t\le N_0/5 \quad(s=2).
$$
Indeed when four axes remain, the probability of retaining three specified axes is $\binom43/\binom63=1/5$.

Order the new labels and assign each of the $N_0-t$ other triangles to its first label. Its rotation vanishes at all earlier columns and contributes a link difference there at the assigned column. For a fixed column these links form a subgraph of its pairing cycles, so the resulting rank is at least three quarters of the number of links. The readings in order thus detect at least $\lceil3(N_0-t)/4\rceil$ rotations. The $t$ remaining rotations still vanish on all columns of $S$.

### Rotations seen on the projected block

For a site $p$ write $r_p=e_i+e_j$ on $N$ for its label pair. A remaining triangle with sites $p,q,r$ gives, up to sign and the factor $1/7$, the following skew matrix on $N$,
$$
 D_{pqr}=(r_p-r_r)\wedge(r_q-r_r),\qquad u\wedge v=uv^t-vu^t .
$$
Indeed for its circulation $K$, $P_F[A,K]=-7P_F K P_E$, and the restrictions of the two projections across $N$ and the sites are $-A/7,A/7$. At a label in the pair of $p$, the row of this skew matrix is $\pm(r_q-r_r)^t$. This is a ternary vector of squared length four. For a fixed label its nonzero rows from different triangles are projectively distinct. A proportional row specifies the other two sites, whose edge has a unique triangle.

Any three of these matrices are independent. In a minimal dependence of size at most three, a label cannot occur just once or twice by the row observation. Hence in a three-term dependence all triangles use the same six labels. At any one label the three nonparallel rows would lie in a plane supported on the other five labels. Including both signs contradicts the six-coordinate equality case of the [plane bound](#cost-of-the-longer-cycles).

If $t\ge8$, the rank is at least four. Otherwise the span has dimension three, and at most two of the triangles can miss any label that occurs. Each occurring label thus meets at least six triangles. Its rows span three dimensions by the plane bound, so the row map on the span is injective. Consequently every triangle uses that label. All $t$ triangles would use the same six labels.

For six labels, let $d\le15$ count their nonmate pairs. The root, these six labels and the corresponding $d$ sites induce at least
$$
 6+(15-d)+2d+3t=21+d+3t
$$
edges. On $7+d$ vertices the adjacency quotient gives average degree at most $3+(7+d)/9$, by separating the indicator into constant and centered parts. At $t\ge8$ this is impossible, since $2(45+d)/(7+d)\ge120/22>3+22/9$.

### Combining the readings

Put $b(t)=\min(t,3)$ for $t<8$ and $b(t)=4$ otherwise. We proved
$$
 \operatorname{codim}_{R_T}(R_T\cap Z_S)
 \ \ge\ \left\lceil\frac{3(N_0-t)}4\right\rceil+b(t).
$$
For $s=1$ the right side is at least twelve. If $t\ge8$ the two terms are at least eight and four. For $3\le t\le7$ they are at least ten and three, while $t<3$ already gives fourteen from the first term. For $s=2$ the sum is at least fifteen, using $N_0-t\ge16$ for $t\ge3$, and $N_0\ge20$ otherwise.

Subtract the cost (6) from $\dim Q_T\ge m-283$ and add back the rotation rank. This gives the two asserted lower bounds. For the real conclusions, the projections of $S$ are independent on both sides, since the fourteen neighbor projections are independent and the projection of $x$ uses all fourteen with nonzero coefficients. Apply the [real lemma](#when-the-witness-can-be-real) with one kernel vector to $B^t$. For five vertices use $(n,a,d_1)=(39,49,33)$ and $h=16$. For seven use $(37,47,36)$ and $h=11$. The binomial coefficients are odd by factoring $(1+z)^{49}$ and $(1+z)^{47}$ modulo two. The available dimensions are at least 17 and 14, respectively. $\square$

## Extension from eight labels

Here is a version involving only the 84 sites at a root. It tests the seven-vertex conclusion just obtained. Fix any three axes there, and take $S$ to consist of their six labels and $x$. No choice of an extremal triangle is necessary for the following calculation.

Use the vertex order $x,N,O_x$ and put
$$
 A=\begin{pmatrix}0&\mathbf1^t&0\\ \mathbf1&P&R\\0&R^t&C\end{pmatrix},
 \qquad
 X=\begin{pmatrix}0&0&0\\0&0&Y^t\\0&Y&Z\end{pmatrix}.
$$
Here $P$ exchanges mates and $R$ is the incidence matrix of the fourteen labels with the 84 sites. In this section $R$ denotes incidence only. Let $H=\ker R$, $G_1=RR^t=11I+J-P$. The matrix $G_1$ is invertible. Extension by zero identifies $H$ with $E_{N[x]}\oplus F_{N[x]}$, of dimensions $40,30$ respectively. Indeed $Rz=0$ forces centering, and $RC$ vanishes on $H$ by the quadratic relation for $A$.

### The local data

For $X\in Z_S$, the columns $Y_a$ vanish on the six selected labels in the sense that $Y_a=0$ for those $a$. The others satisfy
$$
 Y_a\in H,\qquad Y\mathbf1=0,\qquad
 Y_a(p)=0\quad(a\in p).
$$
For each unselected axis $a,b$ let $P_a,P_b$ be the twelve sites containing each label. There is a perfect matching between these strips from the twelve squares on $ab$. At corresponding sites $p\in P_a,q\in P_b$ impose $Y_b(p)=-Y_a(q)$. The condition $Y\mathbf1=0$ follows from $XA e_x=0$.

These conditions define a space of dimension **358**. For one pair, the values on the opposite strips give eleven parameters, the twelve numbers subject to zero sum. For each of the two columns the remaining sixty entries have twelve prescribed sums. They can always be filled because the twelve-by-sixty incidence matrix has full row rank. This gives $11+2\cdot48=107$ dimensions per pair.

To verify the last subtraction of 70, write $V_i\subset H$ for the image of the sum of the two columns on axis $i$. It contains the entire part of $H$ supported away from the two labels of $i$, by using just one column. Thus any functional on $H$ annihilating $V_i$ has a representative supported on the two strips of $i$. Representatives differ by vectors of the form $h_a+h_b$ on the site $ab$. Suppose a functional annihilates both $V_i,V_j$ with $i\ne j$. The difference of the two representatives is zero on sites avoiding $i,j$. By the odd-cycle argument for the other ten labels, $h$ vanishes there. Subtract the contributions of $h$ on $i$ from the first representative. What remains is supported on the four sites using both $i$ and $j$. Repeating with a third axis $k$ gives a representative on the four sites using $i,k$. The difference is again of the form $h_a+h_b$. It vanishes on sites avoiding $i$, so $h$ vanishes at all labels off $i$, then on $i$ by considering any fourth axis. The two representatives must both be zero. Thus the sum map is onto $H$ already for any three axes. For the four unselected axes the count is $4\cdot107-70=358$.

### Completing the mixed matrix

For any of these local data put
$$
 D=-(C+I)Y-YP,\qquad
 Z=D G_1^{-1}R+R^t G_1^{-1}D^t+Z_0 .
 \tag{7}
$$
Here $Z_0$ is any symmetric matrix on $H$ mixed between $E_{N[x]}$ and $F_{N[x]}$, extended by zero on $H^\perp$. There are $40\cdot30=1200$ parameters in $Z_0$.

This construction gives exactly the mixed matrices with the stated local data. Indeed $D$ has columns in $H$ and $D\mathbf1=0$. The $O_x,N$ block of $AX+XA+X$ requires $ZR^t=D$, which fixes $Z$ up to its $H,H$ block. Conversely the matrix in (7) is centered since $R\mathbf1=12\mathbf1$ and $G_1$ preserves constants. The result $L X=AX+XA+X$ vanishes on every column of $N[x]$ by direct multiplication. Since $X$ is centered, $L X$ commutes with $A$ by $A^2+A=12I+2J$. Thus its image lies in $H$. Its restriction to $H,H$ vanishes precisely when $Z_0$ has the stated mixed form. This proves the equivalence. In particular $B_{N,N}=0$ since $RY=0$.

### Remaining equations

On the $1558$ parameters of (7) impose the following linear readings in order.

1. For the sixty nonmatched pairs of sites $p,q\in P_a$ at each label $a$, let $r$ be their other common neighbor. Read $Z_{pq}+Y_a(r)$. These are 840 equations. The neighbor $r$ is a site since two different sites in $P_a$ have no other common label.
2. On each square wholly in $O_x$ read the sum of its two entries of $Z$. There are $2079-84-7\cdot12-840=1071$ such squares. The terms removed concern $x$, a matched pair of labels, or a single label. Two nonmate labels on a square already put $x$ on it.
3. On the common kernel read the edge entries of $Z$ on triangles wholly in $O_x$. This costs at most 197 dimensions.

For the third assertion the square signs now hold everywhere, and the known edges incident to $x$ or a label are zero. Write $d_i=X_{ii}$. At an edge $ij$ with triangle $ijk$, the mixed equation reduces by square cancellation to
$$
 d_i+d_j+X_{ij}+X_{jk}+X_{ki}=0.
$$
Hence $d$ is constant on triangles and vanishes by connectedness since $d_x=0$. Triangle sums vanish, so all site edges with a common label are zero as well. The diagonal mixed equations give zero sums on incident edges. The remaining graph on the sites is ten-regular and partitioned into 140 triangles. It is connected. Otherwise a centered vector constant on its components has adjacency quotient ten there. Adding the two-regular links could reduce this by at most two, violating the bound three on centered vectors. On each triangle, edge entries of sum zero give arbitrary incident sums of sum zero on its three vertices. By connectedness these generate all centered site functions. The remaining freedom is $2\cdot140-83=197$, as asserted.

Let $r_S$ be the combined rank, counting each stage on the kernel of its predecessors. By the equivalence above and the vanishing conditions,
$$
 \dim Z_S=1558-r_S,\qquad
 m=2040-r_S-\delta_S,\qquad
 \delta_S=482-\operatorname{codim}_M Z_S\ge0.
$$
The inequality uses $83+78+3\cdot107=482$ for reading the central column, the skew block on the thirteen-dimensional centered label space and three mate pairs. Thus
$$
 \boxed{450\le m\le550\quad\Longleftrightarrow\quad1490\le r_S+\delta_S\le1590.}
$$
In particular 1490 independent equations in this system at any root and three axes suffice for the upper target. Keeping the last rank separate, the first two stages must have combined rank at least $1293-\delta_S$ for that target to hold. The rank estimate is open. The count 358 includes local data that may fail to extend.

## Compression onto the 84 sites

We next use (7) to study the full compression $\rho_{N[x]}$ to $E_{N[x]}\times F_{N[x]}$. This is a $40$ by $30$ block. Its vanishing means $Z_0=0$ in (7) when the matrix is in the domain of that formula. It does **not** require the site entries $Z$ to vanish.

**Theorem on paper.** For every vertex $x$,
$$
 \boxed{\dim\ker(\rho_{N[x]}|_M)\le309,\qquad
 \dim(\rho_{N[x]}M/\rho_{N[x]}R)\ge m-533.}
$$
In the quotient on this line $R$ denotes the rotation space. Thus $m\ge551$ forces at least eighteen independent compressed classes at every root. It also forces a rank of at least eight for compression of $Z_S$ for **any** three axes in [the eight-label construction](#extension-from-eight-labels). These are different conclusions since the latter rank is before quotienting.

### The two sets of readings

Use the notation of (7), with $R$ now the label-to-site incidence. Inside the kernel first prescribe $Xe_x=0$ at cost at most 83. Next require $RY=0$, costing at most 78. Indeed the $N,N$ block is now zero, so the mixed equation there makes $RY$ skew. Its row sums vanish by $Y\mathbf1=0$. We can now use (7), whose derivation is valid with all labels active. Alternatively, start with $Z_S$ for a choice of full axes and pay neither cost. Let the active labels be the remaining $2l$ labels, consisting of $l$ full axes.

Put $Q=DG_1^{-1}$. On this kernel,
$$
 Q\mathbf1=0,\quad RQ=0,\quad Z=QR+R^tQ^t,\quad
 Y=QP-CQ .
 \tag{C1}
$$
For the last equality multiply by $G_1$, use $C^2+C=12I$ on $H$, and note $(C^2+C-I)Y-YP=YG_1$. All inactive columns of $Q$ vanish since $Y$ is zero there, $P$ preserves the active labels and $D\mathbf1=0$.

For a site $ab$ read $g_{ab}=Q_a(ab)$, where $Q_a$ is column $a$. The formula for $Z$ and its zero diagonal give $g_{ab}=-g_{ba}$. Thus only nonmate pairs of active labels matter. The sums at each label vanish by $RQ=0$. Setting these entries to zero costs at most
$$
 \binom{2l}2-l-(2l-1)=2l^2-4l+1\qquad(l\ge2)
$$
by connectedness of the graph of nonmate pairs. Next set $Y_a$ to zero on $K_{\bar a}$, at cost at most $11l$ by the matching and the zero sum on each strip. The original edges already give $Y_a=0$ on $K_a$.

### What these readings miss

Write $D'$ for the sum of squares of $Q_a(o)$ over $o\in O_a$, and $B'$ for the sum over $o\in K_{\bar a}$, in both cases summed over labels. Since all $g_{ab}$ vanish, these account for the entire squared norm of $Q$.

The opposite sign equation for $a,o$ as in (L1) now reads
$$
 (C Q_a)(o)=Q_{\bar a}(o)+Q_{b'}(q)+Q_{c'}(p),
 \qquad p=ab',\quad q=ac'.
$$
On $K_a$ the column $C Q_a$ is $Q_{\bar a}$ by (C1), and on $K_{\bar a}$ it is zero by the two sets of readings. The occurrence count in (L1) and Cauchy's inequality give
$$
 9(D'+B')\le\sum_a\|CQ_a\|^2
   \le B'+3(D'+2D'+B')=9D'+4B'.
$$
The first inequality uses the two eigenvalues on $H$. Hence $B'=0$, and each $Q_a$ lies in the eigenspace at three. Equality requires the three terms on the right of the ordinary square equation to agree. Since $C Q_a=3Q_a$, they also equal $Q_a(o)$. As in [the triple argument](#the-remaining-coefficients-at-eigenvalue-minus-four), the entries of $Q$ are thus given by a symmetric function on triples of the $l$ active axes with all pair sums zero. The opposite sign has changed the value at the other diagonal but the symmetry and the pair sums are unchanged. By (C1) this determines the matrix.

### Excluding the last fourteen parameters

We show that $t$ in the preceding calculation is zero. This uses the **zero edge entries** of the original space $M$ and the eigenvalue **three** of the vectors $Q_a$. The corresponding calculation for pure negative forms with free edge entries has different hypotheses.

Use all seven axes, extending $t$ by zero. A cell $AB$ consists of the four sites formed by one label on axis $A$ and one on $B$. Two disjoint pairs of axes $AB,CD$ have a common value of $Z$ between their two cells. By (C1) it is
$$
 \sum_{I\subseteq\{A,B,C,D\},\ |I|=3}t_I=-t_{EFG},
$$
where $E,F,G$ are the remaining three axes. The equality follows by inclusion and exclusion since the sum of all coefficients containing any fixed pair is zero, as are the sums containing a single letter and the total. Thus $t_{EFG}\ne0$ forbids **every** edge between the two cells.

For a pair of axes $e$ let $r_e$ be the number of nonzero triples disjoint from $e$. Let $j_e$ be the number of edges within cell $e$. We claim
$$
 4r_e+3j_e\le16. \tag{C2}
$$
In fact each site in the cell has twelve site neighbors. Exactly two of them use its first axis and two use its second, counting a neighbor in the same cell twice. For either axis there is one neighbor with the same parent by the triangle on the parent edge. There is one with the opposite parent since the site and that opposite label already have one common neighbor on the axis. Thus there are $32+2j_e$ contacts from the cell to the ten cells on disjoint axes. Only $10-r_e$ of these cells can receive any. Counting pairs of sites of $e$ with a common neighbor among the receivers gives at least
$$
 32+2j_e-4(10-r_e)
$$
pairs with multiplicity, since $d$ contacts at a point give at least $d-1$ pairs. But the six pairs in $e$ have $12-j_e$ common neighbors with multiplicity in the whole graph. Four of these occurrences are already at the parent labels. This proves (C2).

Let $s$ count all nonzero triples. Each contributes to six numbers $r_e$, so $6s\le21\cdot4$, or $s\le14$. For an axis $A$ form its link, the graph with edges $BC$ of nonzero weight $t_{ABC}$. Its weighted sums at vertices vanish. Every nonempty link therefore has minimum degree at least two on its support. A support of three edges could only be a triangle, forbidden by the sums. Five edges are impossible too. On five vertices they would give an odd cycle. On four vertices the graph would be $K_4$ minus an edge, and the sum of the two degree-three equations minus the sum of the two degree-two equations kills the weight on the edge joining the higher degrees. Thus a nonempty link either has four edges on a four-cycle, or has at least six edges.

**Exclusion of a four-cycle link.** Suppose the link of $A$ is a four-cycle on a set $B$ of four axes. Call the other two axes $U,V$. Since $r_{UV}\le4$, the four triples through $A$ already account for all nonzero triples inside $\{A\}\cup B$. Thus triples inside $B$ vanish. For $b\in B$, the sum of the four triples inside $\{A,U,V,b\}$ is zero since the complementary triple is in $B$. Three terms containing $A$ vanish, so $t_{UVb}=0$ as well.

Every nonzero triple therefore has one axis from $\{A,U,V\}$ and two from $B$. In each of the three links on $B$ the weights at opposite edges agree. Indeed subtracting the sums at one opposite pair of vertices from the other two sums gives twice the difference of the corresponding disjoint edge weights.

Choose a label $a$ on $A$ and rescale $t$ so its four-cycle alternates $1,-1$. The positive set $P$ of $Q_a$ consists of the eight sites on two disjoint cells $e,f$ of $B$. The only other nonzero values are $-1$. Since $t_{Ae}=1$ we can name $U,V$ so that $t_{Ue}\ne0$, by the pair sum at $e$. Then $t_{Uf}\ne0$ also. Both cells $UV$ and $AV$ are anticomplete to $P$ by the complementary triple rule.

Each $p\in P$ has degree $d_p\ge3$ in $P$ since $AQ_a=3Q_a$ after extending by zero. Consequently the number of common-neighbor occurrences outside $P$ for pairs of $P$ is
$$
 8\cdot7-\tfrac12\sum_{p\in P} d_p^2\le20 .
$$
Here each pair starts with two occurrences, we lose one per edge and remove the internal common neighbors. But each of the eight labels on $B$ sees two points of $P$, using eight occurrences. Each of the two labels on $V$ is nonadjacent to all eight points of $P$ and needs sixteen contacts to them through its neighbors. The root and its mate contribute none. Of its twelve site neighbors, four lie in cells $UV,AV$ and contribute none either. Thus sixteen contacts use at most eight sites, contributing at least eight further pair occurrences for each label on $V$. Their site sets are disjoint. This gives at least $8+2\cdot8=24$ occurrences, a contradiction.

**The larger links.** A nonzero $t$ uses at least six axes by the pair-sum argument. If an axis were unused then $3s=\sum_{e\ \text{containing that axis}} r_e\le24$, incompatible with at least six links of size at least six. Hence all seven links are nonempty. Now $3s\ge42$ forces $s=14$ and every link has six edges. Also $r_e=4$ and $j_e=0$ everywhere by (C2). The number of nonzero triples containing both letters of a pair is $4-14+6+6=2$ by inclusion and exclusion. Each link is therefore two-regular on its six vertices and has alternating nonzero weights along cycles. It must be a single six-cycle.

The positive set of $Q_a$ now consists of the sites on three disjoint cells, from alternate edges of this six-cycle. The cells have no internal edges since $j_e=0$. Each two are anticomplete since the complementary triple consists of the axis of $a$ and the third positive cell. This leaves an independent positive set of a $3$-eigenvector, impossible by the equation at any positive entry. This finishes the exclusion.

### Dimension count

Thus (C1) gives $Q=0$, then $Y=Z=0$, after the two sets of readings. The kernel costs at most
$$
 83+78+71+77=309 .
$$
Each of the seven triangle rotations through $x$ is killed by $\rho_{N[x]}$ since its skew matrix is supported on $N[x]$ and both test spaces vanish there. So the compressed rotations have dimension at most $231-7=224$, proving the quotient bound. For three axes prescribed, $l=4$ and the kernel costs at most $17+44=61$. Since $\dim Z_S\ge m-482$, this gives $\dim\rho_{N[x]}Z_S\ge m-543$. $\square$

The rank needed for a conclusion on $m$ is still open. For example, a bound of seventeen on $\dim(\rho_{N[x]}M/\rho_{N[x]}R)$ for one root would suffice for $m\le550$. A bound of seven on $\dim\rho_{N[x]}Z_S$ at one choice would suffice separately.

## The 1008 squares near a root

Fix any vertex $x$, with labels $N$ and sites $O$. Call a square exterior if it is entirely in $O$. Of the 2079 squares, 1071 are exterior and 1008 meet $N[x]$, as counted in [the site equations](#remaining-equations). Let $M^{\rm loc}$ and $C^{\rm loc}$ be the subspaces of $M$ and $C_0$ respectively whose entries vanish on the diagonals of every exterior square.

**Theorem on paper.** At every root,
$$
 \boxed{\dim M^{\rm loc}\le200,\qquad \dim C^{\rm loc}\le231.} \tag{N1}
$$
In particular $\Delta$ on $\operatorname{Sym}^2 E\oplus\operatorname{Sym}^2 F$ has rank at least **808 on the 1008 local squares**. This follows by duality. A dependence among those rows is a signed matrix supported there with both pure blocks zero. It is centered by [the one-sided calculation](#a-test-for-the-lower-bound-at-the-same-triangle), so it belongs to $M^{\rm loc}$.

The proof uses the same norm comparison for the two signs. In the mixed case we can leave the part of $RY$ between the two mate eigenspaces free. For both spaces we can leave the entries on opposite strips free. Forced equality in the comparison removes these unknowns.

### What has to be prescribed

Use the blocks $P,R,C,Y,Z$ of [(7)](#completing-the-mixed-matrix), with $R$ denoting incidence. In each space kill the column at $x$ at cost at most 83. Then the principal block on $N[x]$ is zero, $Y\mathbf1=0$ and $Y^t\mathbf1=0$. Also $Z\mathbf1=0$. At a site $p$ the entries of $Y$ in both parent columns are zero. With $D=RY$, block multiplication gives
$$
\begin{array}{c|c|c}
 & D & ZR^t\\ \hline
 M & D^t=-D & -(C+I)Y-YP\\
 C_0 & D^t=D & CY-YP
\end{array}
$$
In each case $D$ has zero diagonal and kills constants. The centered label space splits into $L_+,L_-$ of dimensions six and seven for $P=+1,-1$.
* For $M$, set the two diagonal blocks of $D$ on these spaces to zero. This costs at most $\binom62+\binom72=36$.
* For $C_0$, require only the $L_+,L_+$ block to remain. This costs at most 63. Indeed a symmetric zero-diagonal matrix with zero sums on fourteen letters has dimension $91-14=77$, by independence of the fourteen sums. The same calculation on seven letters gives $21-7=14$. Repeating both rows and columns on each mate pair realizes the latter space.

For a site $ab$ read
$$
 g_{ab}=(ZR^t)_{ab,a}=\sum_{q\in K_a} Z_{ab,q}.
$$
By the support assumption $Z_{p,q}$ can be nonzero only between two different sites with a common parent. In fact for a nonedge with no common parent both common neighbors are sites. The row sums of $Z$ now give $g_{ab}=-g_{ba}$. Its label sums are the diagonal of $RZR^t$. Using $RC=2J-(I+P)R$, we have
$$
 RZR^t=
 \begin{cases}
 PD-DP & (M),\\
 -(I+P)D-DP & (C_0).
 \end{cases}
$$
In the first case the sums are opposite within each pair of labels. In the second they vanish by the block condition. Skew weights on the 84 nonmate pairs have sum map onto the thirteen-dimensional centered label space, since this graph is connected. Thus killing $g$ costs at most $84-13+7=78$ or $84-13=71$, respectively.

### A norm comparison on the remaining columns

Use the ordinary sums of squares of the entries of each individual matrix. The nonzero entries $Z_{pq}$ with common parent $a$ are determined up to the fixed sign by $Y_a(o)$, where $o\in O_a$ is the other common neighbor. This correspondence is a bijection of unordered nonmatched pairs in $K_a$ with $O_a$, as in [(L1)](#comparison-at-a-square). Thus
$$
 \|Z\|^2=2\sum_a\sum_{o\in O_a}Y_a(o)^2 .
$$
For $p=ab$ the two parent coordinates of $(ZR^t)_{p,*}$ vanish by the $g$ condition. At a different label $d$ only $q=ad,bd$ can contribute to the sum, ignoring nonexistent sites. Each ordered nonzero entry $Z_{p,q}$ occurs once among these sums, at the label of $q$ which is not the common parent. Hence
$$
 \| ZR^t\|^2\le2\|Z\|^2\le4\|Y\|^2. \tag{N2}
$$

To see the reverse bound, split the centered site space as $H=\ker R$ and $R^t L_+,R^t L_-$. On $H$ the eigenvalues of $C$ are $3,-4$. On the other two spaces they are $-2,0$ by the formula for $RC$. This splitting is orthogonal since $RR^t=11I+J-P$. On a block of $Y$ with site eigenvalue $c$ and label eigenvalue $p$ the multiplier giving $ZR^t$ is $-(c+1+p)$ for $M$ and $c-p$ for $C_0$. On $H$ these have absolute value at least two. Off $H$ the allowed blocks are exactly as restricted for $D$, since $R$ maps each $R^tL_\pm$ isomorphically to $L_\pm$. In the mixed case only $(c,p)=(-2,-1),(0,1)$ are allowed and both have absolute multiplier two. For $C_0$ only $(-2,1)$ is allowed, with absolute multiplier three.

This forces equality throughout (N2). In particular $Y_a$ vanishes also on $K_{\bar a}$. For $C_0$ only $(c,p)=(3,1)$ remains. For $M$ the only possible $H$ block is $(-4,1)$. Each difference $Y_a-Y_{\bar a}$ must then belong to $R^t L_+$. Write its entries as $h_b+h_c$ at site $bc$ with $h$ constant on mate pairs and of sum zero. Vanishing on $K_a$ gives $h_b=-h_a$ on the other six axes, so $h=0$. Hence $Y P=Y$. The skew symmetry of $D$ now removes the other off-diagonal block as well. We have proved
$$
 ZR^t=2Y,\qquad YP=Y,\qquad
 CY=-4Y\quad(M),\qquad CY=3Y\quad(C_0).
$$

### The last parameters

Equality for each two-term sum gives
$$
 Z_{ab,ad}=Z_{ab,bd}=Y_d(ab)
$$
when $a,b,d$ have distinct axes. Use zero for a missing term or an edge. If just one site exists the remaining term vanishes by equality. Symmetry of $Z$ and permutation of the three letters now make $Y_a(bd)$ symmetric in its letters, invariant under replacing any letter by its mate and zero for repeated axes. The resulting triple weights satisfy the pair sums by $Y\mathbf1=0$. This gives at most fourteen dimensions by [the pair-sum argument](#the-remaining-coefficients-at-eigenvalue-minus-four). In the mixed case the opposite sign moreover gives $Y_a(o)=-Y_d(ab)$ for $ab,ad$ opposite $a,o$. Thus $f_a=Y_a$ satisfies the local negative test with $u=0$. Indeed on the ordinary pairs this is (L1) using mate invariance, on opposite strips both sides vanish, and the sums at $x$ vanish. The [seven-axis bound](#why-the-negative-kernel-needs-all-seven-axes) gives at most three dimensions. In both cases $Y$ determines $Z$. The costs are therefore
$$
 83+36+78+3=200,\qquad 83+63+71+14=231,
$$
proving (N1). $\square$

If $m\ge551$, the restrictions of $M$ and $C_0$ to exterior squares must consequently have dimensions at least $351$ and $386$ respectively. For example, an upper bound of $350$ on the first dimension at any one root would suffice to prove $m\le550$. The estimates do not establish this bound.

### Testing only at the boundary

The two estimates on local solutions did not use any adjacency equation in the $O,O$ block. This lets us restrict the **test forms** as well as the **squares**.

Let $\mathcal B_\partial$ be the pure forms in $\operatorname{Sym}^2 E\oplus\operatorname{Sym}^2 F$ whose restriction to $H\times H$ vanishes. It has dimension
$$
 \binom{55}2+\binom{45}2-\binom{41}2-\binom{31}2=1190 .
$$
Let $\mathcal M_\partial$ be the mixed forms whose restriction to $H\times H$ vanishes, of dimension $2376-1200=1176$. No entry conditions are imposed on these two spaces. Write $\Delta_{\rm loc},\Sigma_{\rm loc}$ for the differences and the sums respectively on the local squares. Then
$$
 \boxed{\operatorname{rank}\Delta_{\rm loc}(\mathcal B_\partial)\ge808,\qquad
        \operatorname{rank}\Sigma_{\rm loc}(\mathcal M_\partial)\ge776.} \tag{N3}
$$

For the first assertion take a signed far matrix $X$ on the local squares in the annihilator of the indicated image. Put $P_1=I-J/99$. Then $L(P_1XP_1)$ is supported on $O\times O$. Indeed its mixed block is zero and the two pure blocks of $P_1XP_1$ are supported on $H\times H$, on which $L$ preserves support. Thus $LX$ differs from a matrix on $O\times O$ by $\mathbf1d^t+d\mathbf1^t$. But $LX$ vanishes on the diagonal and edges by the square signs. The diagonal on $N[x]$ forces $d$ to vanish there, and every site has a parent in $N$, so $d=0$. Now $LX=L(P_1XP_1)$ is centered, whence $(A+15I)X\mathbf1=0$ gives centering of $X$. All equations in the preceding proof at the root and labels therefore hold. The cost is again at most 200.

For the other assertion take an equal-sign far matrix $B$ on the local squares in the annihilator. Now $[A,P_1 B P_1]$ is supported on $O\times O$ because the mixed block of the centered compression is supported on $H\times H$ and the pure blocks commute. The difference $[A,B]-[A,P_1 B P_1]$ has entries $d_i-d_j$. The commutator vanishes on edges by equal signs and the two matchings of square terms. The edges meeting $N[x]$ connect the graph, so all $d_i$ agree. Thus $[A,B]$ is centered, giving $(A-14I)B\mathbf1=0$. Hence $B$ has constant row sums. It now costs at most 84 to kill its column at $x$, after which it is centered. The remaining proof costs $63+71+14$, giving $1008-232=776$.

For another application take $Z_S$ with three axes prescribed as in [the eight-label construction](#extension-from-eight-labels). On $Z_S\cap M^{\rm loc}$ both initial readings, at $x$ and on $D$, already vanish. If $a$ is prescribed, then $Z_{K_a,K_a}=0$ by the squares on $a$, and $g_{ab}=0$. Thus $g$ is a skew circulation on the eight remaining labels, with the four mate pairs missing. Its dimension is at most $28-4-7=17$. After killing $g$ the triple weights vanish since some labels are omitted. Hence
$$
 \dim(Z_S\cap M^{\rm loc})\le17,\qquad
 \dim\left(Z_S\big|_{\rm exterior\ squares}\right)\ge m-499.
$$
In particular $m\ge551$ forces at least 52 independent exterior restrictions for every choice of three axes, even under the additional conditions defining $Z_S$.

## Comparing the two spaces on the same columns

Fix any vertex $x$, and use $N,O,R,P,C,H$ as in [(7)](#completing-the-mixed-matrix). In particular $C$ denotes adjacency on $O$, and $R$ denotes label-to-site incidence. Compare the mixed space $M$ with the [centered commuting space](#removing-columns-of-periods) $C_0$. We have
$$
 \dim C_0=m+66
$$
by [dual_square_identity](../lean/Conway99/BalancedMargins.lean). Indeed each commuting matrix sends the constant vector into its span by the simplicity of the top eigenvalue, and $J-I-A$ realizes a nonzero constant output.

For any far symmetric matrix (zero diagonal and edges), let $\sigma$ exchange the diagonals on each square. Write $D_*=I+2A$ and put
$$
 \mathcal W_x=\{W=W^t\text{ far and centered, supported on }O\times O:
      D_* W D_*=49\sigma W\},\qquad w_x=\dim\mathcal W_x .
$$
**Theorem on paper.** At every root,
$$
 \boxed{2m\le1011+w_x.} \tag{W1}
$$
In particular $w_x\le90$ at one root suffices to prove $m\le550$. If $m\ge551$, then $w_x\ge91$ at every root. Even requiring a further zero column at any one site leaves at least 21 dimensions. The number 91 counts pairs of matrices, allowing one member of a pair to vanish.

**Proof.** Consider pairs $(X,B)\in M\oplus C_0$ with $Xe_x=B e_x=0$. This costs at most $2\cdot83$. Their principal blocks on $N[x]$ vanish by the two square rules. Also $X A e_x=B A e_x=0$. Thus the difference of the $O,N$ blocks belongs to the space
$$
 D_{p,a}=0\quad(a\in p),\qquad D\mathbf1=0,\qquad D^t\mathbf1=0.
$$
Its dimension is $14\cdot72-84-14+1=911$. The 1008 positions are the edges of a connected bipartite graph, since any two labels have a common incident site in this graph and every site has twelve incident labels. Thus the vanishing sums have just the one dependence.

Require the two blocks to agree. On centered matrices conjugation $W\mapsto D_* W D_*/49$ acts by $+1$ on the two pure blocks and $-1$ on the mixed block. This follows from the values $7,-7$ on $E,F$. The map
$$
 (X,B)\longmapsto W=B-X,\qquad
 X=(\sigma W-W)/2,\quad B=(\sigma W+W)/2
$$
identifies the resulting space with $\mathcal W_x$. For the reverse inclusion, $\sigma W$ is centered by the reflection equation, and both $W$ and $\sigma W$ have zero column at $x$. Moreover $\sigma W$ vanishes on the block on $N[x]$. The two block decompositions and the square signs now give the inverse. This proves $w_x\ge 2m+66-166-911$. A site has twelve neighbors among the 83 other sites. Its column in $W$ costs at most $71-1=70$ more. $\square$

The common $O,N$ block $Y$ has more zeros than the difference space used to count it. It vanishes on $K_{\bar a}$ in column $a$ because the two square rules have opposite signs across the matching. Also $RY=0$ since one equation makes it symmetric and the other makes it skew. Thus
$$
 Y\mathbf1=0,\qquad RY=0,\qquad
 Y_a\text{ supported on }O_a .
$$
These local conditions leave $14\cdot48-70=602$ dimensions before testing the site entries, by the [three-axis sum argument](#the-local-data). They do not say that the common block determines the pair.

### A binary test on 1071 squares

The whole pair **is** determined by one arbitrarily chosen entry of $W$ on each square wholly within $O$. No compatibility between the choices of diagonals is needed. Moreover a binary test on these same squares gives a sufficient criterion for the upper target.

Let $Z$ be the symmetric binary matrix given by a value on both diagonals of each such square and zeros elsewhere. There are [1071 variables](#remaining-equations). Put $D(Z)=AZ+ZA$ over $\mathbb F_2$. Impose the following linear conditions.
1. $Z\mathbf1=0$, and $D(Z)$ takes equal values on opposite diagonals of **all** squares.
2. $R Z_{OO} R^t=0$ and $D(Z)_{a,p}=0$ for $p\in K_{\bar a}$.
3. For each label $a$, $\sum_{p\in K_a} D(Z)_{a,p}=0$ and $\sum_{p\in O_a} D(Z)_{a,p}=0$.

Write $b_x$ for the dimension of this binary space. Then
$$
 w_x\le b_x,\qquad
 \operatorname{rank}_{\mathbb F_2}(\text{listed conditions})\ge981
 \quad\Longrightarrow\quad m\le550 . \tag{W2}
$$
One may omit redundant sums, which are displayed to describe the common block.

**Proof.** Use the saturated lattice of integral $W\in\mathcal W_x$. Reduction modulo two preserves its dimension since if $W$ is even then $W/2$ lies in the same lattice. This is the [integral reduction argument](../lean/Conway99/PrimeReduction.lean). The reflection equation gives $W\equiv\sigma W\bmod2$. Thus the reduction $Z$ has precisely the allowed support, even though $W$ may be nonzero on pairs of sites sharing a parent. In particular vanishing on a choice of one entry per exterior square makes $W$ even. A nonzero rational solution with those zeros could be scaled to a primitive integral one, a contradiction.

Both $X,B$ from the inverse are integral. Expanding the reflection shows
$$
 49 X=-24W+AW+WA+2AWA,\qquad X\equiv D(Z)\pmod2 .
$$
This gives the first condition and the vanishing on the opposite strip. The $N,N$ block of the reflection gives $4R W_{OO} R^t=0$ over the integers. Reduction **after division** gives the other condition. The last sums follow from the support and centering of $Y$. This proves (W2).

One can instead delete any one site $p$ before the binary test. Of its 71 nonneighbors among the sites, ten share each of its two parents, giving $71-20=51$ on exterior squares. The binary problem then has $1071-51=1020$ variables. A rank of at least $1000$ in that problem suffices by the 21-dimensional conclusion in (W1). Neither binary rank bound has been established.

## A binary test after removing 22 vertices

Here is a second use of reduction modulo two. It works on the full binary space, with **no centering condition**. We use [`square_rank`](../lean/Conway99/ParityRank.lean), which is already in Lean. The shortening and rank arguments below are on paper.

Write $Z$ for the symmetric far matrix with a common binary coordinate on both diagonals of each square. Define the matrix $\beta$ on the 2079 squares by
$$
 (\beta Z)_{ij\mid uv}=(AZ+ZA)_{ij}+(AZ+ZA)_{uv}.
$$
The choices of orientation in the Lean definition `turning` repeat rows or give zero, so the ranks agree. The matrix $\beta$ is alternating. Indeed its entry on two squares counts modulo two the ways to choose a diagonal in each, sharing one endpoint, with the other endpoints adjacent. In particular it is symmetric. The formal bound gives
$$
 2m+\operatorname{rank}\beta\le1968,\qquad
 \dim\ker\beta\ge 2m+111. \tag{B1}
$$
This kernel is larger in scope than the reductions of rational pairs in (W1). A binary vector below need not lift to such a pair.

### Seventy-one equations at a vertex

At **each** root $x$, the 84 rows through $x$ have rank exactly 71. Their support is among the 1008 squares meeting $N[x]$. In fact the two label endpoints of a diagonal belong to $N[x]$, and a change of $x$ to an adjacent vertex also stays there.

To prove the rank, by symmetry use a vector supported on those 84 squares. Its variables $u_{ab}$ on the nonmate pairs of labels occupy $Z_{ab}$ and $Z_{x,p}$ for the site $p=ab$. On a square with the single label $a$ and opposite site $bd$, the output is
$$
 u_{ab}+u_{ad}+u_{bd}.
$$
All triples of labels on distinct axes occur. If these triangle sums vanish, then $u_{ab}=t_a+t_b$. Indeed for mates $a,\bar a$ the quantity $u_{ab}+u_{\bar a b}$ is independent of the other label $b$, by the triangle sums and connectedness on the remaining axes. Use this quantity to fill the missing mate edge. Now all triangle sums on the complete graph vanish, and fixing one base label gives the potentials $t$. These cuts have dimension thirteen.

Conversely every such cut is in the kernel. At a square on a matched pair $a,\bar a$, either diagonal gives $t_a+t_{\bar a}$ under $AZ+ZA$. For the squares through $x$ the two values are both $t_a+t_{\bar a}+t_b+t_{\bar b}$. Indeed $u=R^t t$ on sites and $CR^t=2J-R^t(I+P)$, while on the label block the two terms use the mate permutation on the two indices. Exterior squares give zero. This proves the rank assertion.

Let $E_x$ now denote the 1071 exterior **squares** and $\beta_{*,E_x}$ the submatrix retaining all rows and only these columns. By (B1) and the 71 rows just found,
$$
 2m+\operatorname{rank}\beta_{*,E_x}\le1897,\qquad
 \dim\ker\beta_{*,E_x}\ge 2m-826 . \tag{B2}
$$
Thus rank at least 796 at **one** root would give $m\le550$. Conversely $m\ge551$ forces at least 276 independent vectors supported entirely on exterior squares at **every** root. Even $m\ge450$ would force at least 74. These are counts of binary vectors independent over $\mathbb F_2$.

### A square and three of its tips

Take **any** square $Q$ and designate **any** one of its sides $e$. Call the third vertex of the triangle on a side its tip. There are at least six choices of a root $x$ seeing the tip on $e$ and seeing none of the other seven vertices of the [completed square](#a-square-and-its-four-triangles), with $x$ itself outside those eight vertices. Indeed start with the twelve neighbors of the designated tip outside its triangle. Each opposite corner excludes at most one since it already shares a common neighbor with the tip inside $Q$. Each consecutive tip excludes at most one for the same reason. The opposite tip excludes at most two, counting that vertex itself if adjacent, since an adjacent pair has only one common neighbor. This leaves at least $12-2-2-2=6$ choices.

At such a root let $P'$ be the four corners and the three other tips, all sites. Set $S=N[x]\cup P'$, of size 22, and let $E(S)$ be the set of squares missing $S$. We have
$$
 |E(S)|\ge795,\qquad
 \boxed{\quad 2m+\operatorname{rank}\beta_{*,E(S)}\le1896.\quad} \tag{B3}
$$
In particular, if $m\ge551$ there is a **nonzero** binary $Z$ in $\ker\beta$ supported on any chosen 795 squares of $E(S)$. In matrix terms all columns on the 22 vertices vanish, and $\beta Z=0$ is imposed on **all** squares. Rank 795 on one such restriction would suffice to prove the upper target.

**Square count.** Each site lies in 51 exterior squares by the count in [(W2)](#a-binary-test-on-1071-squares). Each edge of $Q$ except $e$ belongs to a triangle wholly on sites. Together those three triangles and $e$ provide ten edges in $P'$. Each of the nine triangle edges lies on at least eight exterior squares. Of its twelve squares, any meeting a label must use an edge to a parent of one endpoint, and there are at most four such edges. The edge $e$ has a common parent completing its triangle. That parent cannot occur in a square on $e$, so at least ten of the twelve are exterior.

Start with $7\cdot51$ incidences and subtract one per occurrence of a chosen edge in an exterior square. On a square meeting $P'$ in $j>0$ vertices, at most $j-1$ of its sides were used, unless all four sides were chosen. The only such square is $Q$ since using a tip along the ten edges would give a chord. Hence the number of exterior squares touched is at most
$$
 7\cdot51-9\cdot8-10+1=276,
$$
proving the first inequality of (B3).

**One more independent row.** The row of $Q$ vanishes on the columns $E(S)$, since each term retains one corner. It is independent of the 71 rows through $x$, because it has a nonzero entry on an exterior square. To see this take opposite corners $p,r$ and the remaining two $q,s$. Of the twelve site neighbors of $r$, avoid $q,s$, the sites sharing a parent with $p$ (at most four by the two common-neighbor rule), and those adjacent to $q$ or $s$ (at most two by the unique triangles on $rq,rs$). This leaves a site $t$. It is nonadjacent to $p$, since $q,s$ are the only common neighbors of $p,r$. The square with diagonal $pt$ is exterior and meets $Q$ just at $p$. Its coefficient in the row of $Q$ is one, from the change $r\to t$. Thus at least 72 independent rows vanish on $E(S)$, giving (B3) by (B1). $\square$

The new rank requirement concerns a restricted matrix. The count proves existence of a nonzero binary vector **if** the upper bound fails. It has not ruled out that vector.

## Binary equations on a triangle

Continue with $\beta$ from [(B1)](#a-binary-test-after-removing-22-vertices). For vertices $D_0$ let $r(D_0)$ denote the rank of the rows belonging to squares that meet $D_0$. By symmetry this is also the rank using those columns. For every edge $xy$ and every triangle $T$,
$$
 \boxed{r(\{x,y\})=131,\qquad 172\le r(T)\le180.} \tag{B4}
$$
This bounds the dependencies between different vertex tests before adding equations outside the triangle. It is not a bound for the sum of ranks over different triangles.

### The three wing assignments

Write $T=\{1,2,3\}$, $U_i$ for the twelve neighbors of $i$ outside $T$, and $O$ for the sixty other vertices. Each wing is a matching and distinct wings are joined by perfect matchings. A point $p\in O$ sees a nonmatched pair in each wing. Conversely every nonmatched pair $b,c\in U_i$ has a second common neighbor in $O$, since the other wings see only one member of $U_i$ at a time. Denote the point by $p_i(bc)$.

A vector $Z$ supported on squares meeting $T$ has $3\cdot60+3\cdot12=216$ coordinates.
* $u_i(bc)=Z_{bc}=Z_{i,p_i(bc)}$ for nonmatched pairs of $U_i$.
* $\ell_{ij}$ on the matching from $U_i$ to $U_j$. For $a\in U_i$ matched across to $a'\in U_j$ the value is $Z_{a,j}=Z_{i,a'}$.

Each wing has axes given by its internal mates. Define for three letters on distinct axes of $U_i$
$$
 f_i(a,b,c)=u_i(ab)+u_i(ac)+u_i(bc).
$$
For each pair $b,c$ consider those letters $a$ for which $f_i(a,b,c)$ can be nonzero in the kernel of $\beta$ with the specified support. There are **at most four** such letters. Indeed, put $p=p_i(bc)$. The value of $AZ+ZA$ at $a,p$ is $f_i(a,b,c)$. The value at the opposite diagonal is zero if both common neighbors of $a,p$ are in $O$, since $Z$ vanishes on $O\times O$ and between $O$ and the wings. No common neighbor can be in $T$ or $U_i$. Each of the two remaining wings contributes at most two possible letters $a$, by matching its two neighbors of $p$ back to $U_i$.

If the squares used are confined to those meeting two vertices $i,j$ of $T$, the bound falls to **two** for the wings $U_i,U_j$. For $f_i$ to contribute, a common neighbor must now lie in $U_j$. Indeed, if the only common neighbor outside $O$ is in the third wing $U_k$, then the opposite diagonal joins $U_k$ to $O$. Here $u_k=0$ and the corresponding entry of $AZ+ZA$ vanishes. The two common neighbors cannot both be in $U_k$, by the matching. The same proof works whenever $u_k=0$.

On four letters from distinct axes the sum of the four face values $f_i$ is zero, by cancellation. If $f_i(a,b,c)=1$, each of the six letters on the other axes must complete at least one of $ab,ac,bc$ to another nonzero triple. With at most two possibilities per pair, only three further letters can occur in total. Thus in the two-vertex case all $f_i$ vanish.

### The common kernel of the three assignments

For every original edge the vector of all squares containing it belongs to $\ker\beta$. This follows from the cut calculation in [(B2)](#seventy-one-equations-at-a-vertex) at either endpoint, taking the potential on just the other endpoint. At $i$ such edge vectors on $iU_i$ can realize all cuts on the twelve letters in $U_i$. They affect no other $u_j$.

If the three $f_i$ vanish, each $u_i$ is a cut, by the same completion of the mate edges as for (B2). Subtract edge vectors to make all $u_i=0$. Now only the three functions $\ell_{ij}$ remain. For $a\in U_i$ and $b\in U_j$ off their matching, the value of $AZ+ZA$ at $a,b$ is the sum of the two $\ell_{ij}$ values at their matching edges. It must vanish when both common neighbors of $a,b$ are in $O$. For fixed $a$, among the eleven possible $b$, at most three have a common neighbor in a wing. These correspond to the mate of $a$, the mate of the match of $a$, or the match of $a$ in the third wing. Thus on the twelve matching edges we have equality along a graph of minimum degree eight, which is connected. Each $\ell_{ij}$ is constant. These three constants are supplied by the three central edges.

The resulting kernel has precisely $3\cdot11+3=36$ dimensions when all three vertices are allowed, and $2\cdot11+3=25$ for a pair. This follows by first reading the independent cuts on the allowed wings, then the three constants. In the pair case all three central edges still meet the pair. Thus the rank on the $2\cdot84-12=156$ squares at a pair is $156-25=131$. Also for the full triangle the assignment to **any one** $f_i$ is injective modulo the 36 dimensions. If that $f_i$ vanishes one can first subtract the cut on its wing, then apply the two-vertex argument to the remaining vector. It remains to bound the rank of one assignment.

### A bound for the binary triple assignments

Here is the abstract bound used to finish (B4). Take twelve letters on six axes of size two. Let $\mathcal F$ be a binary vector space of functions on the triples from distinct axes. Suppose the four face values sum to zero on every four letters from distinct axes. Suppose also that **in the union of supports** each pair occurs in at most four triples. Then
$$
 \dim\mathcal F\le8 .
$$

At a letter $a$ the link is the function $f(a,b,c)$ on the pairs from distinct axes among the other ten letters outside the axis of $a$. The union of supports of all link functions gives a graph $L_a$ with degree at most four. The kernel of the link map at $a$ has dimension at most one. To see this, if the link is zero, all triples avoiding the mate $\bar a$ vanish by the four-face equation. At $\bar a$ the remaining link has zero triangle sums and so is a cut on the graph of all nonmate pairs of the ten letters. Each side of a nonzero cut has size five, since at a vertex of the smaller side at most one vertex of the other side can be its mate and the degree is at most four. All five mate pairs must split. The cut therefore uses four edges at every vertex, exhausting the allowed support at $\bar a$. This proves the kernel assertion.

In the case of such a nonzero kernel, consider the link at $\bar a$. Its support graph is bipartite, with twenty edges. For any edge $bc$ of any link $L_z$, at least three of the six letters $d$ on the other axes beyond $z,b,c$ have $f(b,c,d)=0$ throughout the space. Indeed $bc$ has already used $z$ and has at most three further occurrences. For each of these $d$,
$$
 f(z,b,c)=f(z,b,d)+f(z,c,d). \tag{B5}
$$
In a bipartite link at most one term on the right can be nonzero. Hence the coordinate on each edge agrees identically with those on at least three other distinct edges. This gives link rank at most $20/4=5$, and dimension at most six including the kernel.

We may thus assume that each link map is injective. Fix one link $L_z$, with $n\le20$ edges. Order its edges uniformly at random and reveal their coordinates successively. Count an edge only if it increases the rank. Give each edge an independent uniform priority in $[0,1]$ to generate the order. Conditional on priority $t$ at $bc$, each of three equations (B5) determines its value from earlier coordinates with probability at least $t^2$. The three tests are independent at fixed $t$, since their right sides have disjoint edges. Thus the probability that $bc$ increases rank is at most
$$
 \int_0^1(1-t^2)^3\,dt=16/35 .
$$
If the endpoints have fewer than three common neighbors in $L_z$, at least one test has just one nonzero term. The bound becomes
$$
 \int_0^1(1-t)(1-t^2)^2\,dt=11/30 .
$$
The rank is the sum of the probabilities, since every order gives the same rank.

For $n\le19$ the first bound gives rank less than nine. For $n=20$ the graph is four-regular, and the same strict inequality follows from the second bound on any two edges, since $18\cdot16/35+2\cdot11/30<9$. For an adjacent pair to have three common neighbors their closed neighborhoods must agree. Exactly one exception is impossible, since any other neighbor of an endpoint with the same closed neighborhood would give a second exception on the triangle. With no exceptions, the graph is two disjoint complete graphs of order five. At each edge the three tests must then use the other three vertices in its component. So the link is a cut on each component, giving rank at most eight. This proves the abstract bound. Applied to the image of one $f_i$ it gives $216-36-8=172$ as claimed. $\square$

## Binary perimeters outside a neighborhood

In the [binary calculation](#seventy-one-equations-at-a-vertex) there is a large family of automatic solutions. For an arbitrary binary edge weight $w$ put
$$
 (\delta w)(Q)=\sum_{e\in Q}w_e,\qquad \mathcal P=\operatorname{im}\delta .
$$
Each edge contributes a cut at one endpoint, so $\mathcal P\subseteq\ker\beta$. Only square coordinates are used here. In particular **no triangle equation** is imposed on $w$. Compare the [surface complex](surface_cohomology.md), where triangles are also coordinates.

Write $L_x$ for the 1008 squares meeting $N[x]$, and $E_x$ for the 1071 others. Identify vectors on $E_x$ with vectors extended by zero. Define
$$
 c_x^{\rm per}=\dim(\mathcal P\cap\mathbb F_2^{E_x}),\qquad
 \eta_x=\dim\operatorname{image}
   \big(\ker\beta_{*,E_x}\longrightarrow\mathbb F_2^{2079}/\mathcal P\big).
$$
**Theorem on paper.** For every vertex,
$$
 \boxed{c_x^{\rm per}\le43,\qquad 2m\le869+\eta_x .} \tag{B6}
$$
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
$$
 2n\ge4h,\qquad h\ge5,
$$
the second bound coming from the two labels of a site and at least three more on a neighborhood cycle.

We show $n\ge13$. If $h=5$, all ten label pairs occur, and each site is joined to all three disjoint pairs. Two sites sharing a label have this label and the remaining disjoint pair as common neighbors. Thus they cannot be adjacent in the original graph and no other site can see both. There are exactly fifteen edges among the ten sites. The 74 outside sites have at most $74+15$ contacts with these ten sites, since only adjacent pairs can share an outside witness and each has just one. But the ten sites have $10(12-3)=90$ contacts to make.

If $n\le12$ there is now only the equality case $h=6,n=12$. Each label occurs four times, so the pairs used are the edges of a complete graph on six labels with a perfect matching removed. Denote the missing pairs by $a,a'$, $b,b'$, $c,c'$. These primes refer to the removed matching, which need not be the original mate matching. All degrees in $H$ are three by the distinct witnesses just proved. At $ab$ the neighbors must therefore be the three edges of a triangle on the four remaining letters. They are $a'b',a'c,b'c$ after naming the last pair. In turn the triangle of neighbors at $a'c$ must contain $ab$ and so must use $a,b,c'$. The same holds at $b'c$. Thus $a'c,b'c$ have common neighbors $ab,ac',bc'$ even before counting their common parent. This contradicts the two-neighbor condition.

Consequently any class of this second kind needs at least $\lceil3\cdot13/2\rceil=20$ ordinary edges. If there are $b$ such classes, the disjoint counts give
$$
 4j+20b\le420,\qquad
 20(j+b)\le420+16\cdot21=756 .
$$
Hence $j+b\le37$. Including the six dimensions for mate weights proves $c_x^{\rm per}\le43$. Finally (B2) gives $2m-826\le c_x^{\rm per}+\eta_x$, proving (B6). $\square$

The same argument applies to the [reductions of the rational pairs](#a-binary-test-on-1071-squares). If $m\ge551$, those reductions have dimension at least 91. At least $91-43=48$ independent classes of this more restricted kind remain after quotienting by arbitrary binary perimeters.

### Accounting for the kernel of the perimeter map

Let $h^1$ be the binary dimension of edge weights with zero sums on all triangles and squares, modulo vertex cuts, as in [the surface identity](../lean/Conway99/SurfaceIdentity.lean). Let $t$ be the dimension of triangle labels such that at every square the sum of the labels on the triangles of the four sides is zero. Then
$$
 c_x^{\rm per}+h^1+t\le44,\qquad
 2m+h^1+t\le870+\eta_x. \tag{B7}
$$
In particular $t\ge1$ by constant labels.

Indeed, take edge weights with zero square sums everywhere. The triangle sums of such a weight $w$ give labels in the space of dimension $t$. To check this, regard $w$ as a symmetric matrix supported on edges, and use $D(Z)=AZ+ZA$ over $\mathbb F_2$. The matrix $w+Dw$ has those triangle sums as constant entries on each triangle and is zero on nonedges. Since $A^2=A$ in this field, $D^2=D$, so $D(w+Dw)=0$. Reading at a nonedge gives the required four labels. Conversely assigning to each edge the label of its triangle realizes each such labeling with zero square sums. The kernel of the triangle reading modulo cuts has dimension $h^1$.

The normalization in the proof of (B6) clears a spanning tree and is unique modulo cuts. Before clearing the one constant weight the dimension for local vanishing is at most $7+37=44$. The kernel for global vanishing has dimension $h^1+t$ by the preceding paragraph. Rank and nullity give the first assertion, and (B2) gives the second.

## Binary edge weights at a triangle

Fix a triangle $T$ with wings $U_1,U_2,U_3$, exterior $O$ and $j=p_T$ prism mates. Put $W=T\cup U_1\cup U_2\cup U_3$. Consider binary edge weights with zero triangle sums everywhere and zero square sums on every square meeting $W$, modulo vertex cuts. Let $a_T$ denote the dimension of this space in this section. We claim
$$
 \boxed{h^1\le a_T\le14,\qquad j<12\ \Longrightarrow\ a_T\le12.} \tag{B8}
$$
In particular $h^1\le12$. If every triangle had twelve prism mates then [the pairing count](#pairing-cycles-and-prisms) would count every position on every cycle at every root. The link labels would satisfy $t_{i+2}=\bar t_i$ and have period four. Each cycle would have to be a grid cycle, since no site repeats. This contradicts [the grid packing argument](#excluding-six-grids-everywhere).

The difference $a_T-h^1$ bounds the contribution of edge weights with zero triangle sums to the square-coordinate space supported on squares wholly in $O$. In fact it is exactly the dimension of their exterior perimeter images under the stated local vanishing. This is separate from the 43 in (B6), where all edge weights were allowed and only one closed neighborhood was removed.

### Three values at each exterior point

Use a vertex cut to clear the edges on $T$ and from $T$ to its wings. This is possible by the triangle sum on $T$ and the single contact of each wing vertex with $T$. The remaining edges inside $W$ are automatically zero, by the triangles on the internal mates and the squares on the matchings across wings.

For $p\in O$ the two edges from $p$ into $U_i$ have the same weight $b_i(p)$ by the square through vertex $i$ of $T$. A cut at $p$ adds one to all three $b_i(p)$. Record the three differences
$$
 d_{ij}(p)=b_i(p)+b_j(p)\qquad(1\le i<j\le3).
$$

These differences determine the class. If they vanish, clear all the $b_i(p)$ by cuts. Suppose that a nonzero weight remains on the edges inside $O$, and let $P$ be its incident vertices. Each active edge $pq$ has its third triangle vertex in $O$ by the zero triangle sum. Now each of the six neighbors $u$ of $q$ in the wings is nonadjacent to $p$, since $pq$ has its triangle inside $O$. The other common neighbor $r$ of $p,u$ must be in $O$ and $pr$ must be active, by the square $p,q,u,r$. Different $u$ give different $r$, since $q,r$ already have $p$ as a common neighbor. Hence every vertex in $P$ has at least seven active neighbors.

Every active edge belongs to an exterior triangle. Thus each vertex in $P$ lies on at least four such triangles. The [exterior count](#the-full-neighborhood-of-a-triangle) gives $4|P|\le3(32-j)\le96$. On the other hand a set of $s$ vertices has average induced degree at most $3+11s/99$, by subtracting the constant part of its indicator and using the upper adjacency eigenvalue three on centered vectors. So $|P|\ge36$. This contradiction proves determination.

### Comparing the differences

For a fixed pair $i,j$, each exterior point $p$ gives four pairs $a,b$ with $a\in U_i$, $b\in U_j$, both adjacent to $p$. If $a,b$ are adjacent, the triangle forces $d_{ij}(p)=0$. Otherwise let $q$ be their other common neighbor. The square with diagonals $ab,pq$ forces $d_{ij}(p)=0$ for $q\in W$ and $d_{ij}(p)=d_{ij}(q)$ for $q\in O$. This partitions $O$ into classes, some forced to zero.

Each free class has at least six points. Read its points as distinct pairs of labels in $U_i$. At an endpoint $a$ of a pair the two choices of $b$ require two other pairs incident at $a$ in the same class. They are distinct since otherwise $p,q$ would have at least three common neighbors. Thus the simple graph of pairs has minimum degree at least three on its used vertices, requiring at least six edges. There are at most ten free classes, and at most nine if $p_T<12$, since then some cross edge between these two wings completes a triangle outside the wings. Indeed in this case at least one exterior point is forced to zero by an adjacent contact pair.

After setting the first difference to zero the other two must agree, by the pointwise sum relation. Apply the class argument to their common value using **both** comparisons. At a letter of the wing shared by these two comparisons there are now four distinct further pairs, two from each comparison. Again equality of two witnesses would give three common neighbors. The minimum degree at the used letters is at least five, so each free class needs at least fifteen points. This allows four classes, or at most three if $p_T<12$. The two successive readings cost at most $10+4$ or $9+3$, proving (B8). $\square$

The [formal identity](../lean/Conway99/SurfaceIdentity.lean) $m_2+h^1=253+h^2$ concerns the binary dimension $m_2$. In particular (B8) puts it in $241+h^2\le m_2\le253+h^2$. The comparison with the rational dimension is $m\le m_2$. A lower estimate for $m_2$ alone does not give a lower estimate for $m$.

## Eight zero columns with no exterior triangle

At **every** root $x$ one can take three axes and one label on a fourth, so that every triangle has a vertex in the closed neighborhood of the resulting eight-set $S$ (including $x$). For this choice the following assertions hold on paper.

* $\dim M_S\ge m-526$ and $\dim Z_S\ge m-541$. Thus $m\ge551$ forces dimensions at least 25 and 10 respectively.
* No nonzero member of $Z_S$ is a combination of at most four triangle rotations. A nonzero member of $M_S$ using at most four rotations must use all four on a cycle at $x$.
* In the system on 84 sites the local dimension becomes 299, so there are 1499 parameters. A kernel of dimension at most nine here would give $m\le550$. The exclusion of short combinations by itself does not give that estimate.

### Choosing the seven labels

There are 140 triangles wholly among the sites at $x$. Each uses six distinct labels. For each such triangle $L$ let $d_L$ count the axes on which both labels are used. Then
$$
 \sum_L d_L\le84.
$$
Indeed, a double occurrence on the axis $a,b$ uses an edge of $L$ crossing between the two corresponding strips. These edges form a matching of size twelve, and each edge has only one triangle.

Choose the seven **unselected** labels as three full axes and one extra label uniformly. A triangle using three full axes survives with probability $1/35$. One using two full axes and two further labels on different axes survives with probability $2/(35\cdot8)$, by the two choices of which further label is the extra one. The other triangles cannot survive. Each probability is at most $d_L/105$, so the expected surviving number is at most $84/105<1$. Choose a set with none. Here surviving means that all three sites use only unselected labels. The other seven labels are the selected ones. The exterior consists of the eighteen sites on the unselected labels.

### The dimension count

For $Z_S$ the extra label costs at most 59 more conditions after the three axes. Thus the loss is at most $482+59=541$. To estimate $M_S$, first prescribe $Xe_x=0$. In the skew block $B_{N,N}$ it suffices to kill the rows corresponding to selected labels. This costs at most $78-\binom62=63$, since a skew matrix with zero row sums on the other seven labels is still allowed. More explicitly, the rank of the row reading on any subspace is bounded by its rank on the whole centered skew space. The chosen columns $Y_a$ then belong to $H$ as before, so the remaining cost is at most $3\cdot107+59$. The total is $83+63+321+59=526$.

For $Z_S$ the extra column can also be set to zero directly in (7). Its mate then has 48 parameters supported off their axis. Three whole axes still give a surjective sum map, so the dimension of local data is $3\cdot107+48-70=299$. Equation (7) and the remaining readings apply unchanged.

### Excluding four rotations

Suppose a nonzero combination of at most four distinct rotations with nonzero coefficients has all columns on $S$ zero. No triangle in it contains a vertex $s\in S$. In fact if $h$ of them contain $s$, with $1\le h\le4$, those rotations give a nonzero entry on each of the $4h(7-h)\ge24$ sites in the column at $s$ with exactly one parent on a used axis. Every other rotation can affect at most two of these sites.

Some $s\in S$ has a neighbor on one of the triangles by the choice of $S$. At $s$ the rotations now contribute link differences or zero. A nontrivial dependence needs a full cycle, hence all four rotations are used on a four-cycle. Write the four triangles as
$$
 L_i=\{r_i,u_i,u_{i+1}\},\qquad i\in\mathbb Z/4,
$$
where $r_i$ are labels at $s$ and $u_i$ sites. The four $r_i$ are distinct. Opposite triangles are disjoint, so the four intersections $u_i$ and hence the remaining vertices $r_i$ are intrinsic to the set of triangles. If another member of $S$ saw any of these triangles, it too would have to see all four $r_i$, contradicting the common-neighbor bound. Thus $s$ is unique and the $u_i$ lie outside the closed neighborhood of $S$.

If $s\ne x$, all four triangles lie among the sites at $x$. Consecutive $u_i$ cannot have a common label at $x$ because their edge already has its triangle among those sites. Opposite $u_i$ already have two common neighbors on the four-cycle, and cannot have a common label either. This would require eight distinct unselected labels where there are only seven.

It remains to consider $s=x$. Write $f_i=e_{r_i}$ in the label space and $F_1=\sum_i f_i\wedge f_{i+1}\ne0$. Up to a common nonzero scalar the circulation on these four triangles is
$$
 K=\sum_i(e_{u_i}-e_{r_i})\wedge(e_{u_{i+1}}-e_{r_i}).
$$
Indeed the oriented differences on a single cycle have just their constant relation. In the block notation of (7), the column of $R$ at $u_i$ is $f_{i-1}+f_i$. It follows that
$$
 K_{N,N}=0,\quad K_{N,O_x}R^t=-F_1,\quad
 R K_{O_x,O_x}R^t=2F_1,
$$
where the last expansion uses $\sum_i f_{i-1}\wedge f_{i+1}=0$. Since $K\mathbf1=0$ and $K e_x=0$, expansion of $-7P_F K P_E$ gives
$$
 7(P_F[A,K])_{N,N}=F_1-PF_1-F_1P .
$$
Left and right multiplication by the mate permutation $P$ are commuting involutions. The operator on the right has possible eigenvalues $-1,1,3$, hence is invertible. This contradicts the extra vanishing required in $Z_S$. $\square$

## A square and its four triangles

There is a different eight-vertex set on which we can account for **all** combinations of rotations. For a square $Q$ let $S(Q)$ consist of its four corners and the third vertices of the triangles on its four sides.

**Theorem on paper.** Some square $Q$ satisfies
$$
 \boxed{\quad\lambda_{S(Q)}\le317,\qquad
 \dim\operatorname{image}(M_{S(Q)}\to M/R)\ge m-548.\quad}
$$
In particular $m\ge551$ forces three independent classes that have representatives vanishing on all eight columns simultaneously. At these eight vertices all corresponding closed neighborhood blocks vanish as well. This result is independent of the projected block condition in the preceding section. The argument works directly from the ordered-triangle readings, without the six-grid exclusion or a numerical cap on grids or prisms.

Choose a uniform ordered triangle $T=(x,y,z)$. Use its wings $U_x,U_y,U_z$ and exterior $O$ as in (1). Choose $a\in U_x$ uniformly, let $q$ be its matched vertex in $U_y$, and let $b,c$ be the mates of $a,q$ within their respective wings. Write $d$ for the third vertex of the edge $aq$. Then
$$
 Q=(x,y,q,a),\qquad S=S(Q)=T\cup\{a,b,q,c,d\}.
$$
Put $P_0=1$ if $d\in U_z$, and zero otherwise. The mean of $P_0$ conditional on $T$ is $p_T/12$. The triangle in $U$ containing $a,q,d$ when $P_0=1$ is a prism mate of $T$, and each prism mate supplies one choice.

### Cost of the five extra columns

The eight vertices are distinct. A tip (the third vertex on a side) is adjacent to no other corner, since each edge has only one triangle. Consecutive tips cannot be adjacent by the matching property at the intervening corner. Thus only the two edges between opposite tips may occur in addition to the twelve edges of the four triangles. Let $h$ count these edges, including $zd$ when $P_0=1$.

The total column cost is at most $503-8h$ and the cost **after** $T$ at most $290-8h$. Here are details accounting for possible dependencies. For a set of $s$ vertices write $e,\bar e$ for its numbers of edges and nonedges, $w$ for its number of induced paths on three vertices and $f$ for its number of induced squares. The number of square coordinates touched by the columns is
$$
 84s-12e-\bar e+w-f.
$$
This is inclusion-exclusion. Each induced path belongs to just one square. From this count subtract the $s$ column sum equations and the $\bar e$ mixed equations on nonedges within the set. They are independent for $S$. There is an exterior vertex seeing none of $S$, since there are at most $8\cdot14-24=88$ outgoing edges and 91 outsiders. For $i\in S$, the square with diagonal joining $i$ to this vertex meets $S$ only at $i$, and its variable occurs only in that column sum among these equations.

Each $j\in S$ has a private neighbor outside $S$ seeing only $j$ in $S$. Indeed the number of unavailable neighbors is bounded above by
$$
 \deg_S(j)+\sum_{b\in S\setminus\{j\}}(2-A_{jb})=14 ,
$$
and there is double counting because $j$ belongs to a triangle in $S$. For a nonedge $ij$ of $S$, take such a private neighbor $v$ of $j$. The square with diagonal $iv$ meets $S$ only at $i$, since $v$ sees only $j$ there and $ij$ is a nonedge. After the sum equations are accounted for, its variable occurs only in the mixed equation at $ij$. This proves independence. Moreover for sums at the five added vertices and for all nonedges in $S$ the private variables can be taken on squares missing $T$. For the latter, use the endpoint outside $T$ as $i$. Thus the subtraction works also on the kernel of the three earlier columns.

For $h=0$ we have $e=12,\bar e=16,w=16,f=1$. The path count is the sum of the binomial coefficients of the degrees taken two at a time, minus three per triangle. Each additional edge increases $w$ by four and adds at least two squares. This gives $503-8h$. The three original columns account for $84\cdot3-12\cdot3-3=213$ of the count including the subtraction, proving the incremental assertion.

### Rotations on triangles in the exterior

There are $32-p_T$ triangles wholly inside $O$. Measure their rotations on $a,b,q,c$ in order. A triangle meeting one of these columns by adjacency gives a link difference there. Use its first such column, so the resulting rank $g_1$ is at least three quarters of the number of triangles seen. To estimate misses it is enough to use $a,b$.

Write $J_0=\mathbb E_T p_T$. At the root $x$, a triangle $L$ wholly among its 84 sites uses $6-d_L$ axes in the notation of the preceding section. There are $1+d_L$ choices for the axis of $T$ avoiding it and $d_L$ choices of the second axis at $x$ still avoiding it. Also
$$
 \sum_L d_L=84-\sum_{T\ni x}p_T .
$$
Indeed of the twelve crossings between mate strips, a crossing with third vertex a label is precisely a prism mate at that axis. All other crossings occur in triangles among the sites. Since $d_L\le3$, the expected number of misses at $a,b$ over both choices of axes and the root is at most
$$
 \mathbb E_x\frac{\sum_L d_L(1+d_L)}{7\cdot6}
 \le\frac4{42}(84-7J_0)=8-\frac23 J_0 .
$$
Consequently
$$
 \mathbb E g_1\ge18-\tfrac14 J_0 .
 \tag{8}
$$

### Rotations from cycles in two wings

For each cycle $C$ of the pairing graph at $x$ avoiding the axis of $T$, form the signed sum of the rotations on its links so that its changes at $x$ are consistent oriented differences. This rotation combination vanishes at $x$ by cancellation and at $y,z$ by support. Its skew circulation $K_C$ is supported on $U_x\cup O$. For a label $a\in U_x$ occurring once, let $p,r\in O$ be the endpoints of its link. Then
$$
 ([A,K_C] e_a)|_{U_z}=\pm(A(e_p-e_r))|_{U_z}.
$$
In fact $K_C e_a$ is that signed difference and $K_C A e_a$ vanishes on $U_z$. The two pairs of neighbors of $p,r$ in $U_z$ are disjoint, since their edge already has its triangle. Each pair identifies the site uniquely at the root $z$. Thus for a fixed label these vectors from different cycles are projectively distinct and ternary of squared length four.

If $t$ such cycles are read at that label, they give rank at least $2t/3$ for $t\le4$ by the [plane bound](#cost-of-the-longer-cycles). There are at most five links on a label with both endpoints in $O$, and a fifth is possible only when the label belongs to a prism mate of $T$, by the count in (1). At $t=5$ use rank at least three, a loss of $1/3$ relative to $2t/3$.

Let $u_C$ count the axes on which the cycle uses either one label once or both labels once each. For the chosen axis $a,b$, assign a qualifying cycle first to $a$ if present, otherwise to $b$. Those assigned to $b$ have zero reading at $a$. This gives the two rank estimates successively. Do the same at $y$ for $q,c$. The readings at $U_z$ separate these two families, as a circulation supported on $U_y\cup O$ has no contribution between $U_x$ and $U_z$, and conversely. Also none of the rotations on $O$ measured in (8) contribute between wings. Thus the additional rank $g_2$ beyond $g_1$ satisfies
$$
 7\mathbb E g_2
 \ge \mathbb E_x\sum_C\frac{2(7-j_C)}9 u_C-\frac79 J_0 .
 \tag{9}
$$
Indeed the excluded axis avoids $C$ in $7-j_C$ ways, and the next axis has six choices. The two roots contribute equally since the matching sends a uniform $a$ to a uniform $q$. Each of the four labels tested belongs to a prism mate with probability $J_0/12$, accounting for the subtracted term.

### Putting the ranks together

We prove
$$
 \mathbb E(\lambda_T-g_2)<46+\frac5{12}J_0 .
 \tag{10}
$$
Use $\lambda_T\le\widehat\lambda_T$ and (2) with the separate projections in the simultaneous readings, and (9). Since $\mathbb E_x\sum_C p_C=7J_0$, it suffices to bound the following expression strictly below 175 at each root,
$$
 -7r_x+\sum_C\left(
 21-2j_C-\frac{47}{36}p_C-2[\,C\text{ is a grid}\,]
 +\frac{\ell_C-b_C-a_C}{2}
 -\frac{2(7-j_C)}9 u_C\right).
 \tag{11}
$$
In this formula the fraction involving $b_C,a_C$ is set to zero on grids, as in the omitted terms in the simultaneous readings. The additional coefficient $11/36$ of $p_C$ is $5/12-1/9$ after accounting for the prism loss in (9).

Charge $25/12$ for each site, giving $175$ in all. A grid costs $21-4-47/9-2-20/9<25/3$. A nongrid four-cycle costs $31/3-a_C/2$, an excess of $2-a_C/2$. For the other lengths we use the following estimates.

* For five, $p_C=5-j_C$, $u_C=j_C$, $b_C=5$ and $a_C\ge1$. Substitution gives less than $125/12$ for $3\le j_C\le5$.
* For six with three axes and distinct labels, $u_C=3$, giving cost at most $15-8/3<25/2$. If a label repeats, it occurs twice at distance three. Its mate cannot occur, since the four other positions neighbor one of its occurrences. The other four labels are distinct, as observed in the earlier cycle count. Thus the signed sum is supported on just the repeated axis, which must be a pivot. We have $a_C\ge2$, $b_C=5$, $u_C=2$. This gives at most $15-1/2-16/9=25/2+2/9$.
* For six with at least four axes, at most one label repeats. With four axes at least two of them occur once, so the cost is at most $13+1/2-4/3<25/2$. For five or six axes already $21-2j_C+1/2$ suffices.
* For seven, $b_C\ge5$ since four labels supply only six pairs. With three axes one occurs three times. Its cyclic gaps are $2,2,3$ since adjacent labels are on different axes. Each gap of two gives mates as a label cannot repeat at distance two. Thus $p_C\ge2$, and the cost is at most $15+1-2(47/36)<175/12$. With at least four axes the cost is at most 14.
* At eight, $b_C\ge5$ gives at most $15+3/2<200/12$. From nine onwards $27/2+\ell_C/2<25\ell_C/12$ suffices.

Let $v$ be the number of six-cycles incurring the possible $2/9$ excess. The total excess in (11) is at most
$$
 2n-\tfrac12 A_4+\tfrac29v-7r_x\ \le\ n+\tfrac29 v-6r_x
$$
by (4). For $r_x=0$ there is neither exception and all costs are strictly below the charge. For ranks one and two use $n\le2,6$ respectively and $v\le14$. For rank three, if six or fewer axes occur in the $n$ rows, then $n\le15$ since they use four sites apiece out of at most sixty. With all seven axes present $n\le14$ by the plane bound. Thus $n+2v/9<18$ by $4n+6v\le84$. At ranks at least four the same length budget gives $n+2v/9\le21<24$. This proves (11), and (10) follows since $147+175=7\cdot46$.

Finally both extra ranks come from the rotation kernel on $T$, so
$$
 \begin{aligned}
 \mathbb E\lambda_S
 &\le \mathbb E(\lambda_T-g_2)+290-8\mathbb E P_0-\mathbb E g_1\\
 &<46+\tfrac5{12}J_0+290-\tfrac23J_0-18+\tfrac14J_0=318 .
 \end{aligned}
$$
The prism terms cancel. This proves the claimed integer bound. $\square$

## The full neighborhood of a triangle

There is a second, exact calculation at a triangle. It separates the loss in prescribing local data from the solutions undetected by those data. In particular it describes the latter using a skew matrix on the sixty outside vertices. It works also when the cubic graph on the wings is disconnected.

Let $T$ be any triangle, $U=\bigcup_{a\in T}U_a$, $W=T\cup U$, $O=V(G)\setminus W$. Put $c$ equal to the number of connected components on $U$ and $j=p_T$ equal to the number of prism mates. Write
$$
 J_T=\{X\in M:X_{WW}=0\},\qquad
 d_T=540-\operatorname{rank}(X\mapsto X_{WW}\text{ on } M).
$$
Here $J_T$ denotes a space, independently of any grid indicator used elsewhere.

The $540$ is $213+3\cdot109$. The three columns at $T$ determine each principal wing block by the square sign. When the three columns vanish, the three wing indicators are killed by $X$, since $XA=-(A+I)X$. Each remaining cross block of size $12\times12$ vanishes on a perfect matching and has all row and column sums zero. That leaves $132-23=109$ dimensions, as in the [two-wing calculation](edge_windows.md). The single dependency among the sums follows from connectedness of the bipartite graph off the matching.

There are exactly $32-j$ triangles contained in $O$. In fact the $36-3j$ cross edges of wings not in an internal triangle have their triangle vertex in $O$. A point $o\in O$ sees two points in each wing and eight in $O$. If $d_o$ of the local pairs at $o$ lie in $U$, then $1+d_o$ lie in $O$. Sum over $O$ and divide by three. Each triangle inside $O$ gives a rotation in $J_T$, so define
$$
 e_T=\dim J_T-(32-j)\ge0 .
$$
Thus for **every** $T$,
$$
 \boxed{m=572-j+e_T-d_T,\qquad
 450\le m\le550\quad\Longleftrightarrow\quad
 22-j\le d_T-e_T\le122-j.}
$$
In particular even if the exterior rotations accounted for the entire invisible space, they would give no ceiling below $572-j$ without a lower estimate on $d_T$. We next give a smaller system for $e_T$.

### Lifting an invisible matrix

On $U$ use the space $L$ of functions of sum zero on each wing and on $O$ the space $D_0$ of functions of sum zero. Extend both by zero elsewhere. Their direct sum is $E_T\oplus F_T$ in the notation above. Indeed a centered vector vanishing on $T$ has both projections vanishing on $T$ precisely when it sums to zero on each wing. Put
$$
 H=\{a\in L:Aa=3a\},\qquad E^o=E\cap D_0,\quad F^o=F\cap D_0.
$$
Write $G_0$ for the space of $ab^t+ba^t$ and their sums with $a\in H,b\in F^o$. Then
$$
 \dim H=c-1,\qquad \dim E^o=18,\qquad\dim F^o=7+c.
$$
The last two are the [outer dimensions](outer_modes.md). For the first, the cubic graph has eigenvalue three precisely on functions constant on components, by summing squared differences along its edges. Each component has equal sizes in the three wings by the matchings. A centered such vector has adjacency quotient three on the entire graph and thus belongs to $E$. There is no vector in $F\cap L$ since the cubic graph has least eigenvalue at least $-3$.

**Lemma.** The space of all symmetric mixed $X$ with $Xe_a=0$ on $T$ and $X_{UU}=0$, before imposing any other support or square conditions, consists precisely of
$$
 X=[A,K]+G,\qquad K^t=-K,\qquad
 K\text{ supported on }O\times O,\quad K\mathbf1=0,\qquad G\in G_0 .
$$
The kernel in $(K,G)$ has dimension $\gamma=153+\binom{7+c}{2}$.

**Proof.** Each term on the right is mixed since $A^2+A=12I+2J$, and has the asserted zeros. The allowed $K$ form $\Lambda^2D_0$. Those commuting with $A$ split as $\Lambda^2 E^o\oplus\Lambda^2 F^o$, because their images lie in $D_0$ and are invariant under $A$. This gives $\gamma$. Also $[A,K]$ kills $H$ and a member of $G_0$ killing $H$ is zero, so the two images are disjoint.

To check surjectivity, first take all mixed forms killing $T$, a rectangle of size $51\times41$. Their restrictions to $L$ give exactly all symmetric forms on $L$ vanishing on $H\times H$. Indeed $P_E:L\to E_T$ is injective and $P_F:L\to F_T$ has kernel $H$. On a basis of $L$ starting with $H$ one can prescribe all entries of the unsymmetrized pairing outside the rows corresponding to $H$, then symmetrize. Thus imposing $X_{UU}=0$ costs $\binom{34}2-\binom c2$ conditions. Here the wing sums vanish, so restriction to $L$ tests the whole principal block. The remaining dimension is
$$
 51\cdot41-\binom{34}2+\binom c2
 =1530+\binom c2
 =\binom{59}2-\gamma+(c-1)(7+c).
$$
This is precisely the dimension of the proposed image. $\square$

### Eliminating all outside edges

Use only skew $Z$ supported on **nonedges inside $O$**, with $Z\mathbf1=0$, and $G\in G_0$. Put $Y=[A,Z]+G$. On this domain let $\mathcal L_T$ give the left-hand sides of the following equations.

1. For every square $iujv$ require $Y_{ij}+Y_{uv}=0$.
2. On each triangle inside $O$, require the sum of its three edge entries to be zero.
3. On each triangle $uab$ with $u\in U$, $a,b\in O$, require $Y_{ab}=0$ and $Y_{ua}+Y_{ub}=0$.
4. On each triangle $uva$ with $u,v\in U$, $a\in O$, require $Y_{ua}=Y_{va}=0$.

Then
$$
 \boxed{e_T=1290+\binom c2-\operatorname{rank}\mathcal L_T .}
$$

**Proof.** Split the skew matrix of the lemma as $K=Z+B$, where $B$ is its part on edges of $O$. The zero diagonal of $X$ forces $B\mathbf1=0$, hence $Z\mathbf1=0$. On a triangle with cyclic edge weights $b_1,b_2,b_3$, the edge entries of $[A,B]$ are $b_3-b_2,b_1-b_3,b_2-b_1$. With all three weights available, the image is the sum-zero plane and one constant is free. With just one available, the corresponding output vanishes and the other two outputs are opposite. With none available all three entries must vanish. These are precisely conditions 2 to 4, since the $W$ block already vanishes. The edge weights cancel in the square equation.

Conversely choose $B$ by these rules. There are exactly $32-j$ free parameters. Its row sums automatically vanish. Indeed for any skew matrix $K=Z+B$,
$$
 \sum_{h\sim i}[A,K]_{ih}=-(B\mathbf1)_i-2(Z\mathbf1)_i .
$$
The first half of the commutator sums to zero by skew symmetry on $N(i)$, and the second counts common neighbors. Also $\sum_{h\sim i}G_{ih}=0$ since $G$ is mixed with zero diagonal. Thus $X$ zero on edges gives the row sums and then its diagonal vanishes. This proves that the preimage of $J_T$ has dimension $\dim\ker\mathcal L_T+32-j$. Subtract $\gamma$ from the lemma.

Finally there are $\binom{60}2-240=1530$ unordered nonedges inside $O$, and their graph is connected since its minimum degree is 51. Thus the centered skew weights on them have dimension $1530-59$. The formula follows from
$$
 1530-59+(c-1)(7+c)-\gamma=1290+\binom c2 .
 \qquad\square
$$

The rank comparison still required for the proposed interval is
$$
 1312-j+\binom c2
 \le \operatorname{rank}\mathcal L_T+d_T
 \le1412-j+\binom c2 .
$$
This does not assume connected wings or discard the $(c-1)(7+c)$ possible correction terms. It leaves two issues, the independence of the outside equations modulo the explicit kernel and the extension of prescribed neighborhood blocks.

## Matrices supported outside a triangle

Fix a triangle $T$. Keep the notation $W=T\cup U$, $O$ for the sixty points outside $W$ and $c$ for the number of components on its 36 neighbors $U$. Let $M^o$ consist of the elements of $M$ supported on $O\times O$. Let $C^o$ be the analogous space of commuting symmetric matrices with zero diagonal and edges and **equal** entries on opposite diagonals. The following bounds use only support, adjacency quotients and successive restrictions. In particular they address the [outer column question](outer_modes.md#what-the-36-columns-leave) for the original square matrices.

**Theorem on paper.** With $r=7+c$,
$$
 \boxed{\dim M^o\le3r-5=16+3c,\qquad
        \dim C^o\le3r-4=17+3c .}
$$
In particular $\dim M^o\le34$ for every triangle and at most 19 for connected $U$. The existing uniform bound in [OuterGram.lean](../lean/Conway99/OuterGram.lean) is 45. These bounds concern vanishing of the **entire columns** of $W$. Vanishing only of the principal block on $W$ is a different condition. We first prove two exclusions for a single column. A [six-contact bound](#six-contacts-and-eight-neighbors) and a [choice of order](#choosing-the-columns-in-order) then give the theorem.

### A restriction on the support of a single column

For $i\in O$ let $L_i$ be the set of vertices opposite $i$ in squares entirely inside $O$. Then $|L_i|\le15$. Here is the count, as in the [outer link calculation](outer_surfaces.md#degrees-at-a-vertex). Put $D_i=N(i)\cap U$, $H_i=N(i)\cap O$. These have sizes six and eight. If $d_i$ pairs of the matching in $N(i)$ lie in $D_i$, then $1+d_i$ pairs lie in $H_i$. The number of nonmate pairs in $H_i$ is $27-d_i$. For $a\in U\setminus D_i$ let $l_a$ count its neighbors in $D_i$. Then $\sum l_a=18-2d_i$ by cubicity, among thirty possible $a$. Each $l_a=0$ gives a different pair in $H_i$ with opposite vertex $a$ outside $O$. Subtract at least $12+2d_i$ such pairs, giving $|L_i|\le15-3d_i$.

**Lemma.** No nonzero $3$-eigenvector is supported on $L_i$.

**Proof.** First we show that a subset $P\subseteq L_i$ of size $n\le7$ induces a graph of spectral radius strictly less than three. For degrees $d_y$ inside $P$, count pairs from $P$ with a common neighbor outside $P$, with multiplicity. There are exactly
$$
 n(n-1)-|E(P)|-\sum_{y\in P}\binom{d_y}2
   =n(n-1)-\frac12\sum_{y\in P} d_y^2 .
$$
Each point of $P$ has six neighbors in $U\setminus D_i$ and two in $H_i$. Both sets are outside $P$ and together have 38 points. They contribute at least $8n-38$ pairs, since $s$ contacts give at least $s-1$ pairs. Thus
$$
 \sum_{y\in P}d_y^2\le48 .
$$
For $n\le5$ use the nonnegativity of the pair count, and for $n=6,7$ use $2n(n-1)-2(8n-38)\le48$.

Write $B$ for the induced adjacency, $\rho$ for its spectral radius and $\Delta$ for the maximum degree. Suppose $\rho\ge3$. First take $\Delta\le4$ and a nonnegative vector $v$ with $Bv=\rho v$, $\sum v_i=1$. The off-diagonal entries of $B^2+B$ are at most two. Therefore
$$
 (14-d_y)v_y\le 2,\qquad
 \max v_y\le1/5,\qquad
 14\|v\|^2\le2+\tfrac15\sum d_y v_y=2+\rho/5.
$$
But $\rho^2=(\sum d_y v_y)^2\le48\|v\|^2$, contradicting $14\rho^2>48(2+\rho/5)$ for $\rho\ge3$.

If $\Delta\ge5$, take a vertex of this degree. Its neighbors in $P$ induce a matching with possible isolated points, with adjacency $Q$. Put $B_0=(3I-Q)^{-1}$. Then $0<B_0\le I/2$ in quadratic form order, with row sums $1/2$ at matched points and $1/3$ at isolated ones. For $\Delta=6$ there are no other points. The neighbors cannot all be matched since that would give $\sum d_y^2=60$. Thus $3-\mathbf1^t B_0\mathbf1>0$, proving $3I-B$ positive definite by the Schur complement. For $\Delta=5$, at least one neighbor is isolated. The first diagonal entry of the Schur complement is strictly greater than $1/2$. If an extra point exists it is nonadjacent to the chosen vertex and sees at most two of its neighbors. Its incidence vector $a$ gives second diagonal $3-a^t B_0a\ge2$ and off-diagonal $-\mathbf1^t B_0a$ of absolute value at most one. Again $3I-B$ is positive definite. This completes the spectral-radius argument.

Now a real nonzero $3$-eigenvector is centered, so has both signs. The smaller of its two sign sets inside $L_i$ has at most seven members. Its induced adjacency applied to the absolute values on that set dominates three times those absolute values. This contradicts the preceding argument. Real and imaginary parts suffice for complex vectors. $\square$

### Exclusion at the other eigenvalue

In fact **any** nonzero $-4$-eigenvector supported on $O$ has at least **18** nonzero entries. Thus even a set of seventeen positions cannot support such a vector, independently of the shape of $L_i$.

Take a real vector, since a nonzero real or imaginary part suffices. Normalize the positive and negative magnitudes $f,g$ on the two sign sets $P,Q$ to have sum one each. Let $a=|P|\le b=|Q|$, after negation if necessary. Write $C$ for the incidence across the two signs, $A_P,A_Q$ for their induced adjacencies, and $u=\mathbf1^t A_P f,\ v=\mathbf1^t A_Q g$. Then
$$
 Cg=4f+A_P f,\qquad C^t f=4g+A_Qg.
$$
Write $d_i$ for the degree across, so $d_i\le8$. For a label $z\in U$ let $k_z$ be its number of neighbors in $P$ and $t_z$ the sum of their weights. Define
$$
 \delta_P=\sum_{z:k_z>0}(k_z-1)t_z
$$
and similarly $\delta_Q$. In $CC^t$ the off-diagonal entries are at most two less the corresponding numbers of common neighbors in $U$. The diagonal term of $\mathbf1^tCC^t f$ is $4+v$. Comparing with $CC^t f\ge16f+4A_P f$ gives
$$
 4u-v+\delta_P\le2a-14,\qquad 4v-u+\delta_Q\le2b-14 .
$$
Eliminating $v$ gives the necessary bound
$$
 4\delta_P+\delta_Q\le8a+2b-70. \tag{O11}
$$

Here are two estimates for these losses. They apply to either sign set, of size $n$, with the other of size $l$. Denote the weights on the chosen set in decreasing order by $w_i$ and put $s_h=\sum_{i\le h}w_i$.

1. Entrywise comparison in the same inequality gives $(18-d_i)w_i\le2$. Thus $w_i\le1/5$ and
$$
 s_h\le \frac{92h+D(l)}{728},\qquad D(l)=2l(l-1)-2\max(0,6l-36).
$$
Indeed $2/(18-d)\le(92+d(d-1))/728$ for integers $0\le d\le8$, by $(d-4)(d-5)(10-d)\ge0$. Also $\sum_i d_i(d_i-1)\le D(l)$ by counting ordered pairs on the other side. Their $6l$ contacts in $U$ already use at least $2(6l-36)$ ordered incidences of common neighbors.
2. For any $\tau>0$ such that every triple of positions has total weight at least $\tau$, let $h$ count the weights at least $\tau$. Then
$$
 \delta\ \ge\ 6\big(1-s_h+(h+n-12)\tau\big). \tag{O12}
$$
In fact at a used label with $k$ contacts, of total weight $t$, one has
$$
 (k-1)t\ge\sum_{i\text{ at label}}\min(w_i,\tau)+(k-2)\tau .
$$
For $k=1,2$ this is immediate and for $k\ge3$ use $t\ge\tau$. Sum over at most 36 labels, using each weight six times. When only four-element sets are known to have weight at least $\tau$, subtract at most $\max(0,\tau-t)$ for each label with $k=3$. At most $2n$ such labels occur. Ties at $\tau$ can be assigned either way.

Suppose $a+b\le17$. For $a\le6$ the right side of (O11) is at most zero, with equality only at $a=6,b=11$, when $\delta_Q>0$ since $6b>36$.

For $a=7$ take $\tau=w_6$ in (O12) on $P$. The three smallest together weigh at least $w_6$. Thus
$$
 \delta_P\ge6(1-s_5)\ge6(1-592/728)
$$
using $D(b)\le132$. This excludes $b\le9$ by (O11). For $b=10$ apply (O12) on $Q$ with $\tau=1/8$ and $D(7)=72$. Any four weights sum to at least $1-624/728>1/8$ and any three to at least $1-716/728=12/728$. Consequently
$$
 \delta_Q\ge6\left(1-\frac{82}{728}-\frac28\right)
           -20\left(\frac18-\frac{12}{728}\right).
$$
Here $s_h-h/8\le(h+72)/728\le82/728$. The two estimates give $4\delta_P+\delta_Q>6$, again impossible.

Finally let $a=8$. We need the sharper estimate $s_4\le11/18$ on $P$. Four chosen vertices have at most 19 cross edges in total. Indeed if $m_j$ count their neighbors at points of $Q$, then $\sum_j\binom{m_j}{2}\le12$ and $\binom{m_j}{2}\ge2m_j-3$, with $b\le9$. Two vertices have degrees summing to at most eleven. Use the chord bound
$$
 \frac2{18-d}\le\frac19+\frac{d}{9(18-D)}\qquad(0\le d\le D).
$$
If the largest of the four degrees is at most five, this gives $s_4\le4/9+19/117$. For maximum six or seven, separate the largest degree and use the chord for the other three with $D=5$ or $4$, giving $2/12+3/9+13/117$ or $2/11+3/9+12/126$. For maximum eight the other three have degree at most three, giving $1/5+3\cdot2/15$. All four bounds are at most $11/18$.

Take $\tau=w_5$ on $P$. The three smallest weights sum to at least $1-(460+108)/728>1/5$ by $D(b)\le108$. Thus $\delta_P\ge6(1-s_4)\ge7/3$. For $b=8$ negating the vector gives the same estimate on $Q$, contradicting (O11). For $b=9$ take $\tau=1/9$ on $Q$. Any triple has weight at least $1-640/728>1/9$ by $D(8)=88$. If $h\le6$, (O12) gives
$$
 \delta_Q/6\ge1-(92h+88)/728+(h-3)/9\ge1-640/728+1/3>4/9 .
$$
For $h\ge7$ the last strict bound follows directly from (O12), since $s_7<1$. Hence $4\delta_P+\delta_Q>12$, the last contradiction. $\square$

### Successive negative projections

Every column $X e_i$ for a member of either space is supported on $L_i$ by the rule for opposite diagonals. The image of $X$ is invariant under $A$ by the mixed or commuting equation, and lies in the centered subspace. For the commuting case $X\mathbf1$ is constant and vanishes on $T$. Thus $P_F X e_i$ belongs to the space $F^o$ of $-4$-eigenvectors supported on $O$, of dimension $r=7+c$ by [the exterior dimension formula](outer_modes.md#the-two-dimensions). The lemma proves the equivalence
$$
 X e_i=0\iff P_F X e_i=0 .
$$
Choose $i_1,\ldots,i_r\in O$ giving a basis of evaluations on $F^o$. Impose the zero columns in this order. A previous zero column forces the corresponding row of $P_F X$ to be zero since $P_F X=XP_E$ in the mixed case and $P_F X=XP_F$ in the commuting case. Moreover $(P_F X)_{ii}=0$ always by centering and the original diagonal and edge zeros. At step $j$ the new projected column therefore lies in a subspace of dimension $r-j$. Once the projected matrix vanishes on the selected rows, it vanishes everywhere. This proves the sum bound $\sum_{j=1}^r(r-j)=\binom r2$.

For $M^o$ one may stop as soon as $r-2$ rows vanish, since then the mixed block has rank at most two. The [classification](#classification-at-rank-two) leaves only individual triangle rotations. A nonzero such rotation has nonzero columns on its three vertices and on every vertex adjacent to one of them. A triangle contained in $O$ has neighbors in $U$. Hence no such rotation belongs to $M^o$. This saves the final unit. The number of components $c$ is at most six, since each component has the same positive even number of points in each wing by the cross matchings and the internal mate edges. $\square$

### Six contacts and eight neighbors

There is a stronger estimate from the *supports* of the columns. For every $i\in O$ let $D_i,H_i,L_i$ be as above. Write $B=A_{UO}$. For $S\subset L_i$ let
$$
 K(S)=\{v\in\mathbb R^O:\operatorname{supp}v\subseteq S,\ Bv=0\}.
$$
Every column $v=X e_i$ restricted to $O$ is in $K(L_i)$ for either space. Indeed $AX$ vanishes on the rows in $U$ by the original equation and the zero rows of $X$. Each point $p\in S$ has six contacts $D_p$ in $U$, disjoint from $D_i$, since both common neighbors of $i,p$ are in $O$. Its two neighbors in $H_i$ form a pair $e_p$. The pairs $e_p$ are distinct. A second point with the same pair would give its endpoints a third common neighbor besides $i,p$.

**Column lemma.** With $n=|S|$, the following are upper bounds for $\dim K(S)$.
$$
\begin{array}{c|rrrrrr}
 n&0\text{--}5&6\text{--}9&10\text{--}11&12\text{--}13&14&15\\ \hline
 \dim K(S)&0&1&2&3&4&5
\end{array} \tag{O1}
$$

**Step 1.** Each $v\in K(S)$ has zero sum since each column of $B$ has six ones. If $v_p>0$, summing the six equations at $D_p$ gives
$$
 6v_p\le\sum_{v_q<0}|D_p\cap D_q|\,|v_q|
 \le2\sum_{v_q<0}|v_q|=\|v\|_1 .
$$
Negation covers the other sign. Thus $\|v\|_1\ge6\|v\|_\infty$, and any nonzero vector needs at least six coordinates. At equality, a coordinate of maximum absolute value shares two contacts with every coordinate of opposite sign. Its pair $e_p$ is therefore disjoint from the pairs of all those opposite coordinates.

**Step 2.** Suppose a real plane of such vectors exists on at most nine positions. Choose any unit vector $a$ for the maximum norm on the plane. On its unit polygon there is a $b$ with $\|a-b\|_\infty=1$, by continuity from $a$ to $-a$. Since $|s|+|t|+|s-t|=2\max(|s|,|t|,|s-t|)$,
$$
 18\le\|a\|_1+\|b\|_1+\|a-b\|_1\le 2n\le18 .
$$
Thus $n=9$, every unit vector has sum norm six, and every position is maximal in at least one of $a,b,a-b$. No coordinate functional is zero on the whole plane. At most three coordinate functionals can be proportional, since a vector vanishing on them still needs six positions.

In the interior of a polygon side the maximal positions form a fixed group of at most three proportional functionals. We show that every such group has size three. Otherwise, as $a$ varies along that side, at least seven remaining positions must be covered by the maxima of $b$ and $a-b$. One of the latter two attains at least four, hence is a vertex of the polygon, since no four functionals are proportional. By interchanging the two and passing to infinitely many choices of $a$, take this vertex $b$ fixed. The line of $a-b$ then meets the polygon boundary infinitely often, so it contains a side parallel to the original one. At an interior point of this parallel side the maximal group is the original group, by central symmetry. This forces at least seven maxima on $b$ alone, contrary to $\|b\|_1=6$.

There must be at least three opposite pairs of sides. For a parallelogram choose coordinates along its two defining functionals, giving maximum norm $\max(|s|,|t|)$. At $(1,0)$ the sum of absolute coordinate functionals has a corner in the $t$ direction, since some functionals are $\pm t$ and each summand is convex. This contradicts equality with six times the maximum norm. Thus there are three groups of three positions, since the groups for distinct pairs of sides are disjoint.

Within each group the coordinate functionals agree up to signs. Choose representatives $a_1,a_2,a_3$. Killing one group leaves six positions of equal absolute value. Applying this with each group in turn shows, after choices of signs, that $a_1+a_2+a_3=0$. Indeed the two coefficients expressing $a_3$ in terms of $a_1,a_2$ both have absolute value one. Write each actual functional as $\epsilon_p a_j$ in its group. The zero sum of all nine functionals makes the sum of the three signs the same in each group. Reverse all three representatives together if needed, giving at least two positive signs in each group.

For two positive signs in different groups, kill the third group. The two positions now have opposite nonzero values of maximum absolute value. Their pairs in $H_i$ are disjoint by Step 1. But two distinct pairs in one group already use at least three vertices, so the three groups need at least nine among the eight vertices of $H_i$. This proves the bound through $n=9$.

**Step 3.** We count the distinct contacts in $U$. For $n\ge11$ let $e=|\bigcup_{p\in S}D_p|$ and $d_z=|N(z)\cap S|$. Counting pairs with a common neighbor gives
$$
 n(n-1)=|E(G[S])|+\sum_z\binom{d_z}{2}.
$$
The contacts in $U$ contribute at least $18n-6e$, by $\binom d2\ge3d-6$ on the $e$ used labels. The eight in $H_i$ contribute at least $6n-48$ by the same inequality. There remain $51$ possible vertices in $O\setminus(H_i\cup\{i\})$, with $6n$ contacts, and these vertices include $S$. On the $51-n$ outside $S$ use $\binom d2\ge d-1$. On $S$ include $|E(G[S])|=\sum_{z\in S} d_z/2$ and use $d^2/2\ge d-1/2$. Consequently
$$
 n(n-1)\ge18n-6e+6n-48+\tfrac{13}2 n-51 .
$$
For $n=11,12,13,14,15$ this gives respectively $e\ge22,23,24,25,25$. In each case some used label has degree $d\le3$ since the sum of the degrees is $6n$.

Deleting the $d$ positions of such a label costs at most $d-1$ dimensions by its equation. First, $n=10$ costs at most two by killing one coordinate and applying Step 2. At $n=11$ some used label has degree at most two. Otherwise each of the three wings could use at most $\lfloor 22/3\rfloor=7$ labels, contradicting $e\ge22$. Deletion gives the bound two again. At $n=12$ deletion of one, two or three positions now gives the bound three.

**Step 4.** For $n=13$ suppose the dimension is at least four. A label of degree at most two would give the bound three by deletion, so every used label has degree at least three. At least $4e-78\ge18$ have degree exactly three. Each gives a distinct triple of positions, since two labels share at most two neighbors.

Restrict to a four-dimensional subspace of $K(S)$ and denote the coordinate functionals on it by $w_p$. None is zero by the bound for twelve positions. At most three positions lie in any linear subspace of dimension two of the dual, since killing four there would leave a plane on at most nine positions. At most seven lie in any subspace of dimension three, since killing eight there would leave a nonzero vector on at most five positions. In a triple $xyz$ we have $w_x+w_y+w_z=0$. These vectors span a plane $D$. Otherwise they and any fourth vector would span at most a plane. In particular any two are independent and no other triple shares two of the three.

For this fixed triple, group the ten other positions by the three-dimensional space generated by $D$ and their functional. Each group has size at most four. Each other triple through one of $x,y,z$ joins two positions in one group. In that group draw the resulting edges with color $a\in\{x,y,z\}$ according to the point shared. There are no parallel edges and two incident edges cannot have the same color. Along a color $a$ the functional changes by $w\mapsto-w-w_a$. Modulo $D$ it changes to its negative, so there is no odd cycle. On a four-cycle the alternating sum of the four color vectors would be zero. Their only linear relation is a multiple of their sum, and the coefficients of the alternating sum add to zero. Thus both pairs of opposite edges must have the same color multiset, impossible since incident colors differ. Each group is therefore a forest.

There are at least three groups, so at most seven other triples meet $xyz$. Writing $b_p$ for the triple counts at positions and $t$ for the number of triples, we have $b_x+b_y+b_z\le10$ on every triple. Summation gives
$$
 (3t)^2=\left(\sum b_p\right)^2\le13\sum b_p^2\le130t,
$$
contrary to $t\ge18$. This gives the bound three at $n=13$. Deletion of a label of degree at most three gives the remaining bounds four at $n=14$ and five at $n=15$. This proves (O1). $\square$

### Choosing the columns in order

At each stage consider the space with the previous columns zero. Call $i$ active if some remaining matrix has nonzero column $i$, and count the positions used in that column by the remaining space. This is the number of squares at $i$ used by the remaining space, since a diagonal belongs to just one square. A used square has all four vertices active. Whenever possible choose an active column using at most thirteen positions. By (O1) this costs at most three dimensions.

There is at most **one** stage at which every active column uses at least fourteen positions and the space is nonzero. Indeed all active $i$ then have $d_i=0$ by $|L_i|\le15-3d_i$. On $O$ use the graph formed by the edges whose triangle has its third vertex in $U$. At each active vertex six edges belong to this graph by the local pairing at $i$. Each such edge is in at least two squares inside $O$, as in the [outer link count](outer_surfaces.md#degrees-at-a-vertex). The two lists of twelve neighbors off its triangle are matched by squares, and each list contains seven vertices of $O$. At most one square at $i$ is unused, so the other endpoint of each of the six edges is active.

Thus the active set consists of whole six-regular components of this fixed graph. Each component of that kind has size at least 36. Indeed for any subset $S$ of $O$ of size $s$, projecting its indicator onto the constants of $O$ and using the upper adjacency bound three on the centered part gives
$$
 2|E(G[S])|\le 8s^2/60+3(s-s^2/60)=3s+s^2/12 .
$$
Here $G[O]$ is eight-regular. There is room for at most one such component. Killing any one of its columns prevents its return. The exceptional stage costs at most five dimensions.

Each chosen column increases by one the rank of the evaluations on $F^o$. Otherwise the vanishing of previous rows of $P_F X$ would force the same row at the chosen vertex $i$. In the commuting case $P_F X$ is symmetric, so the exclusion at $3$ would give $Xe_i=0$. In the mixed case the row gives $X P_F e_i=0$, so $P_E X e_i=0$ and the exclusion at $-4$ gives $X e_i=0$. Both contradict activity. The cost at stage $j$ is still at most $r-j$ by the diagonal condition on $P_F X$.

In the mixed case stop after at most $r-2$ choices by [rank two](#classification-at-rank-two). Thus
$$
 \dim M^o\le 2+\sum_{j=1}^{r-2}\min(3,r-j)=3r-5 .
$$
In the commuting case allow one more unit, giving $\dim C^o\le3r-4$. In particular these bounds require no assumption on the number of components. $\square$

Consequently if $m\ge551$, for **every** $T$ the reading on the 36 columns in $U$ has rank at least $535-3c$. Indeed these columns also determine the three columns on $T$ by the square rule. This is at least 517 in general and 532 for connected $U$. To obtain $m\le550$ it would suffice to prove rank at most $534-3c$ for the reading at one triangle. A rank of at least 450 at one triangle would give the lower target. Neither bound on the reading is assumed.

## Testing the equations on 39 vertices

The rank $a$ above is defined on solutions of the full system. Here is a different test, defined directly on the **2079 independent square variables**. It uses $W=T\cup U$, the triangle and its 36 neighbors. Write $c$ for the number of components on $U$, $r=7+c$ and $Y=LX$.

Choose 18 vertices $D_E\subset O$ forming a basis of evaluations on $E^o$. Choose $s$ vertices $D_F\subset O$ giving independent evaluations on $F^o$, with $0\le s\le r-3$. The [dimensions](outer_modes.md) guarantee these choices. Overlap between the two sets is allowed. For every signed square matrix $X\in D$, impose
$$
 \begin{aligned}
 Y e_i &=0 && (i\in W),\\
 ((A+4I)Y)_{ij}&=0 &&(i,j\in D_E,\ i<j),\\
 Y e_i&=0 &&(i\in D_F).
 \end{aligned} \tag{O2}
$$
After the 39 columns there are just 153 scalar checks in the middle line. The final line is optional. Let $h$ be the nullity of (O2). Let $a'$ be the rank of the restriction to the 36 columns on $U$ on this **partial** kernel.

**Theorem on paper.** Uniformly in the triangle and the choices,
$$
 \boxed{h-\binom{r-s-2}{2}\le m\le h,\qquad
       a'-\binom{r-s-2}{2}\le m\le a'+16+3c .} \tag{O3}
$$
For example $s=c-1$ requires at most five further columns and gives $h-15\le m\le h$. Writing $b'=2079-h$ for the rank of (O2), it would suffice to prove
$$
 1529\le b'\le1614
 \qquad\text{or}\qquad
 465\le a'\le534-3c
$$
at one triangle. With no additional columns the error in using $h$ as an upper estimate is at most $15,21,28,36,45,55$ for $c=1,\ldots,6$, respectively. These are bounds on the error. Neither of the displayed rank intervals has been proved.

**Reduction to a far negative form.** For $X\in D$ the matrix $Y$ is zero on edges and the diagonal by cancellation on the squares. Also
$$
 [A,Y]=2(JX-XJ).
$$
If the first line of (O2) holds, every row of this commutator on $T$ vanishes because all neighbors of $T$ belong to $W$. Therefore $X\mathbf1$ is constant. Its sum is zero by the opposite signs, so $X$ and $Y$ are centered and $Y$ commutes with $A$. In particular the image of $Y$ is invariant and contained in $E^o\oplus F^o$. The matrix $(A+4I)Y=7P_E Y$ is symmetric with image in $E^o$ and has zero diagonal since $Y$ vanishes at all close pairs. Therefore its whole block on $D_E$ vanishes after the second line of (O2). By the choice of evaluations this kills the entire matrix. It follows that $Y$ is a symmetric far form with image in $F^o$ vanishing on the $s$ chosen vertices. The ambient space for its image has dimension $r-s$. Also $X$ now belongs to [the one-sided space](#a-test-for-the-lower-bound-at-the-same-triangle) $\mathcal B$.

**Small ranks.** In any complex subspace $H\subseteq F$ of dimension $d\ge3$, the symmetric far matrices with image in $H$ have dimension at most $\binom{d-2}{2}$. To see this, first note that the support of a nonzero $-4$ eigenvector is connected. Otherwise each of two anticomplete connected components of the support has adjacency eigenvalue $-4$ by restriction. Each then has maximum adjacency eigenvalue at least four, for instance by taking absolute values. Their top vectors span a plane of adjacency quotient at least four. A centered vector in that plane contradicts the upper bound three. The same connectivity holds for the set of nonzero rows of a symmetric matrix with image in $F$, by taking a generic linear combination of its columns.

For a nonzero symmetric form of rank $k$ write its entries as $(z_i,z_j)$ with the $z_i$ spanning a nondegenerate complex symmetric space of dimension $k$. Each $z_i$ is isotropic and adjacent vectors are orthogonal. For $k\le3$ a totally isotropic subspace has dimension at most one, since it lies in its own orthogonal complement. Thus adjacent nonzero vectors are proportional. By connectivity all the nonzero vectors are proportional, impossible since they span the nondegenerate space. This excludes ranks one through three.

In symmetric order $d$, the complex rank-at-most-three cone has dimension at least $6+3(d-3)$ by using an invertible symmetric leading block of size three, arbitrary entries in the first three rows to its right, and vanishing Schur complement. Its codimension is therefore at most $\binom{d-2}{2}$. The [projective dimension theorem](https://www.sciencedirect.com/science/article/pii/S0024379507001693) now gives the dimension bound, since the linear space intersects this cone only at zero. Complexification preserves the ranks of the rational linear systems.

**Counting the two kernels.** The kernel of $X\mapsto Y$ on (O2) is exactly $M$. Applying the preceding bound with $d=r-s$ proves the first inequality of (O3), including $m\le h$. For the second, $a'\le h$ gives the lower side. Since $M$ is a subspace of the partial kernel, the rank $a$ on $M$ is at most $a'$. The [column support theorem](#matrices-supported-outside-a-triangle) applied on $M$ gives $m\le a+16+3c$. This proves (O3). $\square$

The use of the full equation in that last application matters. A zero column of a partial solution need not be known to force the corresponding row of $P_F X$ to vanish. The estimates require no such implication on the partial space.

## Low ranks on the positive eigenspace

We can also leave part of the positive block unchecked in [(O2)](#testing-the-equations-on-39-vertices). The relevant question is a version of the [Strong Arnold Property](https://arxiv.org/abs/1301.6616), which asks whether there is a nonzero symmetric matrix supported on nonedges and killed by a given matrix. Here we first study the low ranks. This requires a different argument at $3$ because an eigenvector can have disconnected support.

Use the same exterior $O$ of a triangle $T$. A prism consists of two disjoint triangles joined by a perfect matching. The three tips of its matching edges are their third triangle vertices.

**Theorem on paper.** Suppose $Y$ is a nonzero complex symmetric matrix with image in $E^o$, zero on the diagonal and edges, of rank at most three. The graph induced by its nonzero rows has four or five components. At least three components are prisms with the same three tips. The components have the same weighted contacts outside them, in the sense of (O4) below. If there are five then all five are prisms with the same three tips. The tips form a triangle in six grids, and $T$ is a parallel line to that triangle in the sixth grid.

### The common exterior weights

As in the [small rank argument](#testing-the-equations-on-39-vertices), represent the entries of $Y$ by a spanning family $z_i$ in a nondegenerate symmetric space of dimension $\operatorname{rank}Y$. We have $\sum_{j\sim i}z_j=3z_i$ by pairing against every $z_k$. Along an edge with both ends nonzero the vectors are proportional by isotropy. Thus on each component $D$ of the support they have the form $z_i=a_i v_D$. The component supports an eigenvector at three. There must be at least two components, since otherwise the $z_i$ would span just an isotropic line. In fact there are at least four. The $z_i$ sum to zero. To apply this observation we first normalize the coefficients.

Each component has largest eigenvalue exactly three. If one had a larger value, take a linear combination of nonnegative top eigenvectors of it and any other component with total sum zero. Its adjacency quotient exceeds three by anticompleteness. The same positivity and simplicity argument as [for an anticomplete pair](#an-exclusion-for-every-graph) allows us to take every $a_i>0$ on $D$, normalized to sum one. Extend the coefficient vector $a_D$ by zero. Every difference $a_D-a_{D'}$ is centered and has quotient three, so belongs to $E$. Hence the following vector is common to all the components.
$$
 w=(A-3I)a_D,\qquad
 w\ge0,\quad \mathbf1^t w=11,\quad
 w^t w=2,\quad (A+4I)w=2\mathbf1 . \tag{O4}
$$
The norm follows from $(A-3I)^2=21I-7A+2J$. The sum of the $v_D$ is zero. In dimension three they therefore need at least four terms to span. In dimension two the isotropic vectors lie on two lines, and each line needs at least two nonzero terms. Dimension one is impossible.

The vector $w$ vanishes on the components and on $T$. Its sums on $U,O$ are respectively six and five, since each exterior vertex has six neighbors in $U$. If $N$ is the total size of the components, Cauchy's inequality gives
$$
 2\ \ge\ 6^2/36+5^2/(60-N),\qquad N\le35.
$$
No component has fewer than six vertices. To see this, write $n=|D|$ and normalize temporarily by making the largest coordinate one, at $x$. If all degrees are at most three the component is cubic. Otherwise a maximum can be chosen with degree $d\ge4$, since at a degree-three maximum all the neighbors attain the maximum as well. Write $b_j$ for the entries at the $d$ neighbors, $s$ for the sum at the other $n-1-d$ vertices. Then
$$
 \sum b_j=3,\qquad
 9=d+\sum_{j\text{ paired}} b_j+\sum_{p\notin N[x],\,p\in D}l_p a'_p
 \ \le\ d+3+2s . \tag{O5}
$$
Here $a'$ is the temporary normalization, the paired neighbors are the ends of the matching in this neighborhood, and $l_p$ counts contacts with it. As $s\le n-1-d$, this rules out $n<6$. For $n=6$ equality would require $d=4$ and a maximum at the one remaining point of degree at most two. A cubic component has size at least six since $K_4$ is impossible. At order six it is a prism. A cubic triangle-free graph on six vertices would have the three neighbors of a point each seeing both remaining vertices, violating the common neighbor bound. In the presence of a triangle each of the other three vertices can see at most one point of it, forcing the prism. In particular there are at most five components.

### Why some component has at most seven vertices

For a component of size $n$ and degrees $d_i$ set $L=\sum_i(d_i-1)^2$. Count the $14n-\sum d_i$ outside incidences and subtract the number of pairs of incidences at the same outside point. A pair of vertices of $D$ has two common neighbors except for the loss of one on each edge. Removing internal witnesses gives
$$
 |\operatorname{supp}w|\ \ge\ 14n-\sum d_i-
 \left(n(n-1)-\tfrac12\sum d_i^2\right)
 =14n-n(n-1)-\tfrac n2+\tfrac L2 . \tag{O6}
$$
If the smallest component has size eight, the support has at most $99-3-4\cdot8=64$ points. Thus $L\le24$ there. But $\sum(d_i-1)a_i=2$ in the sum-one normalization, so $\|a_D\|^2\ge1/6$. The cubic case has $L=32$. Otherwise use (O5) with $4\le d\le5$. We show that $\|a_D\|^2<1/6$.

We may take $s<2$, since for $s\ge2$ the largest normalized entry is at most $1/6$ and equality in the norm estimate requires all eight entries to equal $1/6$. Each $b_j$ is in $[1/3,1]$ and a paired pair has both entries at least $1/2$ by its two equations. At a remaining vertex of weight $c$ we have $3c\le2+s-c$. Thus the sum of the squares of the remaining entries is at most
$$
 H(s)=\big((2+s)^2+(3s-2)^2\big)/16,
$$
by filling one coordinate up to $(2+s)/4$ first. Here $s\ge2/3$ by (O5), since when $d=5$ at least one entry of size $1/3$ or more is unpaired. The following bounds use $b^2\le(1+l)b-l$ for $l\le b\le1$.

| Range | Upper bound on $\sum b_j^2$ | Reason |
|---|---:|---|
| $2/3\le s<1$ | $19/9$ | Necessarily $d=5$ with four paired entries by (O5). Use $l=1/2$ on the four and $b^2-3b/2\le-7/18$ on the fifth. |
| $1\le s<3/2$ | $5/2$ | For $d=4$ all are paired by (O5). For $d=5$ use $l=1/3$. |
| $3/2\le s<2$ | $8/3$ | Use $l=1/3$. |

For each listed upper bound $B$, the concave quadratic $(4+s)^2-6(1+B+H(s))$ is positive at both endpoints of its interval. Dividing by $(4+s)^2$ gives the strict norm inequality. This excludes minimum size eight. The bound $N\le35$ already excludes larger minima.

### The order-seven restriction

We prove that order seven cannot be the minimum. The following small-order argument uses the eigenvector equation and the matching among the neighbors. Suppose a component has order seven. It cannot be cubic. Use (O5).

For $d=6$ the neighbors must all be paired. The center and leaves have weights $2,1$ in units of $1/8$. The outside neighbors of the center see no leaves. Outside the component the leaves have twelve contacts each. Each of the twelve pairs of leaves from different matched pairs shares one outside neighbor. No outside point can see more than two leaves by its common neighbors with the center. Thus $w$ has twenty entries of size $2/8$ and forty-eight entries of size $1/8$.

For $d=5$ the remaining point has weight at most $2/3$ and the paired sum is at most $8/3$. Equality is needed in both bounds in (O5). The remaining point would have to see two neighbors of weight one. Neither could attain one since its own neighbor sum is at most $1+1+2/3$.

Let $d=4$. Write $p,q$ also for the weights of the two remaining vertices, with $p+q=s$. We have $s<2$. Otherwise both must attain one, be adjacent and each see two vertices of weight one in the neighborhood. At least three such neighbors are needed since a pair cannot share two neighbors in addition to the center. Their weights already sum to three with a fourth positive weight left.

We first show that the matching on the four neighbors is perfect. Otherwise, writing $P$ for the paired sum, we have $P\le2$ and $l_p p+l_q q=5-P\ge3$. Consequently the two remaining points are adjacent, since otherwise both are at most $2/3$. Also $l_p=l_q=2$ by $s<2$. There must be one paired pair since $5-2s>1$. The sum of the two remaining vertex equations says that the total weight of the four contacts, counted with repetition, is $2s$. If all four are distinct, $2s=3$, giving $P=2$. A paired vertex of weight one then needs its own contact of weight one, impossible as $p,q<1$ by their two equations and $s<2$.

Thus one neighbor of weight $b$ receives two contacts and another of weight $b_0$ receives none. The former cannot be paired with either singly contacted neighbor, since a paired pair has the center as its only common neighbor. Nor can it be paired with the uncontacted neighbor, since $3b=1+b_0+s$, $3b_0=1+b$ would give $b=1/2+3s/8>1$ for $s\ge3/2$. Hence
$$
 b=(1+s)/3,\qquad 2s=3+b-b_0,\qquad b_0=(10-5s)/3 .
$$
If the uncontacted neighbor is paired then $b_0\ge1/2$ gives $s\le17/10$, whereas $P\le1+1/2$ by adding the two paired equations, giving $s\ge7/4$. If unpaired, $b_0=1/3$ gives $s=9/5$ while $P=1+s/2=5-2s$ gives $s=8/5$. This proves the matching assertion.

For the perfect matching let $J_0$ be its permutation matrix, and $\alpha,\beta$ the two zero-one contact columns. Neither column uses both ends of a matched pair. Solving on the matching gives
$$
 b=\tfrac12\mathbf1+\tfrac18(3I+J_0)(p\alpha+q\beta),
 \quad l_p p+l_q q=2 .
$$
Here $b$ now denotes the whole neighbor vector. With $\epsilon$ indicating adjacency of the remaining pair, put $t=\epsilon+\alpha^t(3I+J_0)\beta/8$. The last two equations of the eigenvector give
$$
 (3-3l_p/8)p-tq=l_p/2,\qquad
 (3-3l_q/8)q-tp=l_q/2 .
$$
If $\epsilon=1$, the edge count is at most ten by the bound three on the average degree. Thus $l_p+l_q\le3$, with equality necessary since $p,q<1$. Substituting $l_p=2,l_q=1$ after relabeling and eliminating $2p+q=2$ gives $(2t+1)^2=95/8$, impossible over the rationals. If $\epsilon=0$ then $p\le l_p/3,q\le l_q/3$, so $l_p=l_q=2$. The equations give $p=q=1/2$ and $t=1/4$. This forces disjoint contact columns since each meets each matched pair once. The weights on the center, the four neighbors and the two remaining points are therefore $4,3,2$ respectively in units of $1/20$.

### Using the other components

Suppose now that seven is the minimum. If the center has degree six, $|\operatorname{supp}w|=68$ leaves just 28 vertices after excluding $T$. All four components have order seven and must have this same type since the other weights would give multiples of $1/20$ instead of $1/8$. Take a common neighbor $u$ of two centers. In units of $1/8$ it has weight two. If it sees $h\ge2$ centers it sees $8-h$ vertices in the components, counting two leaves in each remaining component. It sees at most one more zero, on $T$. Thus it has at least $5+h$ positive neighbors. Their weights sum to eight by (O4), so at most one has weight two. But at each center the six leaves are matched, and $u$ must be matched to another outside neighbor of that center, of weight two. The same edge cannot serve two centers. This is a contradiction.

It remains to consider the weights $4,3,2$ in units of $1/20$. The degrees are $4,3,2$ respectively. Formula (O6) gives $|\operatorname{supp}w|\ge66$. In fact $L=27$ here, and all positive entries of $w$ are integers of size at least two in these units. Each of the four neighbors of the center has eleven outside incidences, of which at least eight are single contacts with the component. To check this, at a vertex $i$ there are at most
$$
 2(n-1)-d_i-\sum_{j\sim i,\,j\in D}(d_j-1)
$$
outside occurrences of pairs with another vertex of $D$. This counts common neighbors and removes internal witnesses. Subtracting from $14-d_i$ gives the lower bound
$$
 16-2n+\sum_{j\sim i,\,j\in D}(d_j-1) \tag{O7}
$$
on the single contacts. In particular at least 32 entries of $w$ equal three.

A component of order eight alongside this one is impossible. By (O7) each of its weights occurs singly, since a vertex with only leaf neighbors would make the component a star, whose largest eigenvalue would be $\sqrt7$. Its weights are therefore integers at least two. To supply the 32 entries of size three requires at least three vertices of weight three since each has at most fourteen neighbors. The total weight twenty now forces four threes and four twos. A vertex of weight two has either three neighbors of weight two or two of weight three. Consequently the latter pattern holds at every such vertex by connectedness. There would be eight edges across the two weights. Each vertex of weight three has either zero or three neighbors of weight two, impossible.

At most $99-66-3=30$ vertices are available. So at least three components have order seven with the indicated weights. Within one, two neighbors of the center that are not paired and have different contacts among the two remaining points share only the center internally. Their second common neighbor $u$ has weight at least six. In each of the three components $u$ must see at least two nonadjacent points. Indeed a contact at the center is single, as the center already has all its common neighbors internally with every other point. Apart from the center, an adjacent pair has weight sum at most five. In the matching of $N(u)$ the three components therefore occupy at least six places, counting one place per matched pair. A fourth component must occupy a place too, so each of the first three uses exactly two.

If all four components have order seven, this already requires eight places. Otherwise their orders are $7,7,7,9$ and $|\operatorname{supp}w|=66$. Thus (O6) is an equality at each of the three smaller components. No outside point can have three or more contacts with one of them, since such a point gives strict inequality when subtracting pairs. So $u$ has exactly two contacts with each, both of weight three, and itself has weight six. The mates in $N(u)$ of these six contacts are distinct and outside the respective components. Each has weight at least three by (O4) at that component. But (O4) at $u$ gives total neighbor weight $40-4\cdot6=16<18$. This excludes minimum order seven.

### Five components force six grids

We have proved the existence of a component which is a prism. Work in units of $1/6$. The prism vertices have weight one in the component. The matching edges have their three distinct tips outside, with $w$ equal to two. All other contacts are single, since all other common neighbors of pairs within the prism are already accounted for internally. Thus $w$ is one at sixty points, two at the three tips and zero on a set $Z$ of size 36.

If there are five components, each has size at most $36-3-4\cdot6=9$. All their weights are at most one since every vertex has more than three contacts outside its component and at most three of those contacts are tips. Any vertex of weight less than one has no single outside contact. By (O7) each of its neighbors in the component has degree at most three. It cannot be adjacent to a vertex of weight one, since that vertex would need at least four neighbors to reach neighbor sum three. So either the whole component has weight one or every vertex has degree at most three. In the latter case the component is cubic and (O7) is strictly positive throughout. Thus all five components are prisms. The matching tips are necessarily the same by (O4).

Index the three matching edges of each prism by their tips. Each of the sixty points of weight one sees one vertex in each prism, giving it five indices with repetition. For two fixed prisms, each pair of vertices across them with the same index has exactly one common neighbor of weight one, the other being their tip. So exactly $3\cdot2^2=12$ of the sixty points have equal indices in these two positions. Over the ten pairs of positions the total is 120. Five indices from three possibilities always give at least two equal pairs, with equality only at multiplicities $2,2,1$. Thus every point uses all three indices. Such a point cannot see a tip. It would give a second common neighbor to that tip and the prism vertex it sees at the corresponding index.

By (O4) each tip has total neighbor weight $12-4\cdot2=4$ and sees no point of weight one. Thus the tips form a triangle. For $z\in Z$ put $l_z$ equal to its number of neighbors among the tips. Its degree within $Z$ is $2+l_z$ by (O4). Each tip sees two other tips and ten vertices in the five prisms, leaving two contacts in the six remaining vertices of $Z$. These six include $T$ and have average induced degree $2+6/6=3$. Their maximum adjacency eigenvalue is at most three by anticompleteness to any of the prisms. Equality forces regularity, so the six form a prism as well. Each of the six vertices has one neighbor on the tip triangle. Within either triangle of this prism those neighbors are distinct. Its matching edges must have the tips as third vertices since the tips have already used all their neighbors and each edge from a tip to the prism needs a triangle. The six prisms now each give a grid with the tip triangle. This proves the theorem. $\square$

### At least three prisms with the same tips

In the same units of $1/6$, in any of the components a vertex with $l_i$ neighbors among the three tips has degree $d_i=2+l_i$ within the component. This follows by the same calculation at $z\in Z$, since all neighbors of a component outside itself have positive $w$. Thus $2\le d_i\le5$. Every coefficient $a_i$ in these units is at most one since each vertex has a neighbor of weight one outside. We will prove that every component of size at most eleven is a prism.

**A counting lemma for residues.** For a vector with entries in $\mathbb R/\mathbb Z$ assume that its neighbor sum at each zero is zero. Let $S$ be its support of size $f>0$, write $d_i'$ for the degree within $S$, and $k_j$ for the number of contacts at an outside point. No $k_j$ is one. Counting contacts, then pairs of contacts as in (O6), gives
$$
 \sum_{j\notin S} k_j=14f-\sum d_i',\qquad
 \sum_{j\notin S} k_j(k_j-2)=2f(f-8)-\sum d_i'(d_i'-1).
$$
In particular $f\ge8$. If the doubled vector has the same zero-sum property and is nonzero, at most $f-8$ of the residues on $S$ can equal $1/2$. For $f\le11$ there are then at most $f^2/4$ unordered opposite pairs of residues on $S$, counting positions. Indeed for $h\le f-8$ halves the bound is $\binom h2+(f-h)^2/4$, by separating the other residues into two sides exchanged by negation.

Each outside point with two contacts uses an opposite pair, which has at most two common neighbors. Thus points with $k_j=2$ contribute at most $f^2$ to the first sum. For $k_j\ge3$ subtract $k_j(k_j-3)$ from $k_j(k_j-2)$ to recover $k_j$. With the two counts this gives
$$
 3f(10-f)+\sum_{i\in S}d_i'(d_i'-2)+
 \sum_{j:\,k_j\ge4} k_j(k_j-3)\ \le\ 0 . \tag{O10}
$$
This inequality applies when the doubled vector is nonzero and $f\le11$.

Reduce the scaled $a_D$ modulo one. By (O4) its adjacency image is three times itself modulo one. Thus the counting lemma applies to the vector and its multiples. A zero reduction gives six ones and hence a prism. If the nonzero residues are all halves, there are $f/2$ units on them, and $6-f/2$ vertices of weight one. Thus for order at most eleven we have $f=8$ or $10$. In the first case each of the two vertices of weight one needs at least four contacts with the halves to reach neighbor sum three. This contradicts the second contact count at $f=8$. In the second case the single vertex of weight one would need six neighbors.

For a nonzero doubled vector, (O10) gives $f\ge10$ since each term $d_i'(d_i'-2)$ is at least $-1$. If $f=10$ and the whole component is fractional, all $d_i'\ge2$ and some are larger by the tip contacts, contradicting (O10). Otherwise there is one more point $y$ of weight one. It has degree at least four because all its neighbors have weight less than one. The total tip contact count on $S$ is strictly more than $6-l_y$ since each tip receives weight two and all contacts from $S$ have weight less than one. Thus
$$
 \sum d_i'=20+\sum_{i\in S} l_i-d_y >24-2l_y\ge18 .
$$
The sum is even and therefore at least twenty. By Cauchy's inequality $\sum d_i'(d_i'-2)\ge0$. Now $k_y\ge4$ contradicts (O10).

Finally if $f=11$ then every point of the component is fractional. Each tip has at least three contacts. Their total is even by $d_i'=2+l_i$, hence at least ten, and some tip has at least four. Thus the last two sums in (O10) total at least $3\cdot10+4>33$, again impossible.

Consequently any component other than a prism has size at least twelve. There are at most $36-3=33$ available vertices and at least four components, so at most one can have this size or larger. At least three components are prisms, with the same three tips by the common vector $w$.

### A smaller set of scalar checks

Put $\epsilon_T=4$ in general, or take it to be $2$ if $T$ has no parallel partner in six grids, and zero if $O$ has no three pairwise anticomplete prisms with the same three tips. For every $d$-dimensional complex subspace $H\subset E^o$ with $d\ge3$, the symmetric far matrices with image in $H$ have dimension at most
$$
 \binom{d-2}{2}+\epsilon_T . \tag{O8}
$$
Indeed, once the components are given, their normalized top eigenvectors are fixed. The matrices of rank at most three from the theorem therefore have the form $\sum_{D,D'} b_{DD'}a_D a_{D'}^t$. The coefficient matrix $b$ is symmetric, has zero diagonal and kills constants. For $l$ components this linear space has dimension $\binom l2-l$ by independence of the row sums. With four components it has dimension two. With five it has dimension five, but the rank-at-most-three part has dimension at most four. The rank equals the rank of $b$, and there is a rank-four example for $b$ given by putting $+1$ on a cycle of length five and $-1$ on the other off-diagonal entries. Indeed on the centered space this acts as twice the cycle adjacency plus the identity. An integral adjacency matrix cannot have the rational noninteger eigenvalue $-1/2$ by its monic characteristic polynomial.

There are only finitely many choices of components. Thus the affine intersection with the rank-at-most-three cone has dimension at most $\epsilon_T$, including the origin. As in [(O3)](#testing-the-equations-on-39-vertices), the cone has codimension $\binom{d-2}{2}$. The projective dimension theorem gives (O8).

Return to the first and last column requirements of (O2), putting $s=c-1$. Instead of all 153 scalar checks there, retain just the pairs meeting a chosen $a$-element subset of $D_E$, where $0\le a\le15$. Let $h_a$ be the resulting nullity. Then
$$
 \boxed{h_a-\left(28+\binom{16-a}{2}+\epsilon_T\right)\le m\le h_a .} \tag{O9}
$$
Indeed $Y$ commutes with $A$ as before. Its negative block has zero diagonal since both $Y$ and $AY$ do. On a basis of evaluations in the remaining eight negative dimensions this leaves at most $\binom82=28$ parameters. On the kernel of this block the entire $Y$ is a far form on the positive eigenspace. The retained checks and the zero diagonal of $(A+4I)Y$ kill the chosen $a$ columns of that block, leaving an image in a space of dimension $18-a$. Now apply (O8). The argument uses the sign of the eigenvalue, with no definiteness assumption on the form.

For example, $a=4$ retains $17+16+15+14=62$ scalar checks and gives $h_4-98\le m\le h_4$. A nullity of 548, 549 or 550 would suffice for the target interval. This is a sufficient test whose nullity remains to be bounded.

## Shortening on a set of vertices

This is a different approach to $m$. It uses restriction and extension of solutions of the original equations. For $W\subset V(G)$ let
$$
 U_W=N(W)\setminus W,\qquad O=V(G)\setminus (W\cup U_W).
$$
Say that $i\in U_W$ is private to $a\in W$ when $N(i)\cap W=\{a\}$. Let $M(W)$ be the space of $X\in M=\mathrm{squareSpace}(G)$ that vanish on every square disjoint from $W$. Write $t(W)$ for the number of triangles with at least two vertices in $W$. For $\theta=3,-4$ put
$$
 H_\theta(W)=\{v:Av=\theta v,\ v|_W=0,\ v|_O\text{ is constant}\}.
$$
The constant may be nonzero. We use $h_\theta(W)=\dim H_\theta(W)$.

**Theorem.** Suppose $W$ and $O$ are nonempty and every member of $W$ has a private neighbor. There is a natural linear map from $M(W)$ to $H_3(W)\otimes H_{-4}(W)$ whose kernel is exactly the span of the $t(W)$ triangle rotations. In particular
$$
 \boxed{ t(W)\le\dim M(W)\le t(W)+h_3(W)h_{-4}(W) .}
$$
Neither symmetry of the graph nor a generic-position assumption enters this bound.

**Proof.** In this proof only, abbreviate $U_W$ by $U$. In the order $W,U,O$, write
$$
 A=\begin{pmatrix}A_W&N&0\\N^t&C&D\\0&D^t&H\end{pmatrix},\qquad
 X=\begin{pmatrix}X_W&M_1&R\\M_1^t&F_1&0\\R^t&0&0\end{pmatrix}.
$$
For the asserted zero blocks, a nonzero diagonal with one endpoint in $O$ must have its other endpoint in $W$, because neither common neighbor belongs to $W$. Private neighbors make $N$ surjective. Also $ND=2\mathbf1_W\mathbf1_O^t$.

Let $\mathcal B$ be the orthogonal complement of the span of $\mathbf1$, the vectors $e_a$ and the vectors $Ae_a$ for $a\in W$. It is $A$-invariant by the quadratic equation for $A$. With $\Pi$ the orthogonal projection onto $\mathcal B$, $Z=\Pi X\Pi$ satisfies $AZ+ZA+Z=0$. Thus $Z$ consists of a block from eigenvalue $-4$ to eigenvalue $3$ and its transpose. For $i,j\in O$, the vector $e_i-e_j$ belongs to $\mathcal B$ and $X(e_i-e_j)$ is supported on $W$. Therefore $Z(e_i-e_j)=0$. Every vector in the image of $Z$ vanishes on $W$ and is constant on $O$. This image is invariant under $A$ since $AZ=-Z(A+I)$. The block and its transpose consequently have images in $H_3(W)$ and $H_{-4}(W)$ respectively. Taking the first block defines the claimed map.

Suppose that block vanishes. Then $Z=0$. The restrictions to $U$ of vectors in $\mathcal B$ are exactly $\ker N$, since we may adjust their sum on $O$. Consequently $u^tF_1v=0$ for all $u,v\in\ker N$. This is equivalent to
$$
 F_1=N^t B+B^t N
$$
for some $W$-by-$U$ matrix $B$. To see this, split the $U$-coordinates as a right inverse of $N$ and $\ker N$. In these coordinates $N=(I,0)$ and one takes half of the first diagonal block of the form and all of the upper right block.

Choose one private neighbor $i_a$ for each $a\in W$. The submatrix $(F_1)_{i_a i_b}$ is zero since no two distinct chosen vertices have a common neighbor in $W$. Hence the matrix of columns $(B_{*,i_a})_a$ is skew. Subtract this skew matrix times $N$ from $B$, preserving $F_1$. Now
$$
 B_{*,i_a}=0,\qquad B_{aj}=(F_1)_{i_a j}.
$$
If the second expression is nonzero then $a\sim j$, by the square support condition. The zero diagonal of $F_1$ therefore gives $B^t\mathbf1_W=0$. The $U,O$ block of the mixed equation gives
$$
 0=N^tR+F_1 D=N^t(R+BD),\qquad R=-BD .
$$

Let $K_1$ have upper $W,U$ block $B$, lower $U,W$ block $-B^t$ and zeros elsewhere. Then $[A,K_1]=AK_1-K_1A$ agrees with $X$ on $U,U$ and $W,O$, and vanishes on $U,O$ and $O,O$. For every skew $K$,
$$
 L([A,K])=2(JK-KJ)=-2\big(\mathbf1(K\mathbf1)^t+(K\mathbf1)\mathbf1^t\big).
$$
Since $K_1\mathbf1$ vanishes on $U$, the $W,U$ block $M_2$ of $X-[A,K_1]$ satisfies $N^tM_2+M_2^t N=0$ by looking on $U,U$. Hence $M_2$ vanishes on $\ker N$ and $M_2=-K_2N$ for a skew $K_2$ on $W$. Add this $W,W$ block to $K_1$ to obtain $K$. Now $Y=X-[A,K]$ is supported on $W,W$. The $W,O$ block of $LY$ is zero, so $K\mathbf1=0$ by the displayed identity and $O\ne\varnothing$. The $U,W$ block gives $N^tY_{WW}=0$. This proves $X=[A,K]$.

It remains to show that $K$ has no entries on nonedges. For every skew matrix supported on edges its commutator with $A$ has opposite values on square diagonals, by cancellation of the four oriented sides. Subtract the edge part of $K$ and denote what remains by $K'$. This is supported on $W,W$ and $[A,K']$ still has opposite values. Given nonadjacent $a,b\in W$, $a,i_b$ are nonadjacent and both their common neighbors are outside $W$. The commutator vanishes on the opposite diagonal, whereas its entry at $a,i_b$ is $-K'_{ab}$. Thus $K'=0$.

For an edge $ij$ with triangle $ijk$, $0=X_{ij}=K_{kj}-K_{ik}$. This makes $K$ a sum of skew cyclic weights on triangles. Since $K$ vanishes on $U,U$ and all pairs meeting $O$, only triangles with at least two vertices in $W$ occur. Conversely each such weight has row sums zero, produces a mixed matrix with the required support, and vanishes after compression to $\mathcal B$ because every side meets $W$ and $\mathcal B$ is invariant. They give independent rotations. Indeed for any combination with $[A,K]=0$, the block $B$ vanishes on the chosen private columns by $K\mathbf1=0$, so $B_{aj}=(F_1)_{i_a j}=0$. Then $K_2N=0$ implies $K_2=0$. $\square$

### An exclusion for all connected triples

For any connected three-vertex set $W$, every member of $M(W)$ is a sum of the rotations on its internal edges' triangles. The dimension is one on a triangle, two on an induced path. For a pair it is one if adjacent and zero otherwise. For a singleton it is zero.

To prove this, write $r_i=|N(i)\cap W|$ for $i\in U_W$, and $c_i$ for its degree inside $U_W$. A vertex of $W$ loses at most three neighbors per other vertex of $W$ to membership in $W$ or to sharing, so it has a private neighbor. On a triangle every $r_i=1$ and the induced graph on $U_W$ is cubic. If $v\in H_{-4}(W)$ and $v|_O=\beta\mathbf1$, summing the equations at $W$ gives $\sum r_i v_i=0$. Since $\sum_x v_x=0$,
$$
 |O|\beta=\sum_{i\in U_W}(r_i-1)v_i .
$$
Thus for a triangle $\beta=0$ and the cubic graph cannot have eigenvalue $-4$.

For an induced path there are exactly three shared neighbors, each with $r_i=2$. Two are the tips of the edges and one is the second common neighbor of the endpoints. These are distinct, since a third vertex adjacent to all three would give two common neighbors of an adjacent pair. Hence $|U_W|=35$ and $|O|=61$. For a nonadjacent pair there are two shared neighbors of multiplicity two, $|U_W|=26$ and $|O|=71$. Counting common neighbors of $i$ and each $a\in W$ gives
$$
 c_i\le 2|W|-r_i-\sum_{b\in W\cap N(i)}\deg_W(b).
$$
For the path $c_i\le4$ and $c_i\le3$ except possibly at private neighbors of an endpoint. For a nonadjacent pair $c_i\le3$ everywhere.

Writing $C,D,H$ for the blocks above, the equations on $U_W$ and $O$ yield
$$
\begin{aligned}
 \sum_{i\in U_W}(4-c_i)v_i^2+\sum_{ij\in E(C)}(v_i+v_j)^2
 &=-\beta v_{U_W}^tD\mathbf1\\
 &=\beta^2\mathbf1^t(4I+H)\mathbf1\\
 &\le \frac{18}{|O|}\left(\sum_{i\in U_W}(r_i-1)^2\right)
                    \sum_{i:r_i=2}v_i^2 .
\end{aligned}
$$
In each case the final coefficient is strictly below one, whereas every shared vertex has coefficient at least one on the left. Hence all shared entries, and then $\beta$, vanish. Every vertex of degree below four has zero entry and the entries sum to zero on every edge of $C$. For a private neighbor $i$ of an endpoint of the path, the two common neighbors of $i$ and the middle vertex are that endpoint and a vertex of $U_W$ adjacent to the middle vertex. The latter has degree below four. Thus $v_i=0$ also. This proves $H_{-4}(W)=0$, giving the assertions for paths, triangles and nonadjacent pairs by the theorem. An adjacent pair is contained in its triangle, and a singleton is contained in a nonadjacent pair.

## Compression of the full space

For arbitrary $W$ let $E_W,F_W$ be the eigenspaces for $3,-4$ restricted by **vanishing on** $W$ with no condition at other vertices. Let
$$
 \rho_W(X)(u,v)=u^tXv,\qquad (u,v)\in E_W\times F_W .
$$
Equivalently this is the nonredundant block of the compression in the shortening proof. This time $X$ may belong to the full space $M$.

**Theorem.** For a triangle $T$, $\ker\rho_T$ on $M$ is exactly its one-dimensional rotation space.

**Proof.** Partition the complement of $T$ into the groups $U_a$ of twelve neighbors of $a\in T$ and the sixty vertices of $O$. Then $\mathcal B=E_T\oplus F_T$ consists precisely of the vectors vanishing on $T$ and summing to zero separately on each of the four groups. If $\rho_T(X)=0$, the full bilinear form vanishes on $\mathcal B\times\mathcal B$, since the two same-sign blocks vanish for every mixed matrix. In particular
$$
 X_{ij}-X_{i'j}-X_{ij'}+X_{i'j'}=0
$$
whenever $i,i'$ belong to one group and $j,j'$ to another or the same group. Thus each rectangular block has entries $s_i+t_j$. Within a single group, symmetry and the zero diagonal give the zero block. Between two groups it suffices to find a connected spanning bipartite graph of known zero entries.

Between $U_a$ and $O$ the adjacency edges supply this graph. Each $z\in O$ has two neighbors in $U_a$. Each nonadjacent pair in $U_a$ has second common neighbor in $O$, since a common neighbor adjacent to another vertex of $T$ would have two neighbors in $U_a$, contrary to the matching between the two groups. A common neighbor within $U_a$ is excluded by the internal matching. Thus the bipartite graph is the subdivision of the complete graph on twelve vertices with a perfect matching deleted.

For two distinct $U_a,U_b$ an entry can be nonzero only at a nonedge with both common neighbors in the cubic graph on $U_T$. Indeed a common neighbor in $O$ would give an already vanishing opposite entry, and no common neighbor belongs to $T$. From each endpoint there are at most six nonbacktracking paths of length two in that cubic graph. Each potentially nonzero entry uses two, so each row and column in the $12$ by $12$ block has at least nine zeros. This zero graph is connected, since every two rows have a common zero column and every column is met.

Consequently $X$ vanishes on the principal block outside $T$. Apply the shortening theorem to conclude. The rotation itself is killed by $\rho_T$. $\square$

## A local system on nonedges

One can remove the private-neighbor hypothesis completely if one keeps the obstruction to lifting a weight on nonedges. This gives a way to use the compression even on large sets.

For any vertex set $W$, put $w=|W|$ and $S=V(G)\setminus W$. Say that a pair meets $W$ when at least one endpoint belongs to it. Use a skew matrix $C$ supported on **nonedges meeting $W$**, with no loops. Define
$$
 r=C\mathbf1,\qquad d=(12I-A)r/72,\qquad Z=AC-CA .
$$
Define $\mathcal Z(W)$ by the following linear equations on $C$.
* For every square $iujv$ require $Z_{ij}+Z_{uv}+d_i+d_j+d_u+d_v=0$.
* For a triangle $ijk$ require $Z_{ij}+Z_{jk}+Z_{ki}+2(d_i+d_j+d_k)=0$.
* On every edge $ij$ of a triangle entirely in $S$ require $Z_{ij}+d_i+d_j=0$.

Write $a=54-\dim E_W$, $b'=44-\dim F_W$. Let $z(W)=\dim\mathcal Z(W)$ and
$$
 g(W)=\binom{99}2-\binom{99-w}2-(44a+54b'-ab').
$$
Here $g(W)$ counts a freedom in the skew lift and is unrelated to the grid count.

**Theorem.** On the full square space, for every $W$,
$$
 \boxed{\dim\ker\rho_W=t(W)+z(W)-g(W).}
$$
In particular
$$
 t(W)+z(W)-g(W)\ \le m\le\
 t(W)+z(W)-g(W)+(54-a)(44-b').
$$
When $a=b'=w$, $g(W)=w(w+1)/2$. The system involves no choice of an eigenbasis.

**Proof.** Put $P_1=I-J/99$. On skew matrices supported on pairs meeting $W$, use
$$
 D(K)=P_1(AK-KA)P_1.
$$
Its image in the full centered mixed block consists exactly of the matrices whose restriction to $E_W\times F_W$ vanishes. Indeed a decomposable skew matrix $e_i v^t-v e_i^t$, $i\in W$, $v\in F$, maps in the $E,F$ block to $7(P_Ee_i)v^t$. Using $v\in E$ instead gives $-7v(P_Fe_i)^t$. These span exactly the claimed kernel in the unrestricted mixed block. This proves that $D$ has rank $44a+54b'-ab'$ and kernel dimension $g(W)$ before imposing any square equations.

Write $K=B+C$, where $B$ is its skew edge part. Temporarily let $d'=B\mathbf1$. The diagonal of $[A,K]$ is $-2d'$, and its row sums are $(A-14I)(d'+r)$. The total sum is zero. Consequently the zero diagonal of $D(K)$ requires
$$
 (85I+A)d'=(14I-A)r.
$$
Since $r$ is centered, $(85I+A)(12I-A)r=72(14I-A)r$ and the coefficient on the left is invertible. Hence $d'=d$ and $D(K)=[A,K]+\mathbf1d^t+d\mathbf1^t$. This proves necessity of the square equations, since the four contributions from $B$ cancel around every square.

Orient each triangle cyclically. On its three edge entries $b_1,b_2,b_3$ the edge part of $[A,B]$ is
$$
 (b_3-b_2,\ b_1-b_3,\ b_2-b_1).
$$
This has image the plane of sum zero and kernel the constant triples. Prescribing the three entries to be $-Z_{ij}-d_i-d_j$ therefore requires precisely the stated triangle equation. If the triangle meets $W$ once, one entry of $B$ must vanish and the common additive constant is fixed. If it misses $W$, all three must vanish, giving the last equation. If it meets $W$ at least twice there is one free constant. These choices are independent since triangles partition the edges.

Conversely, construct $B$ in this way from a solution $C$. Its row sums automatically equal $d$. In fact summing $[A,B+C]_{ij}$ over $j\sim i$ gives $-d'_i-2r_i$. The entries of $A(B+C)$ cancel by skew symmetry on $N(i)$, and the other term counts paths of length two. Hence the edge equation gives
$$
 d'=(14I+A)d-2r=d ,
$$
since $(13I+A)(12I-A)r=144r$. All three conditions of zero diagonal, zero edges and opposite signs follow for $D(K)$. Thus the preimage of $M$ under $D$ has dimension $z(W)+t(W)$. Its kernel has dimension $g(W)$, proving the result. $\square$

### An explicit choice of 39 vertices

Fix one triangle $T$. Take $W=T\cup N(T)$, so $|W|=39$, and $S$ is the set of sixty vertices outside. Let $c$ count the components of the cubic graph on $N(T)\setminus T$ and let $j$ count its triangles. The [outer eigenspace dimensions](outer_modes.md) are
$$
 \dim E_W=18,\qquad \dim F_W=7+c.
$$
The cubic graph has 54 edges, of which 18 are paired within the groups of twelve. Its remaining 36 edges use three per internal triangle or one per triangle completed outside. Therefore $t(W)=1+18+j+(36-3j)=55-2j$. Each outside vertex has eight neighbors outside, so exactly $240$ edges are disjoint from $W$. The skew calculation uses $3081$ pairs meeting $W$, of which $693-240=453$ are edges. Hence the local system has $2628$ variables on nonedges and $g(W)=831+18c$.

Put $h=\operatorname{rank}\rho_W$. Substituting gives two formulas with no private-neighbor hypothesis,
$$
 m=z(W)-776-18c-2j+h,\qquad 0\le h\le126+18c .
$$
Thus the upper target follows from finding one triangle for which the local equations have at least $1428-2j$ independent rows. The lower target follows from finding one triangle where their rank is at most $1402-18c-2j+h$. The triangles may differ. These thresholds are sufficient tests. The estimates on the ranks still need proof.

For any $W$ the functions in $\mathcal Z(W)$ arising from
$$
 K=f\mathbf1^t-\mathbf1 f^t,\qquad
 K=AB+BA+B,\quad B^t=-B,\quad B\text{ supported on }W\times W
$$
by taking the nonedge entries account for explicit freedoms. Here $f$ is supported on $W$. Indeed $D(K)=0$ in the first case by centering, and in the second by the identity $[A,AB+BA+B]=2[J,B]$. If $a=b'=w$, these give all $g(W)$ dimensions. To see independence before restriction use the block from $W$ to $S$, which has the form $f_W\mathbf1_S^t+B_{WW}A_{WS}$. The rows of $A_{WS}$ together with $\mathbf1_S^t$ are independent. Indeed the span of $\mathbf1,e_i,Ae_i$ for $i\in W$ has dimension $1+a+b'=1+2w$ by projecting to the three eigenvalues. Restricting to $S$ removes exactly $w$ dimensions. Finally the nonedge restriction is injective on the kernel of $D$, since an edge-supported element of that kernel would be a combination of triangle rotations giving zero, excluded by [rotation independence](../lean/Conway99/SquareSplit.lean).

## Families indexed by vertices

Here is a second way to use the incidence equations. Instead of asking how many columns determine one solution, take a **linear family** of solutions and compare neighboring members. Put $M=\mathrm{squareSpace}(G)$, write $E,F$ for the vertex eigenspaces of $A$ at $3,-4$, and use $u_i=P_E e_i$, $v_i=P_F e_i$ for the projected vertices. Take
$$
 X\in\operatorname{Hom}(E,M),\qquad
 X^i=X(u_i),\qquad B_i=P_F X^i .
$$
A solution is mixed since $AX+XA+X=0$, so $B_i=P_F X^i P_E$ and $X^i=B_i+B_i^t$. These conditions follow by restricting the equation to each pair of eigenspaces. The family has $54m$ degrees of freedom. In particular $B_i$ depends linearly on $u_i$.

On unordered edges measure
$$
 g_{ij}=(B_i-B_j)(e_i-e_j)\in F .
$$
Write $h_i=B_i e_i$. We first give the **exact dimension of the space defined by three local rules**. A further obstruction may prevent extension to a family $X$.

**Proposition.** The following equations on $g,h$ define a space of dimension $28875$, with $h$ uniquely determined by $g$. They hold for every family as above.
$$
\begin{aligned}
 & h_i(i)=0,\qquad \sum_{j\sim i}g_{ij}=8h_i+\sum_{j\sim i}h_j,\\
 & g_{ij}(i)=g_{ij}(j)=h_i(j)+h_j(i),\\
 & \sum_{\mathrm{cyc}(i,j,k)} \big(g_{ij}(k)-h_i(k)-h_j(k)\big)=0
                   &&(ijk\text{ a triangle}).
\end{aligned}
$$

**Proof.** Each $B_i$ is skew on the principal block of every triangle, since $X^i$ is zero there. This gives the diagonal and endpoint equations. In the last sum the terms from a fixed $B_i$ are $-(B_i)_{kj}-(B_i)_{jk}$, which cancel. For the first vector equation use both $B_i A=3B_i$ and $\sum_{j\sim i}B_j=3B_i$. The coefficient $14-3-3$ is eight. Thus $h$ is recovered by inverting $8I+A$ on the vertex index.

For the converse dimension count, the restrictions of $F$ to a triangle are onto. In fact the $v_i$ on **two** triangles sharing a vertex are independent. Their Gram submatrix is $1/7$ times $3I-A_{\rm sub}+J/9$. The two triangles have no other cross edges since $N(i)$ is a matching. The largest eigenvalue of their adjacency is $(1+\sqrt{17})/2<3$, by splitting into constants on each of the two pairs and their differences, then using the center equation. This proves independence.

Choose arbitrary $h_i\in F$ with $h_i(i)=0$, giving $99\cdot43$ parameters. Prescribe the two endpoints of $g_{ij}$ by the formula and its third triangle value freely subject to one sum per triangle, yielding $2\cdot231$ more parameters. Lift each triple to a vector of $F$. For these lifts the error in the first vector equation is zero at $i$ because $\sum_{j\sim i}h_i(j)=-4h_i(i)=0$.

For a set $S$, write $F_S=\{w\in F:w|_S=0\}$. The allowed corrections to the lifts form the domain of
$$
 \bigoplus_{ij\ \mathrm{edge}} F_{T(ij)}
 \longrightarrow \bigoplus_i F_{\{i\}},
 \qquad w\longmapsto \left(\sum_{j\sim i}w_{ij}\right)_i ,
$$
where $T(ij)$ is the unique triangle of $ij$. This map is onto. Indeed a tuple $a_i\in F_{\{i\}}$ orthogonal to its range must have $a_i+a_j$ in the span of the three projected vertices of $T(ij)$. Combining the three pairwise sums puts $a_i$ in that span for every triangle through $i$. Two of these spans intersect in just $\mathbb Qv_i$ by independence. As $a_i(i)=0$, we have $a_i=0$. Thus the remaining freedom is $693\cdot41-99\cdot43$. The total is
$$
 99\cdot43+2\cdot231+(693\cdot41-99\cdot43)=28875 .
 \qquad\square
$$

Let $\ell$ be the dimension of families giving zero readings and let $d$ be the codimension of the actual readings in this local space. It follows that
$$
 54m=28875+\ell-d,\qquad
 \begin{cases}
  m\le550 &\text{if }\ell\le878,\\
  m\ge450 &\text{if }d\le4575 .
 \end{cases}
$$
In the upper test use $54\cdot551=29754$. Both tests are sufficient. In particular the dimension $28875$ alone does not bound $m$ in either direction.

### The kernel as a trilinear form

Let $V_{ij}=B_i e_j$ and $V_{ijk}=V_{ij}(k)$, so $V\in E\otimes E\otimes F$. Then the kernel condition is **exactly**
$$
 V_{ii}=0,\qquad V_{ij}=-V_{ji}\quad(i\sim j).
$$
Indeed $g=0$ forces $h=0$ by the first rule, and the rest follows by subtraction. On a triangle with distinct vertices $V_{ijk}$ is alternating in all three indices, since the last two interchange with a minus sign on every edge. Also $\sum_{j\sim i}V_{ij}=0$ at every vertex.

For an additional condition put $R_{ij}=X^i_{ij}$ and $S_{ij}=V_{ij}+V_{ji}$. The matrix $R$ has rows in $E$, is zero on the diagonal and edges, and has zero column sums. Indeed $R_{ij}=V_{iji}$, and the contraction over the first and last indices vanishes by $E\perp F$. Each scalar component of $S$ is a symmetric form in $\mathrm{Sym}^2 E$ vanishing on the diagonal and edges. For a square $iujv$ one has
$$
 S_{ij}(i)=R_{ij},\quad S_{ij}(j)=R_{ji},\quad
 S_{ij}(u)=-R_{uv},\quad S_{ij}(v)=-R_{vu}.
$$
For example
$$
 S_{ij}(u)+S_{ju}(i)+S_{ui}(j)
       =X^i_{ju}+X^j_{ui}+X^u_{ij}= -X^u_{uv}
$$
and the second and third terms on the left vanish. The kernel conditions concern all tensors in $E\otimes M$, including sums of tensors of rank one.

### An exclusion for every graph

The edge map has **no nonzero decomposable tensor in its kernel**, even after extending scalars to $\mathbb C$. In fact it has a stronger restriction property for one solution.

**Lemma.** Let $T$ be a set of vertices such that $z^t A_{TT} z\le3z^t z$ for all real $z$ on $T$. For $X\in M_{\mathbb C}$ put $B=P_FX$. If $B e_i=0$ outside $T$, then $X=0$.

**Proof.** Each row of $B$ is a $3$-eigenvector supported in $T$. On a connected component $C$ of $G[T]$ on which some row is nonzero, the top eigenvalue is exactly three. Its eigenspace is spanned by a strictly positive real vector $a$ on $C$. To see this, take the absolute value of a real eigenvector, which cannot decrease its quadratic form and so still attains equality. A zero propagates to all neighbors. Subtracting a multiple of this positive vector from any other real eigenvector to obtain a zero at one vertex proves simplicity by the same argument. Apply this to real and imaginary parts.

Consequently $B e_i=a_i w$ on $C$ for a fixed $w\in F_{\mathbb C}$. Vanishing of $X=B+B^t$ on the diagonal gives $w_i=0$ there. Every neighbor $j$ of $C$ outside $C$ is outside $T$. At an edge $ij$ with $i\in C$, vanishing of $X_{ij}$ and $B e_j=0$ now gives $w_j=0$. Thus $w$ is supported away from $C$ with no edges to it.

For any nonempty sets $S_1,S_2$ with no intersections or edges between them, suppose each supports a nonnegative nonzero vector with adjacency quotient at least three. Neither quotient can exceed three. Indeed take a linear combination with total sum zero. Its quotient is the weighted mean of the two quotients with both weights positive, whereas on $\mathbf1^\perp$ adjacency has top eigenvalue three. Here $a$ has quotient three, and if $w$ were nonzero the vector of absolute values $|w|$ would have quotient at least four, since $Aw=-4w$ and all entries of $A$ are nonnegative. This is impossible. Hence there is no such component and $B=0$. $\square$

**Corollary.** For every nonzero $f\in E_{\mathbb C}$, the map
$$
 X\longmapsto
 \left(P_F X(e_i-e_j)\right)_{ij\ \mathrm{edge},\ f_i\ne f_j}
$$
is injective on $M_{\mathbb C}$.

**Proof.** Suppose all the displayed vectors vanish. For any row $y$ of $B$, we have $(f_i-f_j)(y_i-y_j)=0$ on every edge. Summing this product over $j\sim i$, and using $Af=3f$, $Ay=3y$, gives
$$
 (8I+A)(f\circ y)=0 ,
$$
where $\circ$ denotes coordinatewise multiplication. Thus $y$ vanishes on the support of $f$. Across an edge from this support to its complement the values of $y$ are equal, so $y$ vanishes on its neighbors too.

Put $T=V(G)\setminus N[\operatorname{supp}f]$. If $A_{TT}$ had a vector with quotient above three, its absolute value would also have quotient above three, contradicting the preceding two-set argument with $|f|$ on the first set. The lemma gives $X=0$. Taking $X^i=f_iX$ proves the exclusion. $\square$

## Projected columns at a vertex

There is a separate calculation for a single matrix, using one closed neighborhood. Fix $i$ and use the order $i,N,O$ for $i$, its fourteen neighbors and its 84 nonneighbors. Let $R$ be the adjacency block from $N$ to $O$, and $C$ the adjacency on $O$. Each column of $R$ labels its vertex by the two common neighbors with $i$. They are a nonmatched pair in $N$, and all such pairs occur exactly once.

### A consequence of the outside triangles

For each $a\in N$, the twelve neighbors of $a$ in $O$ come in six pairs $x,y$ with $axy$ a triangle. Let $D_i$ be the graph on $O$ of all these pairs. This is the union of cycles in [the column construction](column_cycles.md). Write $F_{N[i]}$ for the vectors of $F$ vanishing on the closed neighborhood. Then for any real $z\in F_{N[i]}$,
$$
 \boxed{\quad
 \sum_{xy\in E(D_i)}(z_x-z_y)^2
   = \sum_{T\subset O}\left(\sum_{x\in T}z_x\right)^2
         +\sum_{x\in O} z_x^2 ,
 \quad}
$$
where $T$ runs over triangles. Indeed $Cz=-4z$ on $O$. Every vertex of $O$ lies on two edges of $D_i$ and five triangles wholly in $O$. The latter triangles partition the remaining edges of $C$. Thus for their incidence matrix $H$ one has $H^tH=5I+C-A(D_i)$. This proves the identity and shows that the differences on $D_i$ determine $z$.

In particular the [231 rotations](../lean/Conway99/SquareSplit.lean) alone have image of dimension at least $37$ under $X\mapsto P_F X e_i$. The whole image has dimension at most $43$ because $(P_FX)_{ii}=0$. To see the lower estimate, take $w\in F_{\{i\}}$ orthogonal to the projected rotation columns. A triangle $axy$ as above has column $\pm(e_x-e_y)$ by [the rotation rule](../lean/Conway99/TriangleRotation.lean). A triangle through $i$ with other vertices $a,b$ has column $\pm(A+I)(e_a-e_b)$ by the commutator formula. Thus $w$ is constant along $D_i$ and on each of the seven pairs in $N$. The entries on $N$ sum to zero. They give at most six parameters and determine $w$, by applying the boxed identity to the difference of two choices with the same restriction. This proves the lower estimate $43-6$. No extension property of general columns is used.

### The local count for a whole neighborhood

Write $B=P_FX$ and
$$
 K_i=\{X\in M:B e_j=0\text{ for every }j\in N[i]\}.
$$
The following estimates are on paper,
$$
 \dim(M/K_i)\le551,\qquad
 X\in K_i\ \Longrightarrow\ X e_i=0,\quad
 X e_a\in E_{N[i]}\quad(a\in N).
$$
Here $E_{N[i]}$ also means vanishing on the closed neighborhood. To check the local dimensions, the principal blocks on $N$ of the two projections multiplied by seven are $4I+A_N-2J/11$ and $3I-A_N+J/9$. Both are nonsingular, as is seen on the constants, the centered functions constant on pairs, and the functions antisymmetric on pairs. Hence $\dim E_{N[i]}=40$ and $\dim F_{N[i]}=30$. Vanishing on $N$ implies vanishing at $i$ by the eigenvector equation.

First record $B e_i$, costing at most $43$ parameters. On its kernel put $w_a=B e_a$ for $a\in N$. They sum to zero by $BA=3B$. Each vanishes at $i$ by skew symmetry on edges. Write $Y_{ab}=w_a(b)$ on $N$. The diagonal is zero, the row and column sums are zero, and $Y_{ab}+Y_{ba}=0$ on matched pairs. The skew part is a skew matrix of order fourteen with zero sums, of dimension $\binom{13}2=78$. For each nonmatched pair $a,b$ with corresponding site $x\in O$, the symmetric part satisfies
$$
 Y_{ab}+Y_{ba}=X_{ab}=-X_{ix}.
$$
Now $X e_i=B^t e_i\in E_{N[i]}$. This gives at most $40$ more parameters. Once these restrictions are fixed, the differences of two lifts $w_a$ lie in $F_{N[i]}$ and sum to zero, costing at most $13\cdot30$. The total is $43+78+40+390=551$. If all the readings vanish, so does $X e_i$ by the same square rule. Then $X e_a=B^t e_a$ has the required eigenvalue and vanishing entries.

### Which prescriptions have been counted

The local count is exact if one imposes only the conditions used at the center. Specifically take $B=P_FBP_E$ with $X=B+B^t$. Impose the diagonal and edge conditions on the closed neighborhood, and the square conditions at $i$. The dimension of the attainable tuples $(B e_a)_{a\in N[i]}$ under these rules is exactly $551$.

To see this take arbitrary $h\in F_{\{i\}}$ and $t\in E$ such that $t|_N=-h|_N$. The independent projected coordinates on $N$ allow these choices with $43+40$ parameters. Then $t_i=0$ and $r=h+t$ vanishes on the closed neighborhood. Prescribe $Y_{ab}+Y_{ba}=-r_x$ on each nonmatched pair with label $x$, zero on matched pairs and on the diagonal. The row sums of $Y+Y^t$ are $7h_a$ because $(Ar)_a=-4h_a+3t_a=-7h_a$. Give the skew part of $Y$ row sums $h_a/2$. This is possible since $\sum_{a\in N}h_a=0$, with $78$ free parameters. Thus $Y$ has row sums $4h_a$ and column sums $3h_a$.

Lift each row $Y_{a*}$ to a vector $w_a\in F$, which necessarily has $w_a(i)=-h_a$. The condition $\sum w_a=3h$ can be imposed by correcting one lift in $F_{N[i]}$. There are $390$ parameters left in all the lifts. Define $B$ on $P_Ee_a$ by $w_a$. This prescribes $B e_i=h$ since $3P_Ee_i=\sum_{a\in N}P_Ee_a$. Extend to a map $E\to F$ with $B^t e_i=t$. The extension is possible because evaluation at $i$ is onto on $F$, and already has the required values $-h_a$ on the prescribed basis vectors' images. The resulting local data satisfy all the conditions above. Conversely the tuple recovers $h,Y$, and $r$ by the squares at $i$, hence also $t$. This proves the claimed dimension.

Write $\delta_i$ for the codimension of the tuples that extend to the **full** square space within this local space. Now
$$
 m=551+\dim K_i-\delta_i,\qquad
 450\le m\le550\quad\Longleftrightarrow\quad
 1\le\delta_i-\dim K_i\le101 .
$$
The count of $551$ concerns local prescriptions. One must still compare the extensions of those prescriptions to the solutions invisible at the vertex.

## Relations independent of the local rules

There are further equations on the family readings. Write $k$ for the dimension of the [edge kernel](../lean/Conway99/EdgeKernel.lean). For every member $b$ of that kernel one has
$$
 \sum_{ij\ \mathrm{edge}} b_{ij}g_{ij}=0\quad\text{in }F.
$$
Indeed $b$ is symmetric, has zero diagonal and row sums and has $P_E bP_E=0$. Hence
$$
 \sum_{ij\ \mathrm{edge}} b_{ij}(u_i-u_j)(u_i-u_j)^t=-P_E bP_E=0 .
$$
Apply the bilinear map $(u,v)\mapsto P_F X(u)v$ to this tensor identity.

**Proposition.** At least $40k$ scalar equations from these vector equations are independent on the $28875$-dimensional space of local readings. In particular $d\ge40k$.

**Proof.** Write $D_T=\operatorname{span}\{v_j:j\in T\}$ for a triangle. There is a rational quotient $\pi:F\to\mathbb Q^4$ such that
$$
 \dim \pi D_T=3,\qquad
 \bigcap_{T\ni i}\pi D_T=\mathbb Q\pi v_i .
$$
To verify this choose three triangles through each vertex. Their seven projected vertex vectors in $F$ are independent. Indeed $v_a$ for $a\in N(i)$ are independent by the neighborhood calculation and $-4v_i=\sum_{a\sim i}v_a$. For any one of these seven-vector sets separately, we can map the center to the first coordinate vector and the three pairs to $(e_2,e_3),(e_2,e_4),(e_3,e_4)$. Their three spans intersect precisely in the first line. This proves that the required rank conditions impose nonvanishing of finitely many nonzero polynomials on the quotient map. For the intersection condition use independence of the three normals to the three hyperplanes, computed by minors. A product of nonzero polynomials is nonzero and the rationals are infinite, so all conditions, including rank three on every triangle, can hold simultaneously.

Let $L=\ker\pi$, of dimension forty. Consider a putative dependence among the equations paired with arbitrary vectors of $L$. Its coefficients are an $L$-valued edge weight $f_{ij}$ with zero sums at vertices, a tensor in $\mathrm{edgeKernel}\otimes L$. Pair it just with the local readings with $h=0$ and all three triangle coordinates zero on every edge. These are precisely the kernel of the correction map used in the dimension calculation. Thus there are $a_i\in F$ with
$$
 f_{ij}-a_i-a_j\in D_{T(ij)}
$$
by taking the adjoint of the correction map. Projecting shows that $\pi a_i+\pi a_j\in\pi D_T$ for all edges of $T$, hence $\pi a_i\in\pi D_T$ for every $T$ through $i$. We may subtract a multiple of $v_i$ from $a_i$ to arrange $a_i\in L$. Then $L\cap D_T=0$ gives $f_{ij}=a_i+a_j$. The zero sums give $(14I+A)a=0$, so $a=0$. This proves independence. $\square$

### A necessary tensor for exceeding 550

Use the tensor $V$ in the kernel of the family readings. If $m\ge551$, its space has dimension at least $879+40k$. For **each** vertex $i$ there is then a subspace of dimension at least $9+39k$ satisfying the two additional equations
$$
 \boxed{ V_{abi}=-V_{bai}\quad\text{for all }a,b,\qquad
 V_{iab}=0\quad\text{for all }a,b\in N(i). }
$$
Here the subspace may depend on $i$.

Indeed $(V_{abi}+V_{bai})_{ab}$ belongs to the space of far symmetric $3$-eigenforms, of dimension $792+k$ by [`positive_far_rank`](../lean/Conway99/BalancedPositive.lean). Killing it forces $R_{ix}=0$ at every $x$ by the contraction identities. On $N(i)$, therefore, the matrix $(V_{iab})_{ab}$ is skew, since its symmetric part consists of entries of $X^i$ on the closed neighborhood and the entire row $X^i e_i$ vanishes. The row sums are zero by $V_{ia}\in F$ and $V_{iai}=0$. Killing that last skew matrix costs at most $78$ equations. Subtraction gives the claim.

On this subspace both edge vectors
$$
 (V_{iaj})_{j}\in F_{N[i]},\qquad (V_{jia})_{j}\in E_{N[i]}
 \qquad(a\sim i)
$$
vanish throughout the closed neighborhood. For the second vector use $V_{jia}=-V_{ija}$ for $j\sim i$. The cycle identity therefore applies to the first vector without any unknown entries on $N[i]$. A proof that this subspace has dimension at most $8+39k$ at even one vertex would suffice for the upper target. No such inequality is used here.

## What must change

Use the notation of [`period_rank` and `balanced_periods`](../lean/Conway99/BalancedPeriods.lean). Write $p$ for the dimension of periods, $p_0$ for the radical on periods, $k$ for the dimension of the edge kernel and $s$ for the dimension of the silent skew edge weights. Then
$$
m=298+p-k,\qquad
b=67+p+p_0+s-2k=m-231-k+s+p_0.
$$
The [edge result](../lean/Conway99/EdgeNine.lean) and [boundary comparison](../lean/Conway99/BoundaryRank.lean) give $0\le s\le k\le9$. It follows that
$$
\begin{aligned}
450\le m\le550 &\iff 152\le p-k\le252,\\
450\le b\le550 &\iff 383\le p+p_0+s-2k\le483 .
\end{aligned}
$$
In particular the first interval by itself gives only $210\le b\le580$, since $0\le p_0\le p$. To require both, one must have $2m-529+s\ge450$, hence $m\ge485$, and $p_0\ge681-m+k-s$. At $m=550$ this last condition already asks for at least 131 dimensions in the radical.

## A signed form on the periods

All spaces are rational. Real orthogonal diagonalization can be used to calculate inertia since scalar extension preserves rank. Matrices carry the inner product $\langle X,Y\rangle=\operatorname{tr}(X^tY)$. Write $L X=AX+XA+X$ and let $P$ be orthogonal projection onto $D$. A matrix is *centered* if its row sums vanish. A *close* matrix has support on the diagonal and edges. A *far* matrix vanishes there. The adjacency relation gives
$$
A^2=12I-A+2J,\quad
\mathbb Q^{99}=\langle\mathbf1\rangle\oplus E\oplus F,
\qquad (A|_E,A|_F)=(3I,-4I),\quad (\dim E,\dim F)=(54,44).
$$
Here $J=\mathbf1\mathbf1^t$. These decompositions are orthogonal. Write $\mathcal C=\mathrm{Sym}^2 E\oplus\mathrm{Sym}^2 F$ for the centered symmetric matrices commuting with $A$, and $\mathcal V$ for its far part. On $\mathcal C$ the form
$$
 [X,Y]=\langle LX,Y\rangle/7
$$
is positive on the first block and negative on the second. On centered symmetric matrices $L^2=49\Pi_{\mathcal C}$.

**Proposition.** The inertia of $[\, ,\,]$ on $\mathcal V$, in the order positive, negative, zero, is
$$
\boxed{(792+k,\ 527+k,\ 364-k).}
$$
Its radical consists of $LZ$ for thin edge weights $Z$, meaning symmetric edge matrices with zero sums at vertices and on triangles. In particular every direction in that radical has equal entries on opposite diagonals of each square.

**Proof.** The orthogonal projection of close matrices into $\mathcal C$ has rank $792-k$. Indeed, if a symmetric close $Z$ projects to zero, its centered compression is mixed and $LZ=f\mathbf1^t+\mathbf1 f^t$ for some $f$. On a nonedge $ij$ this is the perimeter sum on its square. Thus $f_i+f_j=f_u+f_v$ on each square $iujv$. Summing over the 84 distinct nonneighbors $j$ of $i$ gives
$$
83 f_i+\mathbf1^tf-13(Af)_i=0.
$$
Each neighbor is used twelve times. On $E,F$ the coefficients $83-13\theta$ are nonzero, so $f$ is constant. If $LZ=\alpha J$, the centered compression of $Z$ is mixed and its row sums are constant, since $(A+15I)Z\mathbf1=99\alpha\mathbf1$. Thus $Z=Z_{\rm mix}+\alpha J/29$. Pairing with $J-I-A$ gives $0=99\cdot84\,\alpha/29$, since $Z$ is close and the mixed block is orthogonal to $J,I,A$. This proves $LZ=0$. The converse follows by restricting $L$ to the two nonconstant pure blocks. Hence
$$
\dim\mathcal V=1485+990-792+k=1683+k .
$$
For a thin $Z$, its shift is far by the edge and triangle sums, centered and commuting by $A^2+A=12I+2J$. The identity $[LZ,V]=7\langle Z,V\rangle=0$ holds for $V\in\mathcal V$. These shifts have dimension $364-k$ by [`edge_shifts_rank`](../lean/Conway99/BalancedPeriods.lean). The far positive block $\mathcal E_0=\mathrm{Sym}^2 E\cap\mathcal V$ has dimension $792+k$ by [`positive_far_rank`](../lean/Conway99/BalancedPositive.lean).

To fill the remaining dimensions, let $\mathcal G$ consist of trace-free $Y\in\mathrm{Sym}^2 F$ such that, writing $d_i=Y_{ii}$,
$$
 Y_{ij}+d_i+d_j=\lambda_T\quad\text{for all three edges }ij\text{ of each triangle }T .
$$
There are $462$ scalar comparisons. At least $k$ of them are dependent. Indeed a kernel edge weight $W$ has zero row and triangle sums and $LW=0$, so
$$
\sum_{ij\ {\rm edge}} W_{ij}(Y_{ij}+d_i+d_j)=\tfrac12\langle W,Y\rangle=0.
$$
Here edges are unordered. This gives independent relations because the comparison space is the full direct sum of the planes of triangle sum zero. Thus $\dim\mathcal G\ge989-462+k=527+k$.

Let $B$ be the triangle-by-vertex incidence. Summing the three-edge rule at a vertex and using $YA=-4Y$ gives
$$
 (10I+A)d=2 B^t\lambda,\quad
 \mathbf1^t\lambda=0,\quad
 \|d\|^2\le\tfrac13\|\lambda\|^2.
$$
For the last inequality use $B^tB=7I+A$. The squared singular values of $2(10I+A)^{-1}B^t$ off constants are $40/169$ and $1/3$.

Choose linearly a symmetric close $Z$ with diagonal $-d$, edge sums $d_i$ at vertices and triangle sums $\lambda_T$. These margins are consistent. The only relation between arbitrary vertex and triangle sums of edge entries is that the former total twice the latter. Indeed a relation $a_i+a_j+b_T=0$ on every edge makes $a_i$ constant on each triangle and therefore constant by connectedness. Here both totals vanish. Different choices of $Z$ differ by a thin matrix.

Then $Z$ is centered and $LZ$ agrees with $Y$ on the diagonal and edges. For example its entry on $ij$ is $-d_i-d_j+\lambda_T$. Consequently
$$
 \psi(Y)=Y-LZ\in\mathcal V .
$$
On centered close matrices of this form,
$$
 \langle Z,LZ\rangle
 =\sum_T 2\lambda_T^2-3\sum_i d_i^2\ge\|\lambda\|^2 .
$$
In fact the edge contribution is $2\sum_T\lambda_T^2-2\sum_i d_i^2$ and the diagonal contribution is $-\sum_i d_i^2$. Since $\psi(Y)$ is far,
$$
 [\psi(Y),\psi(Y)]
 =-\|Y\|^2-7\langle Z,LZ\rangle .
$$
For this identity use $[LZ,\psi(Y)]=0$, $LY=-7Y$ and $\langle Y,Z\rangle=\langle LZ,Z\rangle$. The image is negative definite. It is orthogonal for the signed form to $\mathcal E_0$ by the same calculation with a far positive matrix in place of $\psi(Y)$. The three spaces have total dimension at least
$$
 (792+k)+(527+k)+(364-k)=1683+k,
$$
so equality holds throughout. This proves the proposition. $\square$

## Two projections and their signs

Let $U=\{H\in D:(HA)_{ij}=0\ \text{on edges}\}$. Its dimension is $1386+s$ by the [boundary rank](../lean/Conway99/BoundaryRank.lean). Each $H\in U$ is centered, since the sum of $(HA)_{ij}$ over $j\sim i$ is $2(H\mathbf1)_i$. For a far $W$, exchanging its two entries on each square interchanges $(WA)_{ij}$ and $(WA)_{ji}$ on edges. Indeed each edge $ij$ gives a matching between the twelve neighbors of $i$ outside the triangle and the corresponding twelve at $j$, by uniqueness of the other common neighbor. Thus $P\mathcal V\subset U$. Also $LH$ is far and commuting for $H\in U$ by $A^2+A=12I+2J$. The restriction of $T=PLP$ to $U$ is self-adjoint with nullity $b$.

Give $\mathcal E_0$ its usual norm and $\mathcal G$ the positive norm
$$
 \|Y\|_*^2=\|Y\|^2+14\|\lambda\|^2-21\|d\|^2 .
$$
Let $\mathcal H=\mathcal E_0\oplus\mathcal G$ with this orthogonal sum metric, $\Sigma(X,Y)=(X,-Y)$, and
$$
 \Phi:\mathcal H\longrightarrow U,\qquad
 \Phi(X,Y)=P(X+Y),\qquad \Phi=(\Phi_+,\Phi_-).
$$
This is the map induced by $P$ on the signed quotient $\mathcal V/\operatorname{rad}\mathcal V$. In fact $(X,Y)$ represents $X+\psi(Y)$, and $PLZ=0$ for every close $Z$. Its kernel identifies isometrically for the signed form with the periods. This follows by taking the centered far commuting matrices with equal square entries and dividing by the thin shifts, or equivalently taking the orthogonal complement to those shifts inside that space, as in [BalancedPeriods](../lean/Conway99/BalancedPeriods.lean).

**Proposition.** Write $C_\pm=\Phi_\pm\Phi_\pm^*$ with the adjoints for the given positive metrics. Then
$$
 \boxed{T|_U/7=C_+-C_-,\qquad 0\le C_++C_-\le I_U .}
$$
In particular, if the period form has inertia $(p_+,p_-,p_0)$, then
$$
 \operatorname{In}(T|_U)
 = (792+k-p_+-p_0,\ 527+k-p_--p_0,\ b).
$$
For $r=\operatorname{rank}(C_++C_-)$ the exact two-sided test is
$$
 \boxed{m=1617+k-r,\qquad 450\le m\le550\iff1067+k\le r\le1167+k.}
$$

**Proof.** For $H\in U$, $V\in\mathcal V$ with class $v\in\mathcal H$, we have
$$
 [LH,V]=7\langle H,V\rangle=7\langle H,\Phi v\rangle.
$$
Hence $LH$ has class $7\Sigma\Phi^* H$. Project by $P$ to get the first identity. Since $X,Y$ are in orthogonal blocks, $\|P(X+Y)\|^2\le\|X\|^2+\|Y\|^2\le\|X\|^2+\|Y\|_*^2$. This gives the operator inequality.

The image of $\Sigma\Phi^*$ is the signed orthogonal complement to $\ker\Phi$ in $\mathcal H$. Removing the definite parts of $\ker\Phi$ consumes $p_+,p_-$ dimensions of the two signs. Its radical then consumes one of each sign per dimension. To see the latter, pair an isotropic basis $u_i$ with dual vectors $v_i$ in the remaining nondegenerate space. Subtract $\tfrac12\sum_j[v_i,v_j]u_j$ from each $v_i$ to make the dual space isotropic. The resulting planes have one sign each and their intersection with $(\ker\Phi)^\perp$ consists of the $u_i$. Pulling the form back to $U$ preserves the positive and negative indices and gives the asserted inertia. Finally
$$
 r=\operatorname{rank}\Phi=1319+2k-p=1617+k-m
$$
by $p=\dim\ker\Phi$ and $m=298+p-k$. $\square$

### An independent sign check

On the entire 2079-dimensional sign space, $T$ has 98 additional positive directions (the two vertex eigenvalues $11/2,9$) and $595-s$ additional zero directions by the [contact partition](../lean/Conway99/BalancedContact.lean). In the hypothetical case $p=k=0$ this gives
$$
 \operatorname{In}(T)=(890,527,662).
$$
This differs from the earlier informal count in [spectral relations](spectral_relations.md). One can decide which count to use without constructing $\mathcal G$.

In $\mathcal C$ the signed orthogonal complement to $\mathcal V$ is the image of close matrices $Z$ by $Z\mapsto L(Z_c)/7$, with $Z_c=(I-J/99)Z(I-J/99)$. Write $a$ for the diagonal, $r=Z\mathbf1$, $\lambda$ for the triangle sums of edge entries, and $r_\theta$ for the spectral components of $r$. Seven times the pullback of the signed form is
$$
\begin{aligned}
\langle Z_c,LZ_c\rangle
&=-3\|a-2r/3\|^2+2\|\lambda\|^2\\
&\quad+\left(\tfrac43-\tfrac{29}{99}\right)\|r_{14}\|^2
+\sum_{\theta=3,-4}\left(\tfrac43-\tfrac{2(15+\theta)}{99}\right)\|r_\theta\|^2 .
\end{aligned}
$$
In fact $\langle Z,LZ\rangle=\|a\|^2+4a^t(r-a)+2\|\lambda\|^2$. Compression removes the constant-constant block and the two transposed constant-to-centered blocks, of eigenvalues $29$ and $15+\theta$ for $L$.

The only margin relation is $2\mathbf1^t\lambda=\mathbf1^t(r-a)$. Eliminating the mean of $\lambda$ adds $(3/14)\|(r-a)_{14}\|^2$. The form is negative definite on the 99 dimensions $r=\lambda-\operatorname{mean}(\lambda)\mathbf1=0$ and positive definite on the $99+230$ dimensions $a=2r/3$. Its radical before taking the image has dimension $364$, precisely the thin weights. The image loses $k$ of those dimensions. Subtracting $329+(364-k)$ from 1485 and $99+(364-k)$ from 990 recovers both indices of $\mathcal V$ above.

## What grids can supply

Let $g$ count induced $3\times3$ rook grids, and let $H$ be the adjacency matrix on these grids, two being joined if they share a triangle. Put $e=\tfrac12\mathbf1^t H\mathbf1$. A grid has six triangles. By [grid closure and the corner rule](grid_tests.md), distinct grids meet in at most a point or a triangle. For the indicator $v_S$ of a grid $S$, $A v_S=3v_S+\mathbf1$. Write $J_S=v_Sv_S^t$ and $t_S$ for the indicator of its six triangles.

**Proposition.** The functionals $V\mapsto\langle J_S,V\rangle$ on the periods have representing vectors $G_S$ for the signed form. Their Gram matrix is
$$
 \boxed{([G_S,G_T])_{S,T}=\tfrac{12}{11}\mathbf1\mathbf1^t-12I-8H .}
$$
This is also the pairing matrix in the [grid witness argument](grid_tests.md) divided by 2079. In particular its positive and negative indices are lower bounds on $p_+,p_-$. Put $\epsilon=1$ if $g+4e\equiv3\bmod 8$, and $\epsilon=0$ otherwise. Then
$$
 p-p_0\ge g-\epsilon,\qquad
 m\ge289+g-\epsilon+p_0,\qquad b\ge49+s+g-\epsilon+2p_0 .
$$
The [parallel proof of the congruence](few_grids.md#the-period-lost-by-grids) now includes the implication $p<g\Rightarrow g\equiv3+4e\bmod8$ in [GridResidue](../lean/Conway99/GridResidue.lean). The signed-form argument here applies to $p-p_0$. A single grid gives a negative direction, with squared signed norm $-120/11$.

**Proof.** Set $\alpha=-13/1617$ and $a=20/1617$. Choose a close $Z_S$ with constant diagonal $a$, row sums $r=(v_S+(a-\alpha)\mathbf1)/2$ and triangle sums $t_S-(\alpha+2a)\mathbf1$ on the edges. This is possible by the margin argument above since $825\alpha+1749a=15$. Then
$$
 G_S=J_S-\alpha J-L Z_S
$$
is far, by its prescribed margins, and centered, since $29a+169\alpha=-1$ and $(LZ_S)\mathbf1=(15I+A)r$. Its centered compression commutes with $A$ because $v_S-\mathbf1/11\in E$. It has equal entries on each square, hence represents a period modulo the thin shifts. For $V\in\mathcal V$,
$$
 [G_S,V]=\langle J_S,V\rangle ,
$$
since $LJ_S=7J_S+v_S\mathbf1^t+\mathbf1 v_S^t$ and $\langle Z_S,V\rangle=0$. Representing vectors need not be unique if $p_0>0$.

For $n=|S\cap T|$ and $u=t_S^t t_T$, pairing $G_S$ with $J_T$ gives $n^2-n-14u+96a+12\alpha$. In fact $\langle Z_S,J_T\rangle=9a+2u-12(\alpha+2a)$ and $2v_T^t r=n+9(a-\alpha)$. For equal grids $(n,u)=(9,6)$, for an edge of $H$ they are $(3,1)$, and otherwise $n\le1$ and $u=0$. This gives the matrix.

Now $D_g=3I+2H$ has odd determinant. Our matrix is $-4D_g+(12/11)\mathbf1\mathbf1^t$. It can lose at most one rank, and singularity requires $\mathbf1^t D_g^{-1}\mathbf1=11/3$. Reducing rational numbers with odd denominators modulo 8, one has
$$
 D_g^{-1}\equiv3I-2H+4H^2,\qquad
 \mathbf1^tD_g^{-1}\mathbf1\equiv3g-4e\pmod8 .
$$
Here the sum of the squared degrees is even. Since $11/3\equiv1$, multiplying by 3 gives the asserted necessary congruence. The Gram rank cannot exceed $p-p_0$, proving the inequalities. $\square$

The [single-vector theorem](../lean/Conway99/BalancedVectors.lean) identifies the span of rank-one tests modulo the old tests with the grid span. For a lower bound of 450, let $p_{\rm miss}$ count periods on which **all** grid sums vanish. Rank-nullity gives
$$
 p_{\rm miss}\ge p-g\ge152+k-g .
$$
Every grid supplies six distinct prisms by choosing two rows or two columns. A prism belongs to at most one grid, because it contains a nonedge. Hence $6g\le849$ by [`prism_cap`](../lean/Conway99/GridTrade.lean), so even these local bounds demand $p_{\rm miss}\ge11+k$. Using [Zhang's reported bound of 63](https://github.com/mxym/math/blob/3d2ce621c392e47246540d39a83c8283016c5305/research/theory-2026-12-13/conway-99/grid-bound-63/README.md) instead demands $p_{\rm miss}\ge89+k$. The latter comparison uses the external bound and does not certify its chain of prior inputs. Neither calculation provides the missing periods.
