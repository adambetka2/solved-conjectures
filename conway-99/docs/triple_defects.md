# Global corrections at three columns

30 December 2026. Work over the rationals for every graph in the [locked question](../lean/Conway99/MathlibStatement.lean), with no automorphism hypothesis. The target is the [crossing](triple_columns.md) $h_c+d_u\le3$. The [local extension calculation](triple_support.md) leaves 1830 square equations and 630 edge readings. Separate corrections that leave the square equations unchanged from those needed for the signs. The approach is to identify the edge error after imposing all signs as a circulation on the triangles avoiding the independent triple. Compare the [edge circulation construction](derivations/edge_circulations.md#removing-columns-by-edge-circulations) at a triangle and at two intersecting triangles.

**Unchecked paper argument. The crossing remains open.** For the pair and third vertices chosen in [the counting argument](triple_columns.md#choosing-the-columns), four different quantities enter.

| What the calculation measures | Paper bound |
| --- | ---: |
| Third-column dimension at $u$ with signs and the mixed equation, allowing edge errors away from $W$ | at least 65 of 79 |
| Third-column dimension at $u$ from rotations, with all edge errors removed | at most 70 of 79 |
| Further conditions to restore the signs at $W$ once the exterior system holds | at most 5 at $u$, 4 at $c$ |
| New independent readings beyond rotations required for the proposed crossing | at least $6+h_c$ |

The [nonedge exclusion](#nonedge-weights-meeting-the-three-columns) extends the second limit to centered skew lifts using arbitrary edges and arbitrary nonedges meeting the triple. The [last section](#two-exterior-tests-for-the-actual-crossing) gives the two missing global estimates. None of the counts in this table improves the unconditional interval for $m$.

## Transport outside the three stars

Let $W$ be any independent triple, $U$ its open neighborhood and $O$ everything else. For $i\in U$ put $S_i=N(i)\cap W$ and $l_i=1_{S_i}$. Let $N$ have columns $l_i$. Call a site private if it has one label and shared otherwise. Write $P_a$ for the private sites of label $a$. When there is no common neighbor of $W$, there are ten private sites per label, six shared sites and 60 vertices in $O$. With a common neighbor the counts are eleven, four and 59.

**Transfer lemma.** On the edges $iz$ between $U$ and $O$ prescribe
```math
 \sum_{i\sim z,\ i\in U} l_i w_{iz}=b_z,\qquad
 \sum_{z\sim i,\ z\in O}w_{iz}=r_i.
```
Rational weights exist if and only if $Nr=\sum_z b_z$.

At each $z$ the label columns span $\mathbb Q^3$. Each label occurs twice there and a pair cannot occur together twice, since those two suppliers would have three common neighbors. A vector annihilating the columns cannot have just one or two nonzero coordinates. With three nonzero coordinates, the six occurrences have to be three distinct pairs, since a triple could have no further pair. The three pair sums force zero. Thus one may first prescribe all $b_z$.

It remains to show that changes preserving $b$ induce every change of $r$ in $\ker N$. By duality, suppose $t$ annihilates these changes. Then for each $z$ there is $q_z\in\mathbb Q^3$ with
```math
 t_i=l_i^tq_z\quad (i\sim z,\ i\in U).
```
We show $t\in\mathop{\mathrm{im}} N^t$. Each $i$ has at least eight neighbors in $O$, since its neighbors in $U$ number at most $\sum_{a\in W}|N(i)\cap N(a)|=6-|S_i|$. Each shared site has an outer neighbor seeing no other shared site. Any two shared sites have a label in common and so share at most one outer neighbor, with at most five competitors. At such a neighbor each label also occurs privately. Thus it suffices to show $t$ constant on each $P_a$.

Join two sites in $N(a)$ when they share an outer neighbor, giving the [graph $`J_a`$](triple_support.md#geometry) of minimum degree eight. The function $t$ is constant on components of $J_a[P_a]$. For $n=|P_a|$ the minimum degree there is at least $n-6$. Disconnection requires $n=10$ and two cliques of five. Every private site must then be joined in $J_a$ to all four shared sites at $a$. Its mate in the matching on $N(a)$ lies in the opposite clique since mates already have a unique common neighbor.

Suppose the two cliques have different values. Take a shared site $j$ at $a,b$. Its ten outer neighbors pairing it to the ten private sites at $a$ exhaust all its outer neighbors, since it sees two labels and their two distinct mates. At each of the ten vertices let $i$ be the private site at $a$, and $i'$ the second supplier at $b$ besides $j$. These $i'$ are distinct since they already share $b$ with $j$. At least eight are private since the other $ab$ site cannot occur and at most two sites have labels $bc$. For these eight or more we have $t_j=t_i+t_{i'}$. Both values of $t_i$ occur. Thus $b$ also splits with distinct values, and using $ac$ shows the same for $c$.

Each shared site now has ten outer neighbors and each sees a private site for each of its two labels. No outer neighbor sees a second shared site, so the sixty outer neighbors so counted exhaust $O$. No shared site is adjacent to a private site, since its only neighbors in $U$ are mates and all private sites have private mates.

### The parity obstruction

Give the larger private value at each label sign $+1$ and the smaller sign $-1$. Let $f$ be these signs, extended by zero. At an outer vertex seeing a shared $bc$ site, the private sites at $b,c$ have opposite signs. Indeed the ten outer neighbors of that shared site match all ten private sites at $b$ to all ten at $c$ with constant sum of values. The two private sites at $a$ have equal signs. Hence $(Af)_z=\pm2$ on $O$.

At a private site $i$ of label $a$, the mate has the opposite sign. Each other label supplies two private neighbors of $i$ in different cliques, since two in the same clique would already have that label and an outer vertex as common neighbors. On $W$ the signs balance and on shared sites there is no contribution. Thus
```math
 Af=-f+2g,\qquad g|_O\in\{1,-1\}^{O},\qquad g|_{W\cup U}=0.
```
Since $f$ is centered, $A^2+A=12I+2J$ implies $Ag=6f$. Each $z\in O$ has five neighbors in $U$ and nine in $O$, so $(Ag)_z$ is odd. This contradiction proves constancy and the transfer lemma. The [earlier compression proof](triple_support.md#excluding-two-distinct-values) uses a square sign to exclude two values. Here the incidence data alone suffice.

## Imposing all square signs

Take a skew matrix $K$ supported on edges with $K\mathbf1=0$. Then $X=[A,K]$ is symmetric, centered and has zero diagonal. Its square signs hold by cancellation of the four side weights. Also $L(X)=[A^2+A,K]=0$. If $K$ vanishes on the edges of a triangle, so does $X$, since the third vertex supplies the only common neighbor for each edge.

Prescribe $X_{az}=b_z(a)$ on $W\times O$ with $\sum_z b_z=0$. The transfer lemma with $r=0$ gives $K_{iz}=w_{iz}$ on $U,O$. The remaining divergence on $O$ has sum zero. The induced graph on $O$ has minimum degree eight and is connected. Otherwise a centered linear combination of two component indicators would have adjacency quotient at least eight, exceeding three. Edges of a spanning tree in $O$ can therefore cancel the remaining divergence.

The resulting $X$ has the required entries, is zero on $W\times(W\cup U)$ and vanishes on all edges of the 21 triangles meeting $W$. This supplies $3(|O|-1)$ independent simultaneous readings. With the first two columns zero it gives 59 of the 79 coordinates at $u$ and 58 at $c$ before the last edge conditions.

### The exact remaining calculation inside $U$

Write $\rho$ for reading the three columns, $\rho_0$ for the part on $W\cup U$, and $\mathcal A$ for the 243-dimensional admissible readings. The kernel of $\rho_0$ on these readings consists of the $3(|O|-1)$ independent outer coordinates above. Write $H_W$ for the commutators of edge circulations whose **commutators** vanish on the edges of the 21 triangles at $W$. Write $R$ for all triangle rotations.

There is a local description of $\rho_0 H_W$. Generate it by the 21 rotations at $W$ and one column for each edge $ij$ in $U$ with $S_i\cap S_j=\varnothing$. That column adds $l_i$ at site $j$ and $-l_j$ at site $i$ and is zero elsewhere. Indeed any circulation giving zero commutator on a triangle has equal cyclic weights there. Remove those 21 rotations. The remaining circulation is zero on all three stars and their mate edges, so only the indicated edges contribute to $\rho_0$. Conversely an arbitrary skew weighting of these edges can be completed to a circulation by routing the divergence at each $i$ to $O$ and then using a tree in $O$. The transfer lemma allows every choice of outer readings with the right row totals.

For $\rho_0 R$ the same list works with one change. When three of the listed edges form a triangle, replace their three columns by their oriented sum. Indeed a listed edge whose third point is outside $U$ has that point in $O$, and rotating its triangle gives just this column locally. Triangles with fewer than two sites in $U$ and avoiding $W$ give zero locally. In particular at most two local readings per internal triangle are lost on passing from $H_W$ to $R$.

### A bound when the three labels have no common neighbor

Write $`W=\{x,y,u\}`$. Let $f_a$ count the edges between shared sites in the matching at $a$ and put $f=\sum_a f_a$. Let $t$ count triangles contained in $U$ avoiding all mate edges. Such a triangle uses one private site of each label, since its labels are pairwise disjoint.

There are $14+f$ edges between each pair $P_a,P_b$. To see this, count the twenty contacts of $P_a$ with $N(b)$. Of these $2-f_a$ are mates at shared $ab$ sites. The two $bc$ sites account for $4-f_b-f_c$ more, since each has two contacts with $N(a)$ and its shared contacts there are precisely mates at $b$ or $c$. The remaining contacts are with $P_b$. In all there are $3(14+f)+(12-2f)=54+f$ listed edges. In the 210 triangles avoiding $W$ there are $30\cdot6+6\cdot5=210$ incidences with $U$. Inclusion and exclusion gives
```math
 e_u=54+f-t.
```
Thus the choice $e_u\ge53$ ensures $t\le1+f$.

Here is a lower bound for the third-column readings in $H_W$ with the first two columns zero. In the bipartite graph on $P_u,P_a$ for $a=x,y$ let $C_a$ count cycle components and $I_a$ isolated vertices on the $P_u$ side. At each $i\in P_u$ take weights summing to zero on edges into $P_a$. These produce differences at the neighbors of $i$ in $P_a$ in column $u$ only. The resulting dimension is
```math
 (14+f)-(10-I_a)-C_a=4+f+I_a-C_a .
```
Indeed degrees are at most two, and a relation between the differences is a circulation, one parameter per cycle. There is no four-cycle since the two sites of $P_u$ already share $u$. Thus $C_a\le\lfloor(14+f)/6\rfloor$.

A shared $xy$ site $j$ adjacent to $i\in P_u$ adds an independent reading at $j$ if $i$ also sees a site of each of $P_x,P_y$. Put weight one from $i$ to $j$ and weight minus one to each of those two private sites. If this fails for every such $i$ but some $i$ exists, charge $j$ to an isolate counted in $I_x+I_y$. No $i$ sees both $xy$ sites, since they already share $x,y$. The number of $xy$ sites with no neighbor in $P_u$ is at most $\lfloor(f_x+f_y)/2\rfloor$, since both contacts with $N(u)$ must then be shared mates. The outer entries can be adjusted as before, with the first two columns zero. Therefore the third-column dimension in $H_W$ is at least
```math
 59+10+2f-\lfloor f/2\rfloor-2\lfloor(14+f)/6\rfloor\ \ge\ 65 .
```
This estimate imposes all square signs. It still allows errors on the 210 other triangles.

## Removing edge errors

Let $D_W$ now denote the space of signed mixed matrices with zero diagonal and zero on the edges of the 21 triangles at $W$. For $X\in D_W$ its remaining edge values $\beta$ have zero sum at every vertex by $`L(X)_{ii}=0`$. They also sum to zero on each triangle. Indeed in $`L(X)_{ij}`$ at an edge, the contributions outside its triangle cancel in pairs by the signs on the twelve squares through that edge.

There are exactly 325 independent edge errors. The 210 triangles give $420$ parameters before the vertex equations. On a triangle with edge sum zero, the incident sums at its three vertices can be any centered triple. The remaining graph on 96 vertices is connected, since its minimum degree is at least eight after deleting at most three incident triangles per vertex. The centered component argument used for $O$ applies. Thus the vertex equations cost 95 dimensions.

Every such error occurs. On a cyclically ordered triangle $i,j,k$ take skew weights $a,b,c$ in order. The three commutator entries are $c-b,a-c,b-a$. Choose these differences to give $\beta$ there, taking zero weights on the 21 triangles at $W$. At $i$ the incident sum is $c-a$, the negative of the local divergence. The vertex equations therefore make the skew weights a circulation globally. This gives
```math
 D_W=M+H_W,\qquad M\cap H_W=R .
```
In particular $\dim H_W=325+231=556$ by [independence of rotations](../lean/Conway99/SquareSplit.lean).

To correct an error $\beta$ while keeping the columns fixed, lift it as above to $Y\in H_W$. The class of $\rho Y$ in $\rho H_W/\rho R$ is independent of every lift choice. The error can be removed by a circulation preserving the readings exactly when this class vanishes. For a general correction it suffices and is necessary that the class be represented by a reading from $M$. The distinction is essential.

## A limit on fixing the edges by circulations

For every nonadjacent pair $x,y$, the rank of the two columns on $R$ is at least **108**. Here are the details.

### The second column contributes at least 43

Use just the 140 rotations on triangles missing $N[x]$. Exactly 85 of these triangles also miss $N[y]$ by the [two-neighborhood count](triple_columns.md#a-bound-for-each-pair). Five pass through $y$, since its two common neighbors $p,q$ with $x$ lie in different matched pairs at $y$. Each of the remaining 50 triangles gives a coordinate difference in column $y$ on the 71 sites outside both closed neighborhoods. The graph of differences has maximum degree two since each site has two suppliers in $N(y)$. The graph is simple and has no triangles, since each link already lies in a unique triangle with a supplier. With $h$ cycle components these differences have rank $50-h$.

The five rotations through $y$ are parametrized by opposite label values on their five matched pairs, called axes. Put zero on the two excluded axes. At a site the reading is the sum of its two label values, up to a common sign. Modulo the differences one reads sums on connected components. Let $q_0$ be the dimension of the parameter space on which these sums vanish. Select $q_0$ pivot axes by a nonzero minor of largest absolute determinant in a basis matrix of this space. Each axis value expressed in those pivot coordinates has coefficients of absolute value at most one by the determinant formula. For $q_0=0$ no pivots are needed.

For a pivot axis take the four sites formed by one of its two labels and one of $p,q$ in $N(y)$. Each pair of nonmate labels specifies a unique site by the second common neighbor rule. Over all pivots at most two of these sites are lost to $N[x]$. Indeed none is $x$, and a site adjacent to $x$ and $p$ must be the unique triangle mate on $xp$, and similarly for $q$. At least $4q_0-2$ sites remain. These marked sites have degree at most one, since a link with supplier $p$ or $q$ is excluded.

Each marked site lies on a path of length at least two. An isolated site would have a nonzero pivot reading. In a one-link path the other site shares its pivot label, so the component sum has twice that signed pivot plus at most one other label, which cannot cancel it by the minor bound. A path with both endpoints marked has length at least three. In length two the middle site has the two link labels, giving a component sum of twice each of two distinct signed pivot coordinates. They belong to different axes since mates cannot supply the same site.

Thus the paths cost at least $3/2$ links per marked site, while cycles cost at least four each. We get
```math
 50\ge 4h+\tfrac32(4q_0-2),\qquad h+q_0\le12 .
```
For $q_0=0$ use $4h\le50$, and otherwise use $4(h+q_0)\le53-2q_0$. The total second rank is $50-h+5-q_0\ge43$.

### The first column and the exceptional case

At $x$ use the [pairing cycles](archive/column_cycles.md#one-vertex) on 84 sites. Write $c$ for their number and $r$ for the rank of the signed label sums on the seven axes, one row per cycle counting the link labels. The link differences and the seven rotations through $x$ have combined rank $84-c+r$, since each link label occurs twice in the corresponding component sum. Each cycle has length at least four. Thus $c\le21$ and the rank is at least 63.

If the rank is below 65, all 21 cycles are grids. To justify this implication here we use the [four-cycle restriction](derivations/triangle_columns.md#a-short-cycle-restriction) and the [missing-grid identity](derivations/triangle_columns.md#missing-grids-at-a-root), which do not require a bound on the loss at a triangle.

* For $c=21$ we have $r\le1$. All cycles have length four. Each nongrid cycle uses four distinct axes, so gives a vector of squared length four. The vectors are distinct, since equal signed labels would require two cycles each using four of the same six sites. At most two such vectors lie on a line. Yet any such cycle uses four distinct pairs of axes which cannot be grids, since a grid consumes every site on its pair of axes. This is impossible with at most two missing grids.
* For $c=20$ we have $r=0$. Every cycle is even and every four-cycle is a grid. The four units of excess length over $4c$ leave 18 or 19 grids. The two or three missing pairs of axes would have no degree-one vertex and no odd cycle component by the missing-grid identity, which is impossible.

When all cycles are grids, the 43 second-column directions can be supplemented on the sites in $N(x)$, where all 43 vanish. The vertex $y$ is a site of one grid through $x$. Among its twelve neighbors outside $N[x]$, two are in that grid. The other ten are in ten different grids, by the one-contact property of each grid from outside. This property follows because any two grid points have all common neighbors inside the grid, and the 90 outgoing edges account for all outsiders.

For each of those ten grids, sum the four triangle rotations on its links, orienting them to telescope on column $x$. At $y$ the restriction to $N(x)$ is the difference of the two labels of the unique contact site. Indeed the skew weights at that site on the two link triangles have opposite values toward their labels. The ten label pairs are distinct. Their differences have rank at least four since a simple graph with incidence rank at most three has at most six edges, by summing $\binom{s}{2}$ over components of size $s$. Thus the pair rank is at least $\min(65+43,63+43+4)=108$.

### Consequence at the selected third vertex

Let $R_{xy}$ be the rotations with the first two columns zero. Then $\dim R_{xy}\le123$. Its third column at $u$ has rank at most $123-e_u\le70$. In particular
```math
 \boxed{\quad \dim(B_u/F_u R_{xy})\ge9 .\quad}
```
This bound applies to **any** sequence of edge circulation corrections starting from zero and ending with all edge errors zero, because their sum is one circulation and its commutator belongs to $M\cap H_W=R$. Even allowing $d_u=3$ thus requires at least six independent third-column directions beyond rotations. If $h_c$ consumes part of the allowance, the requirement increases to at least $6+h_c$.

## Nonedge weights meeting the three columns

**Claim on paper.** Suppose $K$ is skew, $K\mathbf1=0$ and $[A,K]\in M$. Allow weights on all edges and on all nonedges meeting an arbitrary independent triple $W$. Then
```math
 [A,K]\in R .
```
Thus the preceding 70-dimensional ceiling still applies even with these additional weights. This argument allows the edge corrections to use every triangle of the graph. The [compression at three columns](triple_support.md#compression) concerns a lift supported entirely on pairs meeting $W$, which would exclude such corrections.

### Eliminate the outer entries

Write $C$ for the nonedge part of $K$. Its edge part has zero divergence because $`[A,K]_{ii}=-2\sum_{j\sim i}K_{ij}=0`$. Thus $C$ is centered as well. The matrix $Y=[A,C]$ has zero diagonal, is mixed, satisfies all square signs and has zero triangle sums by the previous edge argument. Write $q_i=C_{W,i}$ for $i$ outside $W$. It has coordinate sum zero and vanishes on the labels of $i$. Use $l_i=0$ on $O$. Then
```math
 Y_{ij}=l_i^tq_j+l_j^tq_i\qquad (i,j\notin W).
```
In particular $Y_{OO}=0$ and $q_i=0$ for shared sites.

Suppose $q_z\ne0$ for $z\in O$. Put $B=N(z)\cap U$ and $b=|B|\le6$. For a label $a$ with $q_z(a)\ne0$, consider the sites $i\in N(a)$ for which $l_i^tq_z\ne0$. Each is in $B$ or sees a member of $B$. Otherwise $iz$ is a nonedge with both common neighbors in $O$, contradicting the square sign. Two members of $B$ belong to $N(a)$ and each sees one mate there. Every other member sees two sites there. Thus at most
```math
 2+2+2(b-2)=2b\le12
```
sites are accounted for. If all three coordinates of $q_z$ are nonzero then each pair sum is nonzero and at most the one triple site can be lost, giving at least thirteen sites. Therefore the nonzero coordinates are at exactly two labels $a,b'$ with opposite values. Exactly the two sites shared by $a,b'$ are lost at $a$.

Equality follows in the count. In particular every outer site with nonzero $q$ sees six private sites and no shared sites. Further, each site among the twelve at $a$ that lies outside $B$ has exactly one neighbor in $B$, since the count with multiplicity is exact. Take the third label $c$ and choose a site $i$ with labels exactly $a,c$, which exists even when the triple has a common neighbor. It is counted and lies outside $B$. The two common neighbors of $i,z$ are therefore $h\in B$ and $w\in O$. Now
```math
 l_h^t q_w=Y_{hw}=-Y_{iz}=-q_z(a)\ne0 .
```
But $w$ sees the shared site $i$. This contradiction proves $q_z=0$ throughout $O$.

### Eliminate variation at private sites

Fix a cyclic order on $W$. For $i\in P_a$ let $\alpha_i$ be the value of $q_i$ at the successor of $a$. The value at the predecessor is $-\alpha_i$. Thus on $P_a\times P_b$ for distinct labels the entries of $Y$ are $\pm(\alpha_i-\alpha_j)$ with a fixed sign. We now have $Y_{UO}=Y_{OO}=0$.

For fixed $i\in P_a$ a nonzero entry against $j\in P_b$ requires two common neighbors in $U$ on a nonedge, by the square sign and disjointness of labels. On an edge it requires the triangle point in $U$ by the zero triangle sum. There are at most eight two-step walks from $i$ via $U$ into $P_b$. Indeed $i$ has at most five neighbors in $U$, two in $N(b)$ supplying at most one walk each, and the others supply at most two each. Thus for $s$ nonzero entries in the row, of which $d$ are edges,
```math
 2s-d\le8,\qquad d\le2,\qquad s\le5.
```
This holds for columns as well.

If two different values occur at label $a$, each occurs at least $|P_b|-5$ times at each other label $b$. Thus there must be ten private sites per label, with the same two values five times each at every label, applying the argument back from $b$ to $a$. Every row against a different private group attains five nonzero entries. Equality forces both contacts of $i$ with $N(b)$ to be in $P_b$ and to have value different from $\alpha_i$. This holds for every ordered pair of labels. All eight walks from $i$ into $P_b$ via $U$ must end at sites with the value opposite to $\alpha_i$. Take any neighbor $k$ of $i$ in $P_c$. It has the opposite value to $\alpha_i$, and both its contacts with $P_b$ have the opposite value to $\alpha_k$. These two walks end at sites of value $\alpha_i$, a contradiction. This argument uses no assumption on the label of a triangle point.

Hence there is one common value $\alpha$ on all private sites. Indeed constancy separately with different constants would violate the bound of five.

### The remaining weight commutes

Let $B_0$ be the skew three-by-three matrix whose column $a$ has value $\alpha$ at its successor and $-\alpha$ at its predecessor. Replace $C$ by the skew matrix $\widehat C$ with blocks
```math
 \widehat C_{WW}=C_{WW},\qquad \widehat C_{WU}=B_0 N,\qquad
 \widehat C_{UW}=N^t B_0 ,
```
all others zero. This changes only edges, because on a shared site the missing coordinate of $B_0 l_i$ is zero. Its commutator still has the square signs. Write $A_{UU}=D$. Since $ND=2J-N$ by the common-neighbor counts, the $U,U$ block of $[A,\widehat C]$ is zero and its $W,U$ block is $(B_0-C_{WW})N$. Reading at $a$ against a private site of any other label gives zero by the opposite diagonal in $U,U$. Thus $C_{WW}=B_0$. Now $NN^t=12I+2J$, $NA_{UO}=2J$ and $B_0\mathbf1=0$ give $[A,\widehat C]=0$ on every block. The matrix $K-\widehat C$ is supported on edges and its commutator vanishes on edges. Its cyclic weights are constant on each triangle, proving the claim.

## A system entirely on the other 96 vertices

The preceding exclusion also gives an elimination procedure for unrestricted lifts. Let $S=U\cup O$ and let $\delta$ be one if the triple has a common neighbor and zero otherwise.

Start with an arbitrary skew weighting $Z$ of the $3909=\binom{96}{2}-(693-42)$ nonedges in $S$. We seek a centered skew nonedge weighting $C$ on all vertices restricting to $Z$ with $Y=[A,C]$ satisfying every square sign. For the columns $q_i=C_{W,i}$ we now need
```math
 q_i|_{S_i}=0,\qquad \mathbf1^t q_i=(Z\mathbf1)_i\qquad (i\in S),
```
where $S_i=\varnothing$ on $O$. At the common neighbor if present this requires $(Z\mathbf1)_i=0$, a single independent condition. At every other site the equations are solvable. The $W,W$ block can always restore centering because the prescribed row sums there have total zero. It has one remaining cyclic parameter.

Perform the following linear tests in order. In each step retain consistency conditions on $Z$ after eliminating the indicated variables.

1. Impose the signs on the 1830 squares contained in $S$. On the triangles in $S$ with at least two sites in $U$, also impose zero edge sum for $Y$. These tests involve no $C_{WW}$. On every other triangle in $S$ the sum already vanishes by evaluating $L(Y)$ at an edge in $O,O$, since every square on that edge lies in $S$.
2. These equations uniquely determine all $q_z$ for $z\in O$. They determine the remaining $q_i$ up to the single common $\alpha$ in the preceding proof. Indeed subtract two choices for the same $Z$. The argument eliminating the outer entries used only squares in $S$, and the walk argument used only those squares and triangle sums in $S$. The common change really is allowed since it is the nonedge part of $\widehat C$ with $C_{WW}=B_0$. Fix it by choosing one private coordinate. The number of independent variables eliminated at this step is $2|O|+\sum_a |P_a|-1=149+\delta$.
3. Check the remaining square signs, allowing the last cyclic parameter on $W$. The parameter is unique if these equations are consistent, since changing it alters the sign sum on a square from a label to a private site of another label.

### At most five further conditions without a center and four with one

For step 3 let $\Delta_i(a)$ be the sum of the two diagonal values on the square with diagonal $ai$, taking zero if $a\sim i$. Write $d_{ab}$ for the analogous sum with diagonal $ab$ inside $W$. At any edge $ij$, $L(Y)_{ij}=0$ says the triangle sum plus the sum of sign errors over all squares on the edge is zero.

For $i\in U$ adjacent to $z\in O$ the triangle sum is zero by step 1. The error equation is then $l_i^t\Delta_z=0$. The spanning property at $z$ in the transfer lemma gives $\Delta_z=0$. For an edge $ij$ in $U$ with disjoint label sets, the error equation is
```math
 l_i^t\Delta_j+l_j^t\Delta_i=0 .
```
For each pair $a,b$ choose a site $i$ with exactly those two labels. Compare the equations at $ai$ and at its opposite mate edge $ij$ in the same triangle $aij$. The triangle sums cancel. Among the squares at $ai$ the only one with two vertices in $W$ has diagonal $ab$. None at $ij$ can have two, since $i,j$ are both outside $W$ and adjacent. Thus the $\Delta$ entries already determine all three $d_{ab}$.

### Constancy across private groups

At any edge from $a\in W$ to $i\in N(a)$ let $j$ be the mate of $i$ there. The sums of the errors over squares on $ai$ and $ij$ are equal, since the triangle term is the same. If $i\in P_a$ is private, this gives
```math
 \sum_{k\in U\cap N(i)}\Delta_k(a)=l_j^t\Delta_i .
```
Indeed the only label of $i$ is $a$, and the square errors against $O$ vanish. The term $k=j$ on the left is zero. For each other $k$ use the disjoint-label equation. Each other label occurs twice among the neighbors of $i$, giving
```math
 -2\sum_{b\ne a}\Delta_i(b)+l_j^t\Delta_i=l_j^t\Delta_i .
```
Thus the two available error entries at $i$ are opposite. Fix a cyclic order on $W$ and write $\alpha_i$ for the entry at the successor of $a$. The disjoint-label equation now gives $\alpha_i=\alpha_k$ on every edge between different private groups. Let $G_P$ consist of these edges on the private sites, and let $s$ count its components.

At a site $j$ with labels exactly $a,b$ put $\eta_j=\Delta_j(c)$ for the third label. If $j$ has a neighbor in $P_c$ then $\eta_j=0$ by the same disjoint-label equation. Otherwise both contacts with $N(c)$ are shared mates. In fact
```math
 d_{ab}=\eta_j
```
in both situations. To see this, write $m_a,m_b$ for the mates of $j$ in $N(a),N(b)$. Comparing $aj$ with $jm_a$ as above gives
```math
 d_{ab}+\Delta_{m_b}(a)+\sum_{k\in P_c\cap N(j)}\Delta_k(a)
 =\Delta_{m_a}(b)+[c\in S_{m_a}]\eta_j.
```
Add the equation interchanging $a,b$. The private sums cancel, and $2d_{ab}$ is the number of shared mates times $\eta_j$. This proves the assertion.

If there is no center, a nonzero $d_{ab}$ requires all four mates of the two $ab$ sites to be shared, hence $f_a=f_b=2$ and $f\ge4$. With a center, define $f_a$ as before by counting shared mate edges at $a$. The center has only private mates since two shared labels exclude adjacency. The other three shared sites cannot form a triangle since each edge already has its label as common neighbor. Thus $f\le2$. At most one $d_{ab}$ can survive since it needs $f_a=f_b=1$. At the center $o$ compare each edge $ao$ with its opposite mate edge. At the latter the error sum is zero by cancellation at the private mate. Summing the three equalities gives $`2\sum_{\{a,b\}}d_{ab}=0`$, since each private mate again contributes opposite values. Hence all three vanish.

### Bounding the number of components without listing configurations

Every site in $P_a$ has two contacts with each other label. At most one neighbor can have labels $bc$, since two such neighbors already share $b,c$. Such a neighbor uses one contact of each kind. Any other shared neighbor has to be the mate at $a$. Even if that mate is the triple site, there is at least one private contact of another label, since a triple site and a $bc$ site cannot both see $i$. Thus $G_P$ has minimum degree one and maximum degree four.

For a component of size $n$ and $m'$ edges set $D=4n-2m'$. This is a nonnegative even number. Write $b$ for the number of additional mate edges within the component's vertex set. We have
```math
 D\ge n+2b-n^2/15 .
```
Indeed $3I-A+J/9$ is positive semidefinite, by the three adjacency eigenvalues. On the component indicator plus $n/15$ times the indicator of $W$, its quadratic form is $D-n-2b+n^2/15$ since every private site sees exactly one label.

These inequalities imply
```math
 n\ge2+\tfrac{13}{6}(6-D).
```
For $D\ge6$ use $n\ge2$. For $D=0$ use $n\ge15$. For $D=2$ the quadratic inequality forces $n\ge13$ or $n\le2$, and a component of size two has deficit six. For $D=4$ we have $n\ge8$. Indeed a two-group component has at most $n$ edges and two sites give at most one. On three groups, each pair graph has maximum degree two and cycle length at least six. Up to six sites all three pair graphs are forests, giving at most $2n-3$ edges. With seven sites, a cycle requires three sites on each of two sides, leaving only one on the third side. The cycle sides then supply at most six edges and the remaining site at most four, still fewer than $2n-2$.

In the uncentered case there are 30 sites and $3(14+f)$ edges. With a center there are 33 sites and $3(18+f)$ edges. For the latter count, among the 22 contacts of $P_a$ with $N(b)$, $2-f_a$ are mates at the center or the $ab$ site, and $2-f_b-f_c$ go to the $bc$ site. Summing the component inequality gives
```math
 15s\le108-13f\quad\text{without a center},\qquad
 15s\le85-13f\quad\text{with a center}.
```
The second bound gives $s\le5$. For the first we can exclude $s=7$. This would require $f=0$. A zero-deficit component then has $15\le n\le18$ since the other six components have at least two sites each. Its sites have no shared mates. Exactly twelve private sites in the whole graph have shared mates, so at most $18-n$ mates can lie outside this component. Thus $b\ge n-9$, contradicting $0\ge n+2b-n^2/15$ on this interval. In the absence of zero deficit we can replace $13/6$ in the component inequality by $11/4$, using the same bounds for $D=2,4$. For seven components with $\sum D=36$ this gives $30\ge14+(11/4)\cdot6$, impossible. Hence $s\le6$.

The error space is determined by the $s$ constants and the three $d_{ab}$. The latter vanish except possibly without a center and $f\ge4$, when $s\le3$ anyway. The last cyclic parameter changes all private constants by a common nonzero amount. Eliminating it leaves at most five independent consistency conditions without a center and four with one. In particular a connected $G_P$ suffices for automatic consistency at this stage whenever the pair errors vanish.


### Recovering the actual columns

If the signs hold, $Y$ has zero triangle and vertex sums on its edges. Lift its edge entries triangle by triangle to an edge circulation $B$ as in [removing edge errors](#removing-edge-errors). Then $Y-[A,B]\in M$ and all choices give one class modulo $R$. Conversely for $X\in M$ take $K=[A,X]/49$. The two nonconstant eigenvalues differ by seven, so $[A,K]=X$. Its nonedge part is centered and passes all the tests. This proves surjectivity onto $M/R$.

The freedom in $Z$ giving the zero class is exactly the restriction to internal nonedges of centered skew matrices commuting with $A$. In one direction subtract the edge lift and a rotation. In the other direction start with the commuting matrix, whose edge part is centered by its zero commutator diagonal. The full commuting space has dimension $\binom{54}{2}+\binom{44}{2}=2377$. Its restriction kernel has dimension one. In fact the nonedge exclusion gives $\widehat C$ above and the remaining skew edge weight commutes, so vanishes by [skew commutant rigidity](../lean/Conway99/SkewCommutant.lean). Conversely every cyclic $B_0$ gives such a commuting matrix.

Thus one may take the quotient before testing, leaving
```math
 3909-\delta-(2377-1)=1533-\delta
```
variables. This is a system for the classes modulo rotations. It uses no unknown edge weights. The last five or four conditions bound only the cost of restoring the signs at $W$ **after** the exterior consistency conditions. They do not bound $d_u$ or $h_c$.

## Which boundary errors really occur?

There is an exact dual description independent of the dimension count for $m$. Let $\Sigma C$ be the vector of the 2079 sign sums of $[A,C]$ as $C$ ranges over centered skew nonedge weights. For a square vector $v$, let $D_v$ put its value on both diagonals, symmetrically, and vanish on edges and the diagonal. Denote by $P(B)$ the square perimeters of a symmetric edge weighting $B$.

**Image test.** A vector $v$ belongs to $\mathop{\mathrm{im}}\Sigma$ precisely if

* its total sum is zero,
* on each triangle, the sums of $v$ over squares on each of its three edges are equal,
* $D_v$ is orthogonal to the [period space](../lean/Conway99/BalancedPeriods.lean).

To prove the test, a vector $q$ annihilates $\Sigma$ exactly when $[A,D_q]$ restricted to nonedges is a gradient. Indeed moving the commutator across the matrix pairing gives a factor of two times the square pairing, and the annihilator of zero divergence on the nonedges is the transpose of divergence. On edges the commutator vanishes identically since the squares through the edge match the terms of the two sums.

For any symmetric edge weight $B$ of sum zero on each triangle, put $r=B\mathbf1$. Then
```math
 L(B)=D_{P(B)}+2\mathop{\mathrm{diag}}(r),\qquad
 [A,L(B)]=2[J,B].
```
In particular $[A,D_{P(B)}]_{ij}=2(r_j-r_i)$ on nonedges. Every centered $r$ occurs since the incident sums of the three weights on a triangle realize all centered triples and the graph is connected. Thus subtracting an appropriate $P(B)$ removes the entire gradient. What remains commutes with $A$, since the edge commutators were zero already. Conversely both types of weights annihilate $\Sigma$.

The commuting equal-diagonal space splits orthogonally into the constant, the shifts of thin edges, and the periods by their definitions. The shifts are already among the $P(B)$, while annihilating all $P(B)$ with triangle sums zero is precisely equality of the three square sums on each triangle. This proves the image test in both directions.

Let $\mathcal B_W$ be the square vectors supported on squares meeting $W$, with total zero and the three equal sums on each triangle, requiring also that the common sum be zero on every triangle in $S$. The image test identifies the errors in steps 1 and 2 exactly with
```math
 \{v\in\mathcal B_W:D_v\perp\mathrm{periodSpace}\}.
```
Indeed $L([A,C])=0$ at an edge identifies the triangle sum with the negative of the sum of errors on that edge. The explicit cyclic choice supported on $W,W$ gives one line in this space. If $b_W$ denotes the dimension after quotienting by this line and $T_W$ denotes the solutions of steps 1 and 2 after quotienting the internal weights by the restrictions of commuting skew matrices, we obtain
```math
 \dim T_W=m-231+b_W,\qquad
 0\le b_W\le
 \begin{cases}
 5 & \text{without a center},\\
 4 & \text{with a center}.
 \end{cases}
```
In particular the bounds on $b_W$ concern the final sign check only. No independence of the exterior equations has been assumed.

## Two exterior tests for the actual crossing

Here are separate ways to express the two costs without an edge correction unknown. Keep the same pair $x,y$ and the two choices $c,u$ in the [original count](triple_columns.md#choosing-the-columns).

**Extension at $`u`$.** Take centered symmetric matrices $D$ commuting with $A$ and having equal values on opposite diagonals of every square avoiding $`W=\{x,y,u\}`$. No edge or diagonal zeros are required. On the 82 available sites $z$ of the third column, write $i,j$ for the common neighbors of $u,z$ and put
```math
 \omega_D(z)=D_{uz}-D_{ij}.
```
Restrict these vectors to functionals on $B_u$ by quotienting out the three vectors $\mathbf1,1_{N(x)},1_{N(y)}$ on those sites. The dimension of their span in that quotient is **exactly $`d_u`$**.

Indeed $\langle D,X\rangle=0$ on $M$ by the two eigenblocks. For $X$ vanishing on columns $x,y$, the only possible contributions are twice the pairing of $\omega_D$ with column $u$. Conversely, extend any functional on $B_u$ annihilating the attainable third columns to a symmetric matrix supported on column and row $u$. On $M$ it factors through the first two columns since it annihilates their joint kernel. Subtract a representative on those two columns to annihilate all of $M$. The first two columns use no squares through the 82 available pairs, since $x,y$ are nonadjacent to $u$ and neither equals the available site.

The orthogonal complement of $M$ is the sum of the orthogonal complements of the signed square space and of the mixed space. The former term has equal entries on the diagonals of every square. The latter is $L(H)$ for a symmetric $H$, by self-adjointness. Replace $H$ by $H-\mathop{\mathrm{diag}}(H\mathbf1)$. This changes $L(H)$ only on the diagonal and edges. The new $H$ is centered, so $D=L(H)$ is centered and commutes with $A$ by $[A,L(H)]=[A^2+A,H]=0$. It has precisely the desired square differences up to the factor of two from symmetric entries. This proves equality.

**Uniqueness at $`c`$.** Use the system on $S$ with $`W=\{x,y,c\}`$. In $T_W$ take the kernel of the last sign test and read the columns of the recovered $X$ modulo $\rho R$. Let $j_c$ be the nullity of that reading on this kernel. Let $a_c$ be the dimension of all rotations vanishing at $W$ minus $e_c$. Then
```math
 h_c=j_c+a_c .
```
Indeed the class with zero reading modulo $\rho R$ has a representative with the three columns zero by subtracting a rotation. Two such representatives in the same class differ by a rotation with all three columns zero. Exactly the exterior rotations have already been subtracted in the definition of $h_c$.

**What is missing.** The required estimate is
```math
 a_c+j_c+\dim\mathop{\mathrm{span}}\{\omega_D|_{B_u}\}\le3.
```
The four-condition estimate controls the consistency of the last sign equations at $c$, not the nullity $j_c$ after imposing them. At $u$ there is no estimate of the required strength on the commuting differences. The pair rank above and the [checked lower bound](../lean/Conway99/EdgeNine.lean) do guarantee at least two classes outside rotations with the first two columns zero, since
```math
 (289-164)-(231-108)=2 .
```
Their third readings need not be independent modulo rotations. Even the optimistic case $h_c=0$ requires at least six independent readings beyond rotations at $u$. The local nonedge exclusion shows why the internal nonedge variables cannot all be omitted. This leaves the crossing and the unrestricted existence question open.
