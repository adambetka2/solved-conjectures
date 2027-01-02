# Independent triple support

## Target and literature check

30 December 2026. Take a graph as in [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) with [Mathlib parameters](../lean/Conway99/MathlibStatement.lean) $(99,14,1,2)$ and no symmetry hypothesis. [Brouwer's table](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html) marks this set undecided. This note studies the [two third-column tests](triple_columns.md). The calculations below are on paper and have not been checked in Lean.

The [Two-Points Condition](https://arxiv.org/pdf/2101.10026#page=4) fails with three independent vertices as boundary. Take the entire complement as the interior subset. Every boundary vertex has fourteen closest interior points. [Universal completability](https://arxiv.org/pdf/1512.04972#page=9) treats symmetric forms on one framework, whereas our unknown is a bilinear form between two different eigenspaces. [Liberation sets](https://arxiv.org/pdf/2302.01670) concern changes of support with spectral or Arnold constraints. The shift in our equation couples the two eigenvalues and the square rule couples two disjoint entries. [Davis's transport ranks](https://itsdavis.com/solved-conjectures/results/conway-99-transport/rank/) concern edge and square incidence. I found no applicable extension or rigidity theorem in these sources. No priority claim is intended.

Internally, [column extension](archive/column_extension.md) gives the admissible row count. The [observation identity](archive/observation_budget.md) accounts for lost classes. [Triangle columns](archive/triangle_columns.md) uses three mutually adjacent vertices. The [shortening argument](derivations/local_systems.md#shortening-on-a-set-of-vertices) handles connected three-vertex sets, and proves injectivity modulo one rotation for compression at a triangle. Here the three vertices are independent.

## Two statements on paper

Let $A$ be adjacency and $M$ the rational symmetric matrices zero on edges and the diagonal, with opposite values on square diagonals and $AX+XA+X=0$. Fix any independent triple $W$. Write $E_W,F_W$ for the eigenspaces at $3,-4$ with the additional condition of vanishing on $W$.

1. If $X\in M$ vanishes on all squares disjoint from $W$, then $X=0$.
2. The bilinear form on $E_W\times F_W$ determines $X\in M$ uniquely.

Neither statement assumes a particular number of common neighbors of the triple. The second uses the same compression as the earlier triangle calculation.

## Geometry

Let $U$ be the neighbors of $W$, and $O$ the remaining vertices outside $W\cup U$. For $i\in U$ let $S_i=N(i)\cap W$. A private neighbor has one label and a shared neighbor has at least two. There are at most six shared neighbors since each pair of labels occurs twice. Each $a\in W$ has at least ten private neighbors.

For each $a$ form a graph on its fourteen neighbors. Join $p,q$ if some $z\in O$ sees both. Each $z$ sees exactly two neighbors of $a$. A given pair has at most one such $z$ since it already has common neighbor $a$. The degree at $i\sim a$ equals $|N(i)\cap O|\ge8$. Indeed $\sum_{a\in W}|N(i)\cap N(a)|=6-|S_i|$, so at most $6-|S_i|$ neighbors are in $U$. The graph is connected and has a triangle since any two vertices have a common neighbor. Call it $J_a$.

## Shortening

Assume the support condition of statement 1. In the order $W,U,O$ write
```math
 A=\begin{pmatrix}0&N&0\\N^t&C&D\\0&D^t&H\end{pmatrix},\qquad
 X=\begin{pmatrix}Q&M_1&R\\M_1^t&F&0\\R^t&0&0\end{pmatrix}.
```
The zero blocks follow because a diagonal meeting $O$ must have its other endpoint in $W$ to be on a square meeting $W$. Also $F_{ij}=0$ if $S_i,S_j$ are disjoint.

The $U,O$ equation is $FD=-N^tR$. For two private neighbors $i,i'$ of $a$, the difference of their rows of $F$ is supported on $N(a)$ and sums to zero on each edge of $J_a$. Connectivity and an odd cycle make the rows identical. Denote the common row by $B_a$. It vanishes on all private sites by symmetry, the zero diagonal and disjointness. Thus $R=-BD$ with $B$ formed from the three rows.

Put $Z=F-N^tB-B^tN$. Only the shared by shared block can be nonzero. Since $ND=2J$ with $J$ the all-ones rectangle,
```math
 ZD=-2 B^t J .
```
Each shared site has a neighbor in $O$ seeing no other shared site. Indeed any two shared sites have a label in common, so they share at most one neighbor in $O$, and there are at most five competitors for at least eight neighbors. Evaluating at these private columns of $D$ shows all shared columns of $Z$ coincide. Thus $Z$ has rank at most one.

Let $\mathcal B$ be the orthogonal complement of $\mathbf1,e_a,Ae_a$ for $a\in W$. It is invariant under $A$ by $A^2+A=12I+2J$, and equals $E_W\oplus F_W$. Its vectors vanish on $W$ and their $U$ parts are in $\ker N$. The restriction of the form $X$ to $\mathcal B$ therefore factors through $Z$, so has rank at most one. But its two same-eigenvalue blocks vanish by the mixed equation, giving even rank. Hence the restriction is zero.

All vectors of $\ker N$ occur as $U$ parts, by adjusting the total on $O$. In particular the shared coordinates can be prescribed arbitrarily by adjusting one private coordinate per label. It follows that $Z=0$, so $B^t\mathbf1=0$ by the displayed equation.

For completeness, take the skew matrix $K$ with $K_{WU}=B$, $K_{UW}=-B^t$ and other blocks zero. Subtract $[A,K]$ from $X$. The $U,U$ and $W,O$ blocks vanish by the formulas for $F,R$. The new $W,U$ block is $P=M_1+BC$. Since
```math
 L([A,K])=2(JK-KJ),\qquad L(Y)=AY+YA+Y,
```
and $K\mathbf1$ vanishes outside $W$, the $U,U$ equation gives $N^tP+P^tN=0$. Consequently $P$ kills $\ker N$ and $P=-K_0N$ for a skew $3\times3$ matrix $K_0$, since $N$ is onto. Set $K_{WW}=K_0$. Now $Y=X-[A,K]$ is supported on $W,W$. The $W,O$ equation forces $K\mathbf1=0$, and the $U,W$ equation gives $N^tY_{WW}=0$. Thus $Y=0$.

The $B$ part of $K$ is supported on edges, so its commutator has opposite values on square diagonals by cancellation around each square. For distinct $a,b\in W$ choose a private neighbor $i$ of $b$. The $K_0$ commutator has entry $`-(K_0)_{ab}`$ at $a,i$ and zero on the opposite diagonal, since neither common neighbor belongs to $W$. Hence $K_0=0$. For an edge $a,i$ with third vertex $j$ the entry of $[A,K]$ is now $`-B_{aj}`$, so all of $B$ vanishes. This proves statement 1.

## Compression

Suppose now only that $X\in M$ and its block on $E_W\times F_W$ vanishes. The entire restriction to $\mathcal B$ is then zero. Outside $W$ put $l_i=1_{S_i}$, with $l_i=0$ on $O$, and $q_i=(1,l_i)$. Thus there exist $b_i=(t_i,v_i)$ such that
```math
 X_{ij}=q_i^t b_j+b_i^t q_j \qquad(i,j\notin W).
```
Indeed the form vanishes on the kernel of the matrix with columns $q_i$. Split off a right inverse and use half the symmetric block there and the full cross block. The diagonal condition gives $t_i=-l_i^tv_i$. Adding a common skew transformation of the $q_i$ to the $b_i$ has no effect on $X$.

For $i$ private to $a$ and $z\in O$ adjacent to $i$, we have $0=X_{iz}=t_i+v_z(a)$. Thus $t_i$ is constant on components of the private vertices of $J_a$. For $n$ such vertices the minimum degree there is at least $n-6$. Disconnection requires two components of size at least $n-5$, hence $n=10$ and two cliques of five. Every private vertex would then be joined in $J_a$ to all four shared vertices of $N(a)$. As mates in $N(a)$ cannot be joined in $J_a$, the mate of a private vertex lies in the opposite five-set.

### Excluding two distinct values

Suppose the two cliques have different values at label $a$. Having four shared vertices there forces the six shared vertices to have labels $ab,ab,ac,ac,bc,bc$ for $`W=\{a,b,c\}`$. A shared vertex $j$ with labels $ab$ sees ten distinct vertices $z\in O$ pairing it in $J_a$ to each of the ten private neighbors of $a$. It has at most ten neighbors in $O$ because it has the two labels and a distinct mate for each. Thus the ten exhaust its neighbors in $O$.

For each of those $z$, let $i$ be its private neighbor at $a$ and $i'$ its other neighbor at $b$ besides $j$. The ten choices of $i'$ are distinct since $j,i'$ already share $b$. At least eight are private to $b$. Indeed the other $ab$ site cannot also share $z$, and at most two sites have labels $bc$. Whenever $i'$ is private, $X_{jz}=0$ gives $t_j=t_i+t_{i'}$. Both values of $t_i$ occur even after two omissions. Thus the private vertices at $b$ also have different values, and likewise at $c$ by using $ac$. All three private graphs therefore split into two cliques of five.

Now each shared site sees ten vertices in $O$, and each such vertex has a private neighbor for each of the two labels of that shared site. No two shared sites can therefore see the same vertex of $O$, since their label sets meet. As $|O|=99-3-30-6=60$, each vertex of $O$ sees exactly one shared site. Also no shared site is adjacent to a private site. Its only two neighbors in $U$ are its mates, and all private sites have private mates at their own label.

Choose $z\in O$ seeing a shared $bc$ site. Its other neighbors in $U$ are private sites, one at $b$, one at $c$, and two at $a$ in the same clique. Each of the private sites at $b,c$ sees at most one private site in the opposite clique at $a$. Indeed it has two neighbors in $N(a)$, and if both lay in that clique, the pair would have common neighbors $a$, the private site and a vertex of $O$ witnessing their edge in $J_a$.

Among the five opposite sites at $a$, discard the mates of the two neighbors of $z$ at $a$ and the at most two sites seeing either of its private neighbors at $b,c$. A remaining site $i$ has no common neighbor with $z$ in $U$ or $W$. Their opposite diagonal lies in $O,O$, where $X$ vanishes by the formula for $q_i$. But $X_{iz}=t_i+v_z(a)$ is the difference of the two distinct clique values. This contradiction proves constancy at every label.

### Finishing the compression argument

By a skew change using the first coordinate of $q_i$, set all private $t_i$ to zero. Then $v_z(a)=0$ whenever $z\in O$ sees a private site at $a$. For each shared $j$ take a neighbor $z\in O$ seeing no other shared site, as in the shortening proof. Every label has a private neighbor at $z$, so $v_z=0$ and $t_j=0$.

For any $z\in O$, the entries of $v_z$ sum to zero on every label set of a neighbor in $U$. Each label occurs twice in this list, and a pair cannot occur together twice since the two sites would also share $z$. A nonzero entry would have to occur twice with another nonzero entry. With only three labels this requires all three pairs separately, and their pair sums force zero. Hence $X_{UO}=0$.

For private $i,j$ of different labels $a,b$, the entries are $v_i(b)+v_j(a)$. A nonzero entry requires two common neighbors in $U$ by the opposite sign rule and $X_{UO}=X_{OO}=0$. There are at most five neighbors of $i$ in $U$. Two belong to $N(b)$ and see at most one vertex each in $N(b)$, and each other neighbor sees at most two. Thus at most four entries in this row between the two private groups can be nonzero. The same holds for columns. Any two rows share a zero position since there are at least ten columns. Hence $v_i(b)$ is constant over the private sites of $a$, and the constants for reversed pairs are negatives. The diagonal gives $v_i(a)=0$. Use a skew change on the last three coordinates to make every private $v_i$ zero.

If $j$ is shared and misses label $a$, its entries against private sites of $a$ are all $v_j(a)$. At most five of these can be nonzero by the same two-path count, so they all vanish. Two shared sites always have intersecting labels. Thus any nonzero entry outside $W$ has endpoints with a common label. Its square meets $W$, since the two common neighbors are unique as a pair. This reduces the problem to statement 1, proving statement 2.

## Extending all the prescribed entries locally

**Claim on paper.** Every admissible prescription on $W$ from the [column law](archive/column_extension.md) extends to a rational symmetric $X$ satisfying $L(X)=0$ on the entire graph and the following local conditions.

* The columns at $W$ are exactly as prescribed.
* For every $a\in W$, the whole block $N(a)\times N(a)$ agrees with the prescribed square signs and zeros.

Thus the solution has the correct values on both diagonals of every square that meets $W$. No claim is made about signs on the remaining squares, or zeros on the remaining edges and diagonal sites.

### First impose the columns

Denote the prescribed columns by $s_a$. Let $P_E,P_F$ project onto the eigenspaces for $3,-4$. Each of the two lists of three vectors $P_E e_a$ and $P_F e_a$ is independent. Indeed their Gram matrices are $(4I-2J/11)/7$ and $(3I+J/9)/7$ respectively, by independence of $W$ and the adjacency equation. Seek a map $T:E\to F$ satisfying
```math
 T P_Ee_a=P_Fs_a,\qquad T^t P_Fe_a=P_Es_a.
```
Since $s_a$ has sum zero, the overlap conditions are
```math
 \langle P_E e_a,s_b\rangle=\langle s_a,P_F e_b\rangle
 \quad\Longleftrightarrow\quad
 (As_b)_a+(As_a)_b+(s_a)_b=0.
```
These are exactly the prescribed pair equations, with the diagonal cases automatic. Extend the two lists to bases and fill the remaining rectangle arbitrarily. This gives a symmetric mixed completion $X_0=T+T^t$ with the required columns. Its possible changes are precisely the mixed forms between $E_W$ and $F_W$.

### What can obstruct the neighborhood blocks?

On each $N(a)^2$ fill in the required entries by putting zeros on edges and the diagonal, and $-(s_a)_z$ at a nonedge with second common neighbor $z$. The fillings agree on overlaps by symmetry of the prescriptions. Let $G$ denote the required change from $X_0$ on these blocks, extended by zero to the rest of $U^2$.

For $i\sim a$ the sum of $G_{ij}$ over $j\sim a$ is zero. Indeed the prescribed signs cancel in $`L(X)_{ai}`$, since the nonmate neighbors of $a$ other than $i$ correspond bijectively to the neighbors of $i$ outside the triangle on $ai$. The same equation already holds for $X_0$. Thus $G$ pairs to zero with every $N^t B+B^t N$ for which $`B_{ai}=0`$ unless $a\sim i$.

By finite-dimensional duality it suffices to check $G$ against symmetric forms $Y$ supported on the union of the three blocks and orthogonal to all allowed changes of $X_0$. We now identify those forms. Regard $Y$ as zero off $U^2$. Its compression to $\mathcal B$ has zero mixed block, hence commutes with the restriction of $A$. Evaluating $[A,Y]$ between a vector of $\mathcal B$ with arbitrary $U$ part $r\in\ker N$ and a vector supported on $O$ with sum zero gives
```math
 r^t Y D w=0\quad (Nr=0,\ \mathbf1^tw=0).
```
Here the arbitrary $U$ part is realized by adjusting the sum on $O$, and the $O,O$ block of the commutator is zero.

Take $r=e_i-e_{i'}$ for two private sites of $a$. Their row difference is supported on $N(a)$ and has constant sum on the endpoints of every edge of $J_a$. Subtracting half that sum gives a function alternating along edges, hence zero. Thus their rows differ by a constant on $N(a)$. Fix one private site $i_a$ per label and set
```math
 B_{aj}=Y_{i_a j}-Y_{i_a i_a}/2\quad(j\sim a),\qquad B_{aj}=0\quad(j\not\sim a).
```
Symmetry and the constant difference show that $Z=Y-N^tB-B^tN$ vanishes on all private rows and columns. The subtracted form also satisfies the displayed bilinear condition since $ND=2J$. The shared entries of $r\in\ker N$ may be assigned arbitrarily. Hence every row of $ZD$ is constant. By the private columns of $D$ used in shortening, $Z$ is a scalar times the all-ones matrix on the shared set $S$.

### The possible extra equation cancels

If this scalar is nonzero, every vertex of $O$ sees exactly one shared site, since one does and the count is constant. When the three labels have a common neighbor there are four shared sites and 59 outer vertices. Four sites cannot supply 59 contacts, as each has at least two neighbors in $W$. Otherwise there are six shared sites and 60 outer vertices. Each shared site has at most ten outer neighbors because of its two labels and its two distinct mates. Equality must hold throughout.

In this last case every shared site has exactly two neighbors in $U$. Both are shared. To see this, fix a shared site of labels $ab$. Its ten outer neighbors pair it with ten distinct neighbors of $a$ in $J_a$. They are private since no outer vertex sees two shared sites. These exhaust all ten private sites of $a$, so its mate in $N(a)$ must be shared. The same holds at $b$.

The set $Q=W\cup S$ now induces a four-regular graph on nine vertices, with every internal edge completed to a triangle inside. At each vertex the eight length-two paths ending at internal nonneighbors force two common neighbors for each of the four such vertices. Hence no external vertex sees two points of $Q$. The 90 outgoing edges give
```math
 A1_Q=3\cdot1_Q+\mathbf1.
```
The mixed form $X_0$ therefore has $1_Q^t X_0 1_Q=0$. Every nonedge within $Q$ lies on a square within $Q$. Each such square meets $W$ since the induced graph on $S$ is two-regular with no triangle, hence a six-cycle. The prescribed entries on $Q^2$ thus sum to zero by the opposite signs and the zero conditions. Their difference from $X_0$ is supported on $S^2$ within $Q^2$, so $1_S^t G1_S=0$. This kills the last possible obstruction and proves the claim.

## Exactly what remains for the crossing

Let $\delta$ indicate a common neighbor of $W$, and $\gamma$ indicate that $W$ lies in an induced three-by-three rook grid. In that case $W$ is a transversal and its six pairwise common neighbors are the other six cells. Conversely the nine-site graph above is such a grid. Its triangles form two per vertex, and the graph joining intersecting triangles is cubic on six vertices with no triangle (three pairwise contacts would give an edge with two common neighbors). A triangle-free cubic graph on six vertices is $K_{3,3}$ since the neighbors of one vertex are independent and require both remaining vertices. Taking its line graph recovers the grid.

After imposing the columns and their neighborhood blocks, the space $K_W$ of homogeneous mixed completions has dimension
```math
 n_W=1827-\delta+\gamma .
```
Indeed the unpinned rectangle has dimension $51\cdot41=2091$. There are $3\cdot105-3\cdot3+\delta=306+\delta$ entries to be specified, counting a symmetric pair once. The $N^tB+B^tN$ relations above give exactly 42 independent relations. They annihilate all allowed changes by the edge equation at $a,i$. Their independence follows by reading the private diagonal entries and then the rows of private sites. The only possible extra relation is $1_S1_S^t$, which can occur only in the grid case by the argument above. In that case it really is a relation since $1_Q^t X1_Q=0$ on homogeneous changes, and it is independent since all its private rows vanish. Subtracting gives the formula.

Let $B_v$ be the 79-dimensional space with the first two columns set to zero in [the third-column argument](triple_columns.md). Choose a linear lift $J_v$ by the local extension result. Define $D_W$ to read the remaining 630 edges and the sums of opposite diagonal entries on the 1830 squares avoiding $W$. Indeed 42 edges meet $W$ and 21 are their opposite triangle sides. Of the 2079 squares, $3\cdot84-3$ meet $W$. Zero diagonal follows from zero edges and $L(X)_{ii}=0$. Thus the remaining equations are exactly
```math
 D_W Z=-D_W J_v b,\qquad Z\in K_W,\quad b\in B_v .
```
For $r_W$ the dimension of $D_W K_W$ and $r_W^+$ the dimension of $D_W(K_W+J_v B_v)$, this gives
```math
 h_v=n_W-e_v-r_W,\qquad d_v=r_W^+-r_W .
```
These are intrinsic to the graph and do not depend on the lift. The allocation $h_c\le1$ requires $r_{W_c}\ge1825-e_c\ge1776$. The allocation $d_u\le2$ requires at least 77 independent combinations of the lifted columns whose remaining defects can be canceled. Neither assertion follows from the local extension theorem. In particular, injectivity after retaining the squares avoiding $W$ does not give uniqueness after deleting them.

There is also a necessary global check. For $d$ the two-column deficiency in [the original note](triple_columns.md), the [period identity](../lean/Conway99/BalancedPeriods.lean) gives
```math
 h_c=55-e_c+p-k+d+d_c.
```
Thus $h_c\le1$ would require $k\ge 5+p+d+d_c$ for $e_c\le49$. Since $k\le9$ and [the grid count](../lean/Conway99/GridPeriods.lean) satisfies $g\le p+1$, this allocation would entail $p\le4$ and $g\le5$. This illustrates why assigning one dimension to the hidden space is a substantial additional hypothesis. The exact equality $h_c+d_u=e_u-e_c+h_u+d_c$ still holds. The count of exterior rotations alone gives no positive margin toward a contradiction.
