# Outer support

[Index and notation](../square_interval.md) · [Current bounds](../../PROOF.md#current-bounds) · [Previous](square_columns.md) · [Next](fringe_equations.md)

Paper calculations from 30 December 2026. Equation labels refer to the full sequence. Check the linked Lean statements for formal coverage.

## The full neighborhood of a triangle

There is a second, exact calculation at a triangle. It separates the loss in prescribing local data from the solutions undetected by those data. In particular it describes the latter using a skew matrix on the sixty outside vertices. It works also when the cubic graph on the wings is disconnected.

Let $T$ be any triangle, $U=\bigcup_{a\in T}U_a$, $W=T\cup U$, $O=V(G)\setminus W$. Put $c$ equal to the number of connected components on $U$ and $j=p_T$ equal to the number of prism mates. Write
```math
 J_T=\{X\in M:X_{WW}=0\},\qquad
 d_T=540-\mathop{\mathrm{rank}}(X\mapsto X_{WW}\text{ on } M).
```
Here $J_T$ denotes a space, independently of any grid indicator used elsewhere.

The $540$ is $213+3\cdot109$. The three columns at $T$ determine each principal wing block by the square sign. When the three columns vanish, the three wing indicators are killed by $X$, since $XA=-(A+I)X$. Each remaining cross block of size $12\times12$ vanishes on a perfect matching and has all row and column sums zero. That leaves $132-23=109$ dimensions, as in the [two-wing calculation](../archive/edge_windows.md). The single dependency among the sums follows from connectedness of the bipartite graph off the matching.

There are exactly $32-j$ triangles contained in $O$. In fact the $36-3j$ cross edges of wings not in an internal triangle have their triangle vertex in $O$. A point $o\in O$ sees two points in each wing and eight in $O$. If $d_o$ of the local pairs at $o$ lie in $U$, then $1+d_o$ lie in $O$. Sum over $O$ and divide by three. Each triangle inside $O$ gives a rotation in $J_T$, so define
```math
 e_T=\dim J_T-(32-j)\ge0 .
```
Thus for **every** $T$,
```math
 \boxed{m=572-j+e_T-d_T,\qquad
 450\le m\le550\quad\Longleftrightarrow\quad
 22-j\le d_T-e_T\le122-j.}
```
In particular even if the exterior rotations accounted for the entire invisible space, they would give no ceiling below $572-j$ without a lower estimate on $d_T$. We next give a smaller system for $e_T$.

### Lifting an invisible matrix

On $U$ use the space $L$ of functions of sum zero on each wing and on $O$ the space $D_0$ of functions of sum zero. Extend both by zero elsewhere. Their direct sum is $E_T\oplus F_T$ in the notation above. Indeed a centered vector vanishing on $T$ has both projections vanishing on $T$ precisely when it sums to zero on each wing. Put
```math
 H=\{a\in L:Aa=3a\},\qquad E^o=E\cap D_0,\quad F^o=F\cap D_0.
```
Write $G_0$ for the space of $ab^t+ba^t$ and their sums with $a\in H,b\in F^o$. Then
```math
 \dim H=c-1,\qquad \dim E^o=18,\qquad\dim F^o=7+c.
```
The last two are the [outer dimensions](../archive/outer_modes.md). For the first, the cubic graph has eigenvalue three precisely on functions constant on components, by summing squared differences along its edges. Each component has equal sizes in the three wings by the matchings. A centered such vector has adjacency quotient three on the entire graph and thus belongs to $E$. There is no vector in $F\cap L$ since the cubic graph has least eigenvalue at least $-3$.

**Lemma.** The space of all symmetric mixed $X$ with $Xe_a=0$ on $T$ and $X_{UU}=0$, before imposing any other support or square conditions, consists precisely of
```math
 X=[A,K]+G,\qquad K^t=-K,\qquad
 K\text{ supported on }O\times O,\quad K\mathbf1=0,\qquad G\in G_0 .
```
The kernel in $(K,G)$ has dimension $\gamma=153+\binom{7+c}{2}$.

**Proof.** Each term on the right is mixed since $A^2+A=12I+2J$, and has the asserted zeros. The allowed $K$ form $\Lambda^2D_0$. Those commuting with $A$ split as $\Lambda^2 E^o\oplus\Lambda^2 F^o$, because their images lie in $D_0$ and are invariant under $A$. This gives $\gamma$. Also $[A,K]$ kills $H$ and a member of $G_0$ killing $H$ is zero, so the two images are disjoint.

To check surjectivity, first take all mixed forms killing $T$, a rectangle of size $51\times41$. Their restrictions to $L$ give exactly all symmetric forms on $L$ vanishing on $H\times H$. Indeed $P_E:L\to E_T$ is injective and $P_F:L\to F_T$ has kernel $H$. On a basis of $L$ starting with $H$ one can prescribe all entries of the unsymmetrized pairing outside the rows corresponding to $H$, then symmetrize. Thus imposing $X_{UU}=0$ costs $\binom{34}2-\binom c2$ conditions. Here the wing sums vanish, so restriction to $L$ tests the whole principal block. The remaining dimension is
```math
 51\cdot41-\binom{34}2+\binom c2
 =1530+\binom c2
 =\binom{59}2-\gamma+(c-1)(7+c).
```
This is precisely the dimension of the proposed image. $\square$

### Eliminating all outside edges

Use only skew $Z$ supported on **nonedges inside $`O`$**, with $Z\mathbf1=0$, and $G\in G_0$. Put $Y=[A,Z]+G$. On this domain let $\mathcal L_T$ give the left-hand sides of the following equations.

1. For every square $iujv$ require $Y_{ij}+Y_{uv}=0$.
2. On each triangle inside $O$, require the sum of its three edge entries to be zero.
3. On each triangle $uab$ with $u\in U$, $a,b\in O$, require $Y_{ab}=0$ and $Y_{ua}+Y_{ub}=0$.
4. On each triangle $uva$ with $u,v\in U$, $a\in O$, require $Y_{ua}=Y_{va}=0$.

Then
```math
 \boxed{e_T=1290+\binom c2-\mathop{\mathrm{rank}}\mathcal L_T .}
```

**Proof.** Split the skew matrix of the lemma as $K=Z+B$, where $B$ is its part on edges of $O$. The zero diagonal of $X$ forces $B\mathbf1=0$, hence $Z\mathbf1=0$. On a triangle with cyclic edge weights $b_1,b_2,b_3$, the edge entries of $[A,B]$ are $b_3-b_2,b_1-b_3,b_2-b_1$. With all three weights available, the image is the sum-zero plane and one constant is free. With just one available, the corresponding output vanishes and the other two outputs are opposite. With none available all three entries must vanish. These are precisely conditions 2 to 4, since the $W$ block already vanishes. The edge weights cancel in the square equation.

Conversely choose $B$ by these rules. There are exactly $32-j$ free parameters. Its row sums automatically vanish. Indeed for any skew matrix $K=Z+B$,
```math
 \sum_{h\sim i}[A,K]_{ih}=-(B\mathbf1)_i-2(Z\mathbf1)_i .
```
The first half of the commutator sums to zero by skew symmetry on $N(i)$, and the second counts common neighbors. Also $\sum_{h\sim i}G_{ih}=0$ since $G$ is mixed with zero diagonal. Thus $X$ zero on edges gives the row sums and then its diagonal vanishes. This proves that the preimage of $J_T$ has dimension $\dim\ker\mathcal L_T+32-j$. Subtract $\gamma$ from the lemma.

Finally there are $\binom{60}2-240=1530$ unordered nonedges inside $O$, and their graph is connected since its minimum degree is 51. Thus the centered skew weights on them have dimension $1530-59$. The formula follows from
```math
 1530-59+(c-1)(7+c)-\gamma=1290+\binom c2 .
 \qquad\square
```

The rank comparison still required for the proposed interval is
```math
 1312-j+\binom c2
 \le \mathop{\mathrm{rank}}\mathcal L_T+d_T
 \le1412-j+\binom c2 .
```
This does not assume connected wings or discard the $(c-1)(7+c)$ possible correction terms. It leaves two issues, the independence of the outside equations modulo the explicit kernel and the extension of prescribed neighborhood blocks.

## Matrices supported outside a triangle

Fix a triangle $T$. Keep the notation $W=T\cup U$, $O$ for the sixty points outside $W$ and $c$ for the number of components on its 36 neighbors $U$. Let $M^o$ consist of the elements of $M$ supported on $O\times O$. Let $C^o$ be the analogous space of commuting symmetric matrices with zero diagonal and edges and **equal** entries on opposite diagonals. The following bounds use only support, adjacency quotients and successive restrictions. In particular they address the [outer column question](../archive/outer_modes.md#what-the-36-columns-leave) for the original square matrices.

**Theorem on paper.** With $r=7+c$,
```math
 \boxed{\dim M^o\le3r-5=16+3c,\qquad
        \dim C^o\le3r-4=17+3c .}
```
In particular $\dim M^o\le34$ for every triangle and at most 19 for connected $U$. The existing uniform bound in [OuterGram.lean](../../lean/Conway99/OuterGram.lean) is 45. These bounds concern vanishing of the **entire columns** of $W$. Vanishing only of the principal block on $W$ is a different condition. We first prove two exclusions for a single column. A [six-contact bound](#six-contacts-and-eight-neighbors) and a [choice of order](#choosing-the-columns-in-order) then give the theorem.

### A restriction on the support of a single column

For $i\in O$ let $L_i$ be the set of vertices opposite $i$ in squares entirely inside $O$. Then $|L_i|\le15$. Here is the count, as in the [outer link calculation](../archive/outer_surfaces.md#degrees-at-a-vertex). Put $D_i=N(i)\cap U$, $H_i=N(i)\cap O$. These have sizes six and eight. If $d_i$ pairs of the matching in $N(i)$ lie in $D_i$, then $1+d_i$ pairs lie in $H_i$. The number of nonmate pairs in $H_i$ is $27-d_i$. For $a\in U\setminus D_i$ let $l_a$ count its neighbors in $D_i$. Then $\sum l_a=18-2d_i$ by cubicity, among thirty possible $a$. Each $l_a=0$ gives a different pair in $H_i$ with opposite vertex $a$ outside $O$. Subtract at least $12+2d_i$ such pairs, giving $|L_i|\le15-3d_i$.

**Lemma.** No nonzero $3$-eigenvector is supported on $L_i$.

**Proof.** First we show that a subset $P\subseteq L_i$ of size $n\le7$ induces a graph of spectral radius strictly less than three. For degrees $d_y$ inside $P$, count pairs from $P$ with a common neighbor outside $P$, with multiplicity. There are exactly
```math
 n(n-1)-|E(P)|-\sum_{y\in P}\binom{d_y}2
   =n(n-1)-\frac12\sum_{y\in P} d_y^2 .
```
Each point of $P$ has six neighbors in $U\setminus D_i$ and two in $H_i$. Both sets are outside $P$ and together have 38 points. They contribute at least $8n-38$ pairs, since $s$ contacts give at least $s-1$ pairs. Thus
```math
 \sum_{y\in P}d_y^2\le48 .
```
For $n\le5$ use the nonnegativity of the pair count, and for $n=6,7$ use $2n(n-1)-2(8n-38)\le48$.

Write $B$ for the induced adjacency, $\rho$ for its spectral radius and $\Delta$ for the maximum degree. Suppose $\rho\ge3$. First take $\Delta\le4$ and a nonnegative vector $v$ with $Bv=\rho v$, $\sum v_i=1$. The off-diagonal entries of $B^2+B$ are at most two. Therefore
```math
 (14-d_y)v_y\le 2,\qquad
 \max v_y\le1/5,\qquad
 14\|v\|^2\le2+\tfrac15\sum d_y v_y=2+\rho/5.
```
But $`\rho^2=(\sum d_y v_y)^2\le48\|v\|^2`$, contradicting $14\rho^2>48(2+\rho/5)$ for $\rho\ge3$.

If $\Delta\ge5$, take a vertex of this degree. Its neighbors in $P$ induce a matching with possible isolated points, with adjacency $Q$. Put $B_0=(3I-Q)^{-1}$. Then $0<B_0\le I/2$ in quadratic form order, with row sums $1/2$ at matched points and $1/3$ at isolated ones. For $\Delta=6$ there are no other points. The neighbors cannot all be matched since that would give $\sum d_y^2=60$. Thus $3-\mathbf1^t B_0\mathbf1>0$, proving $3I-B$ positive definite by the Schur complement. For $\Delta=5$, at least one neighbor is isolated. The first diagonal entry of the Schur complement is strictly greater than $1/2$. If an extra point exists it is nonadjacent to the chosen vertex and sees at most two of its neighbors. Its incidence vector $a$ gives second diagonal $3-a^t B_0a\ge2$ and off-diagonal $-\mathbf1^t B_0a$ of absolute value at most one. Again $3I-B$ is positive definite. This completes the spectral-radius argument.

Now a real nonzero $3$-eigenvector is centered, so has both signs. The smaller of its two sign sets inside $L_i$ has at most seven members. Its induced adjacency applied to the absolute values on that set dominates three times those absolute values. This contradicts the preceding argument. Real and imaginary parts suffice for complex vectors. $\square$

### Exclusion at the other eigenvalue

In fact **any** nonzero $-4$-eigenvector supported on $O$ has at least **18** nonzero entries. Thus even a set of seventeen positions cannot support such a vector, independently of the shape of $L_i$.

Take a real vector, since a nonzero real or imaginary part suffices. Normalize the positive and negative magnitudes $f,g$ on the two sign sets $P,Q$ to have sum one each. Let $a=|P|\le b=|Q|$, after negation if necessary. Write $C$ for the incidence across the two signs, $A_P,A_Q$ for their induced adjacencies, and $u=\mathbf1^t A_P f,\ v=\mathbf1^t A_Q g$. Then
```math
 Cg=4f+A_P f,\qquad C^t f=4g+A_Qg.
```
Write $d_i$ for the degree across, so $d_i\le8$. For a label $z\in U$ let $k_z$ be its number of neighbors in $P$ and $t_z$ the sum of their weights. Define
```math
 \delta_P=\sum_{z:k_z>0}(k_z-1)t_z
```
and similarly $\delta_Q$. In $CC^t$ the off-diagonal entries are at most two less the corresponding numbers of common neighbors in $U$. The diagonal term of $\mathbf1^tCC^t f$ is $4+v$. Comparing with $CC^t f\ge16f+4A_P f$ gives
```math
 4u-v+\delta_P\le2a-14,\qquad 4v-u+\delta_Q\le2b-14 .
```
Eliminating $v$ gives the necessary bound
```math
 4\delta_P+\delta_Q\le8a+2b-70. \tag{O11}
```

Here are two estimates for these losses. They apply to either sign set, of size $n$, with the other of size $l$. Denote the weights on the chosen set in decreasing order by $w_i$ and put $s_h=\sum_{i\le h}w_i$.

1. Entrywise comparison in the same inequality gives $(18-d_i)w_i\le2$. Thus $w_i\le1/5$ and
```math
 s_h\le \frac{92h+D(l)}{728},\qquad D(l)=2l(l-1)-2\max(0,6l-36).
```
Indeed $2/(18-d)\le(92+d(d-1))/728$ for integers $0\le d\le8$, by $(d-4)(d-5)(10-d)\ge0$. Also $\sum_i d_i(d_i-1)\le D(l)$ by counting ordered pairs on the other side. Their $6l$ contacts in $U$ already use at least $2(6l-36)$ ordered incidences of common neighbors.
2. For any $\tau>0$ such that every triple of positions has total weight at least $\tau$, let $h$ count the weights at least $\tau$. Then
```math
 \delta\ \ge\ 6\big(1-s_h+(h+n-12)\tau\big). \tag{O12}
```
In fact at a used label with $k$ contacts, of total weight $t$, one has
```math
 (k-1)t\ge\sum_{i\text{ at label}}\min(w_i,\tau)+(k-2)\tau .
```
For $k=1,2$ this is immediate and for $k\ge3$ use $t\ge\tau$. Sum over at most 36 labels, using each weight six times. When only four-element sets are known to have weight at least $\tau$, subtract at most $\max(0,\tau-t)$ for each label with $k=3$. At most $2n$ such labels occur. Ties at $\tau$ can be assigned either way.

Suppose $a+b\le17$. For $a\le6$ the right side of (O11) is at most zero, with equality only at $a=6,b=11$, when $\delta_Q>0$ since $6b>36$.

For $a=7$ take $\tau=w_6$ in (O12) on $P$. The three smallest together weigh at least $w_6$. Thus
```math
 \delta_P\ge6(1-s_5)\ge6(1-592/728)
```
using $D(b)\le132$. This excludes $b\le9$ by (O11). For $b=10$ apply (O12) on $Q$ with $\tau=1/8$ and $D(7)=72$. Any four weights sum to at least $1-624/728>1/8$ and any three to at least $1-716/728=12/728$. Consequently
```math
 \delta_Q\ge6\left(1-\frac{82}{728}-\frac28\right)
           -20\left(\frac18-\frac{12}{728}\right).
```
Here $s_h-h/8\le(h+72)/728\le82/728$. The two estimates give $4\delta_P+\delta_Q>6$, again impossible.

Finally let $a=8$. We need the sharper estimate $s_4\le11/18$ on $P$. Four chosen vertices have at most 19 cross edges in total. Indeed if $m_j$ count their neighbors at points of $Q$, then $\sum_j\binom{m_j}{2}\le12$ and $\binom{m_j}{2}\ge2m_j-3$, with $b\le9$. Two vertices have degrees summing to at most eleven. Use the chord bound
```math
 \frac2{18-d}\le\frac19+\frac{d}{9(18-D)}\qquad(0\le d\le D).
```
If the largest of the four degrees is at most five, this gives $s_4\le4/9+19/117$. For maximum six or seven, separate the largest degree and use the chord for the other three with $D=5$ or $4$, giving $2/12+3/9+13/117$ or $2/11+3/9+12/126$. For maximum eight the other three have degree at most three, giving $1/5+3\cdot2/15$. All four bounds are at most $11/18$.

Take $\tau=w_5$ on $P$. The three smallest weights sum to at least $1-(460+108)/728>1/5$ by $D(b)\le108$. Thus $\delta_P\ge6(1-s_4)\ge7/3$. For $b=8$ negating the vector gives the same estimate on $Q$, contradicting (O11). For $b=9$ take $\tau=1/9$ on $Q$. Any triple has weight at least $1-640/728>1/9$ by $D(8)=88$. If $h\le6$, (O12) gives
```math
 \delta_Q/6\ge1-(92h+88)/728+(h-3)/9\ge1-640/728+1/3>4/9 .
```
For $h\ge7$ the last strict bound follows directly from (O12), since $s_7<1$. Hence $4\delta_P+\delta_Q>12$, the last contradiction. $\square$

### Successive negative projections

Every column $X e_i$ for a member of either space is supported on $L_i$ by the rule for opposite diagonals. The image of $X$ is invariant under $A$ by the mixed or commuting equation, and lies in the centered subspace. For the commuting case $X\mathbf1$ is constant and vanishes on $T$. Thus $P_F X e_i$ belongs to the space $F^o$ of $-4$-eigenvectors supported on $O$, of dimension $r=7+c$ by [the exterior dimension formula](../archive/outer_modes.md#the-two-dimensions). The lemma proves the equivalence
```math
 X e_i=0\iff P_F X e_i=0 .
```
Choose $i_1,\ldots,i_r\in O$ giving a basis of evaluations on $F^o$. Impose the zero columns in this order. A previous zero column forces the corresponding row of $P_F X$ to be zero since $P_F X=XP_E$ in the mixed case and $P_F X=XP_F$ in the commuting case. Moreover $`(P_F X)_{ii}=0`$ always by centering and the original diagonal and edge zeros. At step $j$ the new projected column therefore lies in a subspace of dimension $r-j$. Once the projected matrix vanishes on the selected rows, it vanishes everywhere. This proves the sum bound $`\sum_{j=1}^r(r-j)=\binom r2`$.

For $M^o$ one may stop as soon as $r-2$ rows vanish, since then the mixed block has rank at most two. The [classification](minimum_rank.md#classification-at-rank-two) leaves only individual triangle rotations. A nonzero such rotation has nonzero columns on its three vertices and on every vertex adjacent to one of them. A triangle contained in $O$ has neighbors in $U$. Hence no such rotation belongs to $M^o$. This saves the final unit. The number of components $c$ is at most six, since each component has the same positive even number of points in each wing by the cross matchings and the internal mate edges. $\square$

### Six contacts and eight neighbors

There is a stronger estimate from the *supports* of the columns. For every $i\in O$ let $D_i,H_i,L_i$ be as above. Write $B=A_{UO}$. For $S\subset L_i$ let
```math
 K(S)=\{v\in\mathbb R^O:\mathop{\mathrm{supp}}v\subseteq S,\ Bv=0\}.
```
Every column $v=X e_i$ restricted to $O$ is in $K(L_i)$ for either space. Indeed $AX$ vanishes on the rows in $U$ by the original equation and the zero rows of $X$. Each point $p\in S$ has six contacts $D_p$ in $U$, disjoint from $D_i$, since both common neighbors of $i,p$ are in $O$. Its two neighbors in $H_i$ form a pair $e_p$. The pairs $e_p$ are distinct. A second point with the same pair would give its endpoints a third common neighbor besides $i,p$.

**Column lemma.** With $n=|S|$, the following are upper bounds for $\dim K(S)$.
```math
\begin{array}{c|rrrrrr}
 n&0\text{--}5&6\text{--}9&10\text{--}11&12\text{--}13&14&15\\ \hline
 \dim K(S)&0&1&2&3&4&5
\end{array} \tag{O1}
```

**Step 1.** Each $v\in K(S)$ has zero sum since each column of $B$ has six ones. If $v_p>0$, summing the six equations at $D_p$ gives
```math
 6v_p\le\sum_{v_q<0}|D_p\cap D_q|\,|v_q|
 \le2\sum_{v_q<0}|v_q|=\|v\|_1 .
```
Negation covers the other sign. Thus $`\|v\|_1\ge6\|v\|_\infty`$, and any nonzero vector needs at least six coordinates. At equality, a coordinate of maximum absolute value shares two contacts with every coordinate of opposite sign. Its pair $e_p$ is therefore disjoint from the pairs of all those opposite coordinates.

**Step 2.** Suppose a real plane of such vectors exists on at most nine positions. Choose any unit vector $a$ for the maximum norm on the plane. On its unit polygon there is a $b$ with $`\|a-b\|_\infty=1`$, by continuity from $a$ to $-a$. Since $|s|+|t|+|s-t|=2\max(|s|,|t|,|s-t|)$,
```math
 18\le\|a\|_1+\|b\|_1+\|a-b\|_1\le 2n\le18 .
```
Thus $n=9$, every unit vector has sum norm six, and every position is maximal in at least one of $a,b,a-b$. No coordinate functional is zero on the whole plane. At most three coordinate functionals can be proportional, since a vector vanishing on them still needs six positions.

In the interior of a polygon side the maximal positions form a fixed group of at most three proportional functionals. We show that every such group has size three. Otherwise, as $a$ varies along that side, at least seven remaining positions must be covered by the maxima of $b$ and $a-b$. One of the latter two attains at least four, hence is a vertex of the polygon, since no four functionals are proportional. By interchanging the two and passing to infinitely many choices of $a$, take this vertex $b$ fixed. The line of $a-b$ then meets the polygon boundary infinitely often, so it contains a side parallel to the original one. At an interior point of this parallel side the maximal group is the original group, by central symmetry. This forces at least seven maxima on $b$ alone, contrary to $`\|b\|_1=6`$.

There must be at least three opposite pairs of sides. For a parallelogram choose coordinates along its two defining functionals, giving maximum norm $\max(|s|,|t|)$. At $(1,0)$ the sum of absolute coordinate functionals has a corner in the $t$ direction, since some functionals are $\pm t$ and each summand is convex. This contradicts equality with six times the maximum norm. Thus there are three groups of three positions, since the groups for distinct pairs of sides are disjoint.

Within each group the coordinate functionals agree up to signs. Choose representatives $a_1,a_2,a_3$. Killing one group leaves six positions of equal absolute value. Applying this with each group in turn shows, after choices of signs, that $a_1+a_2+a_3=0$. Indeed the two coefficients expressing $a_3$ in terms of $a_1,a_2$ both have absolute value one. Write each actual functional as $\epsilon_p a_j$ in its group. The zero sum of all nine functionals makes the sum of the three signs the same in each group. Reverse all three representatives together if needed, giving at least two positive signs in each group.

For two positive signs in different groups, kill the third group. The two positions now have opposite nonzero values of maximum absolute value. Their pairs in $H_i$ are disjoint by Step 1. But two distinct pairs in one group already use at least three vertices, so the three groups need at least nine among the eight vertices of $H_i$. This proves the bound through $n=9$.

**Step 3.** We count the distinct contacts in $U$. For $n\ge11$ let $e=|\bigcup_{p\in S}D_p|$ and $d_z=|N(z)\cap S|$. Counting pairs with a common neighbor gives
```math
 n(n-1)=|E(G[S])|+\sum_z\binom{d_z}{2}.
```
The contacts in $U$ contribute at least $18n-6e$, by $\binom d2\ge3d-6$ on the $e$ used labels. The eight in $H_i$ contribute at least $6n-48$ by the same inequality. There remain $51$ possible vertices in $`O\setminus(H_i\cup\{i\})`$, with $6n$ contacts, and these vertices include $S$. On the $51-n$ outside $S$ use $\binom d2\ge d-1$. On $S$ include $|E(G[S])|=\sum_{z\in S} d_z/2$ and use $d^2/2\ge d-1/2$. Consequently
```math
 n(n-1)\ge18n-6e+6n-48+\tfrac{13}2 n-51 .
```
For $n=11,12,13,14,15$ this gives respectively $e\ge22,23,24,25,25$. In each case some used label has degree $d\le3$ since the sum of the degrees is $6n$.

Deleting the $d$ positions of such a label costs at most $d-1$ dimensions by its equation. First, $n=10$ costs at most two by killing one coordinate and applying Step 2. At $n=11$ some used label has degree at most two. Otherwise each of the three wings could use at most $\lfloor 22/3\rfloor=7$ labels, contradicting $e\ge22$. Deletion gives the bound two again. At $n=12$ deletion of one, two or three positions now gives the bound three.

**Step 4.** For $n=13$ suppose the dimension is at least four. A label of degree at most two would give the bound three by deletion, so every used label has degree at least three. At least $4e-78\ge18$ have degree exactly three. Each gives a distinct triple of positions, since two labels share at most two neighbors.

Restrict to a four-dimensional subspace of $K(S)$ and denote the coordinate functionals on it by $w_p$. None is zero by the bound for twelve positions. At most three positions lie in any linear subspace of dimension two of the dual, since killing four there would leave a plane on at most nine positions. At most seven lie in any subspace of dimension three, since killing eight there would leave a nonzero vector on at most five positions. In a triple $xyz$ we have $w_x+w_y+w_z=0$. These vectors span a plane $D$. Otherwise they and any fourth vector would span at most a plane. In particular any two are independent and no other triple shares two of the three.

For this fixed triple, group the ten other positions by the three-dimensional space generated by $D$ and their functional. Each group has size at most four. Each other triple through one of $x,y,z$ joins two positions in one group. In that group draw the resulting edges with color $`a\in\{x,y,z\}`$ according to the point shared. There are no parallel edges and two incident edges cannot have the same color. Along a color $a$ the functional changes by $w\mapsto-w-w_a$. Modulo $D$ it changes to its negative, so there is no odd cycle. On a four-cycle the alternating sum of the four color vectors would be zero. Their only linear relation is a multiple of their sum, and the coefficients of the alternating sum add to zero. Thus both pairs of opposite edges must have the same color multiset, impossible since incident colors differ. Each group is therefore a forest.

There are at least three groups, so at most seven other triples meet $xyz$. Writing $b_p$ for the triple counts at positions and $t$ for the number of triples, we have $b_x+b_y+b_z\le10$ on every triple. Summation gives
```math
 (3t)^2=\left(\sum b_p\right)^2\le13\sum b_p^2\le130t,
```
contrary to $t\ge18$. This gives the bound three at $n=13$. Deletion of a label of degree at most three gives the remaining bounds four at $n=14$ and five at $n=15$. This proves (O1). $\square$

### Choosing the columns in order

At each stage consider the space with the previous columns zero. Call $i$ active if some remaining matrix has nonzero column $i$, and count the positions used in that column by the remaining space. This is the number of squares at $i$ used by the remaining space, since a diagonal belongs to just one square. A used square has all four vertices active. Whenever possible choose an active column using at most thirteen positions. By (O1) this costs at most three dimensions.

There is at most **one** stage at which every active column uses at least fourteen positions and the space is nonzero. Indeed all active $i$ then have $d_i=0$ by $|L_i|\le15-3d_i$. On $O$ use the graph formed by the edges whose triangle has its third vertex in $U$. At each active vertex six edges belong to this graph by the local pairing at $i$. Each such edge is in at least two squares inside $O$, as in the [outer link count](../archive/outer_surfaces.md#degrees-at-a-vertex). The two lists of twelve neighbors off its triangle are matched by squares, and each list contains seven vertices of $O$. At most one square at $i$ is unused, so the other endpoint of each of the six edges is active.

Thus the active set consists of whole six-regular components of this fixed graph. Each component of that kind has size at least 36. Indeed for any subset $S$ of $O$ of size $s$, projecting its indicator onto the constants of $O$ and using the upper adjacency bound three on the centered part gives
```math
 2|E(G[S])|\le 8s^2/60+3(s-s^2/60)=3s+s^2/12 .
```
Here $G[O]$ is eight-regular. There is room for at most one such component. Killing any one of its columns prevents its return. The exceptional stage costs at most five dimensions.

Each chosen column increases by one the rank of the evaluations on $F^o$. Otherwise the vanishing of previous rows of $P_F X$ would force the same row at the chosen vertex $i$. In the commuting case $P_F X$ is symmetric, so the exclusion at $3$ would give $Xe_i=0$. In the mixed case the row gives $X P_F e_i=0$, so $P_E X e_i=0$ and the exclusion at $-4$ gives $X e_i=0$. Both contradict activity. The cost at stage $j$ is still at most $r-j$ by the diagonal condition on $P_F X$.

In the mixed case stop after at most $r-2$ choices by [rank two](minimum_rank.md#classification-at-rank-two). Thus
```math
 \dim M^o\le 2+\sum_{j=1}^{r-2}\min(3,r-j)=3r-5 .
```
In the commuting case allow one more unit, giving $\dim C^o\le3r-4$. In particular these bounds require no assumption on the number of components. $\square$

Consequently if $m\ge551$, for **every** $T$ the reading on the 36 columns in $U$ has rank at least $535-3c$. Indeed these columns also determine the three columns on $T$ by the square rule. This is at least 517 in general and 532 for connected $U$. To obtain $m\le550$ it would suffice to prove rank at most $534-3c$ for the reading at one triangle. A rank of at least 450 at one triangle would give the lower target. Neither bound on the reading is assumed.
