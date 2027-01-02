# Edge circulations

[Index and notation](../square_interval.md) · [Current bounds](../../PROOF.md#current-bounds) · [Previous](pair_products.md) · [Next](restricted_periods.md)

Paper calculations from 30 December 2026. Equation labels refer to the full sequence. Check the linked Lean statements for formal coverage.

## Removing columns by edge circulations

In this section representatives can have edge entries. This change permits simultaneous zeros at **every** triangle and leads to a different dimension test. We use the [edge extension and skew commutator](../pair_cuts.md#why-the-difference-is-231). Put
```math
 \widetilde M=\{X=X^t:LX=0,\ X_{ii}=0,\ X_{ij}=-X_{uv}\text{ on square diagonals}\},
 \qquad LX=AX+XA+X,
```
```math
 H=\{[A,W]:W^t=-W,\ W\mathbf1=0,\ W\text{ supported on edges}\}.
```
By the [extension calculation](../../lean/Conway99/ResidueSections.lean) and [pair cut rank](../../lean/Conway99/PairCutRank.lean), $\dim\widetilde M=m+364$ and $\dim H=693-98=595$. On an edge of a triangle, $[A,W]$ is the difference of the other two cyclic weights. Thus $H\cap M=R$, and inclusion induces an isomorphism
```math
 M/R\simeq\widetilde M/H.
```
Write $\widetilde Q_S$ for the image in this quotient of the matrices in $\widetilde M$ vanishing on columns $S$, and $\widetilde\lambda_S=m-231-\dim\widetilde Q_S$. These quantities refer to a choice of representative. The canonical representative in the [positive pair cut space](pair_products.md#the-positive-pair-cut-space) need not have the same zero columns.

### Any triangle

**Theorem on paper.** For every triangle $T$,
```math
 \widetilde\lambda_T=0.
```
In fact the edge circulation can be taken to vanish at the three vertices.

**Proof.** Start with $X\in M$. For $i\in T$ write $U_i=N(i)\setminus T$ for its twelve private neighbors. Denote the other sixty vertices by $O$. Take $W$ skew and supported on edges outside $T$, with zero weights on edges inside each $U_i$. To remove the columns by subtracting $[A,W]$ we require
```math
 \sum_{p\in U_i,\ p\sim t} W_{pt}=X_{it}\qquad(i\in T,\ t\notin T).
 \tag{F}
```
The equations on the three vertices themselves are automatic. Between $U_i,U_j$ there is a matching, since each $t\in U_j$ has the common neighbor $j$ with $i$ and needs exactly one more. Prescribe its weights by (F). The two prescriptions on an edge agree by the square sign. For $o\in O$ take weights summing to $X_{io}$ on the two edges from $U_i$ to $o$.

By centering of $X$, the sum of the divergences $(W\mathbf1)_p$ over each wing is zero. At $o$ we may change the two weights from $U_i$ by opposite amounts. This transfers divergence between their endpoints. Two nonmate points in $U_i$ have exactly one common neighbor in $O$ since they already share $i$ and neither another wing nor $U_i$ can supply one. Thus transfers are available on a connected graph, the complete graph on twelve points minus a matching. They can kill the entire divergence in each wing by elimination up a spanning tree. The remaining divergence on $O$ sums to zero. The graph on $O$ is 8-regular and connected. In fact two components of minimum degree four would give a nonzero centered linear combination of their indicators with Rayleigh quotient at least four, impossible since the largest eigenvalue off constants is three. Transfers on edges of $O$ finish the construction without changing (F). $\square$

The proof requires only the square signs, centering and the original zeros on the diagonal and edges. In particular it works for the one-sided space used [below](restricted_periods.md#a-test-for-the-lower-bound-at-the-same-triangle).

### Two triangles through a vertex

Let $S$ consist of a root $x$ and two matched pairs $I,J$ in $N(x)$. Write $\bar a$ for the mate of a leaf $a$. Each vertex outside $S$ is in exactly one of the following sets.

* The sets $P_i$ of points with just one neighbor $i\in S$, each of size ten.
* The four points $`D=\{d_{ab}:a\in I,\ b\in J\}`$ with two neighbors $a,b$ in $S$. We allow either order of the subscripts.
* The forty points $O$ with no neighbors in $S$.

Indeed these are the labels and sites at $x$ with the respective parent sets. Write $U_i=N(i)\setminus S=P_i\cup D_i$, where $D_i$ consists of points of $D$ incident with $i$ and $D_x=\varnothing$. Let $f_i$ indicate an edge between the two points of $D_i$ for a leaf $i$, and put $f=\sum f_i$. Let $j$ count edges between points of $D$ with disjoint subscripts. If $j>0$, then $f=0$. For instance if $d_{ab}\sim d_{\bar a\bar b}$, then the common neighbors of $d_{ab}$ and $\bar a$ are already $a,d_{\bar a\bar b}$. This rules out the edge to $d_{\bar a b}$. Apply the same argument at both ends and with both labels. Put $g=1$ if $f=4$, and $g=0$ otherwise. Three edges of the first kind force the fourth by the [nine-vertex obstruction](triangle_columns.md#a-short-cycle-restriction), applied to this grid with one edge missing.

For $a\in I,\ b\in J$, let $H_{ab}$ be the bipartite graph of the edges between $P_a,P_b$, with all twenty vertices retained. Write $h_{ab}$ for its number of components, $c_{ab}$ for its number of cycles and $l_{ab}$ for its number of paths, counting isolated vertices as paths. Finally let $e$ count the points of $O$ adjacent to all four members of $D$. Then $e\le1$ and $ef=0$ since two members with a common subscript already have a common neighbor in $S$.

**Theorem on paper.** For every such $S$,
```math
 \widetilde\lambda_S\ \le\ 5g+f+j+e+\sum_{a\in I,\ b\in J}(h_{ab}-1)
 \ \le\ 17.
 \tag{G}
```

**Proof.** First change $X\in M$ by rotations until $X_{S,S}=0$. Only the four entries $X_{ab}=-X_{x,d_{ab}}$ are at issue. On the sites at $x$ the rotations give edge differences on the [pairing cycles](triangle_columns.md#pairing-cycles-and-prisms). Restricted to $D$ these differences span all coordinates unless a full cycle lies in $D$, which can only be the four edges counted by $f=4$. Thus at most $g$ conditions on the class suffice. All the choices here and below can be made linearly, by taking a section on the image of each linear map. Bounding the number of additional scalar conditions on any such section bounds the codimension in the quotient.

Again take $W$ supported on edges off $S$, zero on every edge whose endpoints share a neighbor in $S$. The equations are (F) with $i\in S,\ t\notin S$, and there is nothing to check for $t\in U_i$.

1. For the edge $xa$ the matching between $P_x,P_a$ prescribes weights with consistent signs. The equations for $x$ on $D$ are already satisfied because both common neighbors are in $S$. For $a,\bar a$ there is a matching between all twelve points of $U_a,U_{\bar a}$. Again the two prescriptions for each match agree. A match with a common subscript in $D$ has forbidden weight and costs one zero condition. A match between two members of $D$ with disjoint subscripts occurs twice and costs one equality. This accounts for at most $f+j$ conditions. All equations with $t\in D$ are now satisfied, since each missing leaf has its mate at $t$. All permissible weights between $D$ and the private points are now fixed as well. A private leaf label absent from the subscripts is the mate of a subscript, and no member of $P_x$ sees $D$.
2. For $a,b$ in different pairs, the residual demands at $P_b$ for row $a$ and at $P_a$ for row $b$ are the signed incidence equations on $H_{ab}$. Their total sum is zero. Indeed
```math
 \sum_{q\in U_b}X_{a q}+\sum_{p\in U_a} X_{b p}=0
```
by $`(LX)_{ab}=0`$ and $`X_{S,S}=0`$. The assigned weights cancel from this sum by skew symmetry, and the demands on $D$ have been met. A solution exists exactly when the sum is zero on each component, hence costs at most $h_{ab}-1$ further equations.
3. At each $o\in O$ every $i\in S$ has two common neighbors with $o$. A weight from $P_i$ supplies coordinate $i$ alone, and one from $d_{ab}$ supplies $a,b$ with the same sign. The row at $x$ is independent. A dependency on the leaves has zero coefficient at each leaf seeing a private supplier. Each remaining leaf with nonzero coefficient must have both of its double suppliers present, and both opposite coefficients are its negative. This propagates around the four-cycle, giving precisely one dependency if all four double suppliers occur and none otherwise. Hence the cost is at most $e$.

We now correct divergence. Each $d\in D$ has at least eight neighbors in $O$. Besides two in $S$, it has at most two mates in the neighborhoods of its two subscripts and one match for each of the other two leaves. Of the neighbors in $O$ at most $1+1+2$ also see another point of $D$, by common-neighbor counts. Choose one that sees $d$ alone among $D$. At this point change the weight from $d$ freely and compensate from one private point at each subscript. Thus we can set every divergence on $D$ to zero.

The total divergence on each $P_i$ is now zero by summing (F) and using centering. Transfers through $O$ are available between any two points in $P_i$ with a common neighbor there. At $x$ the transfer graph is the complete graph minus mates. At a leaf $i$, a point $p\in P_i$ has at least six neighbors in $O$. It sees $i$, one mate in $U_i$, one point of $P_x$, one match in $U_{\bar i}$ and at most two points for each leaf on the other axis. At most two of the six or more transfers would use $D_i$, since $p$ and each such double point already share $i$. The remaining partners in $P_i$ are distinct. Hence the transfer graph on ten points has minimum degree four. It is connected unless it is two copies of $K_5$.

In the latter case every $p\in P_i$ must share a neighbor in $O$ with each of the two points of $D_i$. Therefore no $p$ is adjacent to either, and the two points of $D_i$ are mates. Each of them sees ten distinct points of $O$, leaving only two neighbors outside $S\cup O$. For $d_{ib}$ one is $d_{i\bar b}$. Its mate in $U_b$ and its match in $U_{\bar i}$ must coincide, hence must be $d_{\bar i b}$. Doing this for both subscripts on the other axis gives at least three edges in $D$ with a common subscript at their ends. This forces $g=1$. At most $4g$ further scalar conditions therefore suffice to make every private divergence zero. The graph on $O$ has minimum degree at least four since each of its vertices has at most $2|S|$ neighbors outside. It is connected as before, so all remaining divergence can be removed.

To evaluate the bound, the graphs $H_{ab}$ have maximum degree two and no four-cycle, since two private points on the same side already share a leaf. Thus $c_{ab}\le3$. With $j_{a\bar b}$ indicating the edge $d_{a\bar b}d_{\bar a b}$,
```math
 l_{ab}=20-|E(H_{ab})|=2-f_a-f_b-j_{a\bar b},\qquad
 \sum_{a,b} l_{ab}=8-2f-2j.
```
Indeed every point of $P_a$ has two neighbors in $U_b$. The point $d_{ab}$ contributes one contact to $P_a$ unless $f_a=1$, and $d_{\bar a b}$ contributes its match unless it is taken by $d_{ab}$ or $d_{a\bar b}$. These two exceptions are indicated by $f_b,j_{a\bar b}$ and cannot occur together. This proves the formula. Thus the first bound of (G) is
```math
 5g+4-f-j+e+\sum_{a,b}c_{ab}\le17
```
using $f=4,e=0$ if $g=1$, and $e\le1$ otherwise. $\square$

### Rotations preserving the central block

**Sharpening of (G).** With the same hypotheses, for every two triangles through one vertex,
```math
 \boxed{\widetilde\lambda_S\le8.}
 \tag{H}
```
In this argument a rotation may change a column outside its five central entries. We only require the rotations to preserve $X_{S,S}=0$ before solving (F).

**The remaining rotations on private points.** Join the two ends of each mate pair lying entirely in $P_a$ or entirely in $P_b$ to the graph $H_{ab}$, and write $d_{ab}'$ for the number of components of the resulting graph. These extra edges encode rotations on triangles containing a leaf and two private points. Call the sum of residual demands in step 2 of (G) on a component of $H_{ab}$ its component sum. Varying the rotation at $a$ on a private pair $p,r$ changes this vector of sums by twice the difference of the component vectors of $p,r$ up to sign.

Indeed set $K_{ap}=1,K_{ar}=-1$ and complete the skew cycle. For each of the two contacts of $p$ in $U_b$, the contribution to the component of $p$ is $-1$. A private contact $q$ gives $`[A,K]_{a q}`$ the contribution $-1$. A double contact can only be $`d_{\bar a b}`$, since $p$ already has mate $r$ in $U_a$. In that case subtracting the assigned weight $[A,K]_{\bar a,p}=1$ gives the same contribution. The signs for $r$ reverse. The rotation has no effect on a pair missing leaf $a$, or on the conditions counted by $g,f,j,e$. For the last assertion when $e=1$, all the suppliers at the affected point for leaf rows belong to $D$.

It follows from incidence rank that for a given $a,b$ the rotations have rank $h_{ab}-d_{ab}'$ on the component sums. Write $r$ for their simultaneous rank. The four pairs are the union of two matchings. Within either matching the variables are disjoint, so
```math
 2r\ \ge\ \sum_{a,b}(h_{ab}-d_{ab}').
 \tag{I}
```

**Components made only of cycles.** Such a component after adding the mate edges contains at least five points of each side. To see this, on side $P_a$ there is at most one point of the cycles without a private mate. If $f_a=0$, the private mate of $d_{ab}$ has lost a contact to $P_b$, hence lies on a path. Only the mate of $d_{a\bar b}$ could be left. If $f_a=1$, every mate is private. A six-cycle has three points on each side and any two on one side share a point on the other. They cannot be mates since they already share the leaf. This excludes size three. At size four all mates are internal by parity. More generally, suppose $k$ points on each side form a union of cycles closed under mates. Together with $a,b$ they induce a set $W$ with $2k+2$ points, $5k$ edges and degrees $k,k,4,\ldots,4$. For each outsider let $s_v=|N(v)\cap W|$. Counting contacts and then pairs of contacts gives
```math
 \sum_{v\notin W}s_v=28+18k,\qquad
 \sum_{v\notin W}\binom{s_v}2
 =2\binom{2k+2}2-5k-2\binom k2-12k=3k^2-10k+2 .
```
Since $\binom{s_v}2\ge s_v-1$, we obtain $3k^2-30k+71\ge0$, excluding $4\le k\le6$. In particular two components made only of cycles are impossible. They would require at least ten vertices on either side, leaving no paths, and an odd side of size five is impossible with all mates private. In the case $l_{ab}=0$ one has $f_a=f_b=1$ by the formula for $l_{ab}$ and the exclusion of simultaneous edge types. Therefore
```math
 d_{ab}'\le l_{ab}+1 .
```

We next prove
```math
 h_{ab}+d_{ab}'\ \le\ 4+l_{ab}+2\epsilon_{ab},
 \tag{J}
```
where $\epsilon_{ab}=1$ only if $l_{ab}=2,\ d_{ab}'=3,\ c_{ab}\ge2$, and is zero otherwise. For $l_{ab}=0$ this follows from $c_{ab}\le3$. For $l_{ab}=1$ the only concern would be three cycles and a separate path. They would use eighteen points and two points respectively, so the path is a single edge. If one side has all mates private, its endpoint joins a cycle by its mate. Otherwise $f_a=f_b=0$ and $j_{a\bar b}=1$. The endpoints are the two private mates of $d_{ab}$. They cannot be adjacent since they belong to different pairs in the neighborhood of that point. For $l_{ab}=2$, three cycles would leave two isolated points, one on each side. They have no private mates since each sees $d_{ab}$, so $d_{ab}'=3$. This proves (J).

**Separate paths.** Suppose $\epsilon_{ab}=1$. Write $d=d_{ab}$, $d'=d_{\bar a b}$, $d''=d_{a\bar b}$. Then $f_a=f_b=j_{a\bar b}=0$. In $P_a$ the two missing contacts with $P_b$ occur at the mate $p_0$ of $d$ and the match $p_1$ of $d'$ into $U_a$. These may coincide. Use $q_0,q_1$ in the same way for $P_b$, with $d''$ replacing $d'$. There are three components after adding mates and only two paths. At most one component consists solely of cycles, so exactly one does, and the paths are in distinct components. At least six points on each side are used by cycles.

We claim that the paths separate $p_0$ from $q_0$. Otherwise one path joins these vertices and has at least two points on each side, since $p_0,q_0$ cannot be adjacent. The second joins $p_1$ to $q_1$, with at most two points per side. Neither path can be joined to another cycle by the mates in this case. Indeed a component made of cycles uses at least five points per side, the two paths use at least three, and a further cycle would require three more. If the second path uses two per side, the two points on each side have a common neighbor on the path and cannot be mates. Yet at most one lacks a private mate on either side, since $p_0,q_0$ are on the first path. If there is one, $p_1$ must be the mate of $d''$ and $q_1$ the mate of $d'$. These two points would have both $d',d''$ as common neighbors, impossible for an edge. This proves the claim.

The component sum for the path containing $p_0$ is unchanged by all private rotations. There is one further variable for each pair with $\epsilon_{ab}=1$. Take the two rotations on $a,d,p_0$ and $b,d,q_0$, oriented to have $K_{ad}=s_{ab}, K_{bd}=-s_{ab}$ and zero entries at $x$. These preserve $X_{S,S}=0$. Their joint map to the indicated path sums for all such pairs is invertible over the rationals. We give the parity check, including the contributions at the ends of the paths.

Let $K$ be a sum of these skew cycles. Write $u_{it}=K_{it}$ for a leaf $i$. At each $d_{ij}$ one has $u_{i,d_{ij}}+u_{j,d_{ij}}=0$. On a path component, group the contributions to its sum from the private weights $u_{ap},u_{bq}$. A private neighbor contributes the negative of that weight through the opposite row. For $p\sim d$ there is also $K_{dp}=u_{ad}=-u_{ap}$ in $`[A,K]_{bp}`$ and the term $`-u_{bd}`$. For $p\sim d'$ subtract the previously allocated weight
```math
 [A,K]_{\bar a,p}=u_{ap}-u_{\bar a,d'}
```
and include $-u_{bd'}$ from row $b$. Thus every private weight contributes $-2$ times itself using both contacts. The remaining contributions from the $P_a$ side are $-u_{bd}$ at $p_0$ and $u_{\bar a,d'}-u_{bd'}$ at $p_1$, with both included in case of coincidence. The latter is even for integer weights. The $P_b$ side is symmetric. Modulo two a component sum therefore changes by $s_{ab}$ times the number of $p_0,q_0$ on it. On the chosen paths this matrix is the identity modulo two. In particular these sums can all be set to zero with no condition on the class. Their formulas need only the prescribed private matches, so one may impose the $f+j$ conditions on the adjusted representative afterwards.

**The nongrid case.** Put $b_0=\sum\epsilon_{ab}$. Using (I), (J), and the $b_0$ additional independent adjustments, the cost of the component sums is at most
```math
 \sum(h_{ab}-1)-r-b_0
 \ \le\ \frac12\sum(h_{ab}+d_{ab}'-2)-b_0
 \ \le\ 8-f-j .
```
If $e=1$ the indicators $\epsilon_{ab}$ cannot involve three cycles, since $d,d'$ already share $b$ and the exterior point, so they cannot have an isolated $p_0=p_1$ as well. Each positive $\epsilon_{ab}$ therefore needs only $1$ in place of $2$ in (J). With $b_0>0$ the last upper bound improves by at least $1/2$, hence by one by integrality. With $b_0=0$ and $e=1$ one may directly remove the exterior condition. Here $f=0$, so choose the two rotations at any $d$ as above. At the exterior point seeing all four double points, the difference between the sums of the two leaf rows on the two axes changes by $-2s_{ab}$. First kill this difference, then impose the $j$ conditions and the component sums using the private rotations. Consequently $f+j$ and any exterior cost included, at most eight conditions suffice when $g=0$.

**The grid case.** Suppose $g=1$. The nine points $S\cup D$ induce a grid and each outsider has precisely one contact with it. Indeed no pair inside needs an additional common neighbor and there are ninety outgoing edges. The starting cost is one on $X_{S,S}$. For the four forbidden matches counted by $f$ only three more conditions are needed. Orient the four-cycle on $D$, putting weight one along it and completing each edge to the skew cycle through its common leaf. The two incident weights at each $d$ from leaves sum to zero. This change preserves $X_{S,S}=0$ and has a nonzero effect on the four conditions. Specifically if $d=d_{ab}$ points to $d'=d_{\bar a b}$, then the entry of $[A,K]$ at $(\bar a,d)$ is
```math
 K_{ad}+K_{d'd}-K_{\bar a,d'}=-3 .
```

Here $h_{ab}=c_{ab}\le3$ and $d_{ab}'=1$. If $\sum h_{ab}\le11$, (I) makes the remaining cost of component sums at most $\lfloor(11-4)/2\rfloor=3$. If all four counts are three, each graph has cycles of lengths $6,6,8$. The two-dimensional space of equations from each pair on the private rotations projects with rank at least one to each of its two leaf variable spaces. Indeed the points of a six-cycle on one side cannot be mates with each other. At least one of the two projections has rank two. Otherwise on either side the three cycle names joined by the mate edges have two components, so the eight-cycle is isolated on both sides. This is the excluded closed case $k=4$. To see that the joint rank is at least five, start with the two pairs in one matching, contributing four. Choose this matching to contain a pair with a rank-two projection at leaf $a$. The crossing pair at its opposite endpoint $b$ projects nontrivially there. The initial matching equations supported on that crossing pair have zero projection to $b$, since having zero projection to $a$ kills the entire initial $ab$ summand. Hence the crossing pair increases rank. Again the cost is at most $8-5=3$.

Finally the possible four costs for disconnected private transfer graphs in (G) reduce to at most one together. For a double point $d_{ab}$, its ten neighbors in $O$ each have one private contact in $P_a$ and one in $P_b$ supplying those leaf coordinates. At each end these ten contacts run bijectively through the private points. Indeed a private point and $d_{ab}$ already share their leaf. Vary the ten weights from $d_{ab}$ with total change zero, compensating at the two private contacts each time. This changes no prescribed row, nor the divergence at $d_{ab}$. On an end with two components of five points the component imbalance varies nontrivially, since five contacts are in each component. Thus each pair gives a space of variations supported on its ends with nonzero projection to each disconnected end. If all ends are disconnected, take the three edges of a spanning tree on the four leaves. Taking one variation per edge with a nonzero value at its child gives three independent changes by elimination from the leaves of the tree. If any end is connected, use it as root of the tree, taking variations only for disconnected children, and the same elimination covers all the required imbalances. This proves the claimed total cost $1+3+3+1=8$ and finishes (H). $\square$

### Consequences for real representatives

As a result, $\dim\widetilde Q_S\ge m-239$ for **every** pair of triangles through one vertex. This is at least 50 unconditionally. The projections of these five vertices into both $E$ and $F$ are independent. Indeed the adjacency matrix on $S$ has eigenvalues $-1,-1,1,(1\pm\sqrt{17})/2$, and the displayed projectors in the [linear algebra section](../square_interval.md#linear-algebra-used-throughout) are positive definite on $S$, using $`\|2J_S/11\|=10/11`$.

If $m\ge551$, each such choice gives at least 312 independent classes. In any linear choice of their representatives with those five columns zero one can force mixed block rank at most **26** over the complex numbers even after twelve further polynomial equations through zero, since
```math
 (49-26)(39-26)+12=311.
```
Over the reals the [parity lemma](triangle_columns.md#when-the-witness-can-be-real) applied to $B^t$ gives the following. Each row allows any linear choice of vanishing representatives for the entire indicated image, followed by the indicated number of arbitrary homogeneous linear conditions.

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
```math
 \{g_u/f_i:u\in S,\ u\sim i\}
```
is negated on passage from $i$ to $v$, including the shared-neighbor case. The symmetric statement holds on $S$, with a common number $l>0$ of neighbors in $R$.

**The two possible degrees.** Write $a_i,b_u$ for the degrees inside $R,S$. At a crossing edge the matching on the remaining twelve neighbors at either end takes internal neighbors to internal neighbors. In fact for a neighbor $v\in R$ of $i$ off the triangle, the preceding square condition puts its match in $S$, and the converse follows in the same way. Hence $a_i=b_u+1$ at type $R$ and $a_i=b_u-1$ at type $S$. Also
```math
 |S|=\sum_{u\sim i,\ u\in S} b_u+\#\{\text{crossing edges of type }R\text{ at }i\}
     =k a_i+\#\{\text{crossing edges of type }S\text{ at }i\}.
```
For the first equality count two-step walks from $i$ through $S$ to $S$. Every vertex of $S$ occurs once except the neighbors on edges of type $R$. Similarly $`|R|=l b_u+\#\{\text{crossing edges of type }R\text{ at }u\}`$. By counting crossing edges, the number
```math
 d=|R|/l=|S|/k
```
lies in both intervals $[a_i,a_i+1],[b_u,b_u+1]$ at a crossing edge. They meet at a single integer. Thus at every crossing edge the internal degrees are $d,d-1$ in the order putting the larger degree on the type of the edge. In particular every vertex has only one type of crossing edge. At a vertex of maximum $|f_i|$ in $R$ the equation $Af=-4f$ forces $a_i\ge4$, so $d\ge4$.

**The size obstruction.** Let $z$ be the fraction of crossing edges of type $R$. By the constant crossing degrees, the average internal degrees are $d-1+z,d-z$. Set $\alpha=d-4+z,\ \beta=d-3-z$. Testing $3I-A+J/9=7P_F$ on the two normalized indicators gives
```math
 \begin{pmatrix}
 dl/9-\alpha & (d/9-1)\sqrt{kl}\\
 (d/9-1)\sqrt{kl}&dk/9-\beta
 \end{pmatrix}\succeq0 .
```
By its determinant and Cauchy's inequality applied to the two summands in each diagonal total $dl/9,dk/9$,
```math
 \left(\frac d9-\left|1-\frac d9\right|\right)\sqrt{kl}
   \ \ge\ \sqrt{\alpha\beta}\ \ge\ \sqrt{(d-4)(d-3)} .
 \tag{K}
```
This excludes $d=4$. For $d\ge5$ both $k$ and $l$ are even. For instance, if any crossing edge has type $S$, then at its $R$ endpoint all $k$ neighbors in $S$ are paired in triangles. Otherwise the induced graph on $R$ is $d$-regular and cannot be bipartite, since alternating signs would give adjacency quotient $-d<-4$. Transport around an odd cycle shows that the multiset of nonzero complex ratios is invariant under negation, so again $k$ is even. Interchanging the roles proves the same for $l$.

Write $t=k+l$. By (K),
```math
 dt\ge\frac{18d\sqrt{(d-4)(d-3)}}{2d-9}>84 .
```
Indeed the square root exceeds $d-18/5$ for $d\ge5$, and $15d^2-194d+630>0$. On a crossing edge the two total degrees within $R\cup S$ add to $2d-1+t\le28$, hence $t/2\le14-d$ by parity. If $t/2\le13-d$, then $dt\le2d(13-d)\le84.5$, impossible for an integer bigger than 84. Therefore $t/2=14-d$.

Count edges out of $R\cup S$. Their number is
```math
 d\big((14-d)t-2kl+l(1-z)+kz\big)
 \ \ge\ d\left(\frac{(k-l)^2}{2}+\frac{t-|k-l|}{2}\right)
 \ \ge\ \frac{dt}{2}.
```
It is at most $14(99-dt)$, giving $dt<96$. As $dt=98-2(d-7)^2$, either $d=5$ or $d\ge9$. At five the left side of (K) is at most $(t/2)/9=1$ but its right side is at least $\sqrt2$. At nine or above the left side is at most $14-d\le5$ and the right side is at least $\sqrt{30}$. This contradiction proves the claim. $\square$
