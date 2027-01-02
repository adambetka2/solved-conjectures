# Binary tests

[Index and notation](../square_interval.md) · [Current bounds](../../PROOF.md#current-bounds) · [Previous](commuting_pairs.md) · [Next](binary_perimeters.md)

Paper calculations from 30 December 2026. Equation labels refer to the full sequence. Check the linked Lean statements for formal coverage.

## A binary test after removing 22 vertices

Here is a second use of reduction modulo two. It works on the full binary space, with **no centering condition**. We use [`square_rank`](../../lean/Conway99/ParityRank.lean), which is already in Lean. The shortening and rank arguments below are on paper.

Write $Z$ for the symmetric far matrix with a common binary coordinate on both diagonals of each square. Define the matrix $\beta$ on the 2079 squares by
```math
 (\beta Z)_{ij\mid uv}=(AZ+ZA)_{ij}+(AZ+ZA)_{uv}.
```
The choices of orientation in the Lean definition `turning` repeat rows or give zero, so the ranks agree. The matrix $\beta$ is alternating. Indeed its entry on two squares counts modulo two the ways to choose a diagonal in each, sharing one endpoint, with the other endpoints adjacent. In particular it is symmetric. The formal bound gives
```math
 2m+\mathop{\mathrm{rank}}\beta\le1968,\qquad
 \dim\ker\beta\ge 2m+111. \tag{B1}
```
This kernel is larger in scope than the reductions of rational pairs in (W1). A binary vector below need not lift to such a pair.

### Seventy-one equations at a vertex

At **each** root $x$, the 84 rows through $x$ have rank exactly 71. Their support is among the 1008 squares meeting $N[x]$. In fact the two label endpoints of a diagonal belong to $N[x]$, and a change of $x$ to an adjacent vertex also stays there.

To prove the rank, by symmetry use a vector supported on those 84 squares. Its variables $u_{ab}$ on the nonmate pairs of labels occupy $Z_{ab}$ and $Z_{x,p}$ for the site $p=ab$. On a square with the single label $a$ and opposite site $bd$, the output is
```math
 u_{ab}+u_{ad}+u_{bd}.
```
All triples of labels on distinct axes occur. If these triangle sums vanish, then $u_{ab}=t_a+t_b$. Indeed for mates $a,\bar a$ the quantity $u_{ab}+u_{\bar a b}$ is independent of the other label $b$, by the triangle sums and connectedness on the remaining axes. Use this quantity to fill the missing mate edge. Now all triangle sums on the complete graph vanish, and fixing one base label gives the potentials $t$. These cuts have dimension thirteen.

Conversely every such cut is in the kernel. At a square on a matched pair $a,\bar a$, either diagonal gives $t_a+t_{\bar a}$ under $AZ+ZA$. For the squares through $x$ the two values are both $t_a+t_{\bar a}+t_b+t_{\bar b}$. Indeed $u=R^t t$ on sites and $CR^t=2J-R^t(I+P)$, while on the label block the two terms use the mate permutation on the two indices. Exterior squares give zero. This proves the rank assertion.

Let $E_x$ now denote the 1071 exterior **squares** and $\beta_{*,E_x}$ the submatrix retaining all rows and only these columns. By (B1) and the 71 rows just found,
```math
 2m+\mathop{\mathrm{rank}}\beta_{*,E_x}\le1897,\qquad
 \dim\ker\beta_{*,E_x}\ge 2m-826 . \tag{B2}
```
Thus rank at least 796 at **one** root would give $m\le550$. Conversely $m\ge551$ forces at least 276 independent vectors supported entirely on exterior squares at **every** root. Even $m\ge450$ would force at least 74. These are counts of binary vectors independent over $\mathbb F_2$.

### A square and three of its tips

Take **any** square $Q$ and designate **any** one of its sides $e$. Call the third vertex of the triangle on a side its tip. There are at least six choices of a root $x$ seeing the tip on $e$ and seeing none of the other seven vertices of the [completed square](square_columns.md#a-square-and-its-four-triangles), with $x$ itself outside those eight vertices. Indeed start with the twelve neighbors of the designated tip outside its triangle. Each opposite corner excludes at most one since it already shares a common neighbor with the tip inside $Q$. Each consecutive tip excludes at most one for the same reason. The opposite tip excludes at most two, counting that vertex itself if adjacent, since an adjacent pair has only one common neighbor. This leaves at least $12-2-2-2=6$ choices.

At such a root let $P'$ be the four corners and the three other tips, all sites. Set $S=N[x]\cup P'$, of size 22, and let $E(S)$ be the set of squares missing $S$. We have
```math
 |E(S)|\ge795,\qquad
 \boxed{\quad 2m+\mathop{\mathrm{rank}}\beta_{*,E(S)}\le1896.\quad} \tag{B3}
```
In particular, if $m\ge551$ there is a **nonzero** binary $Z$ in $\ker\beta$ supported on any chosen 795 squares of $E(S)$. In matrix terms all columns on the 22 vertices vanish, and $\beta Z=0$ is imposed on **all** squares. Rank 795 on one such restriction would suffice to prove the upper target.

**Square count.** Each site lies in 51 exterior squares by the count in [(W2)](commuting_pairs.md#a-binary-test-on-1071-squares). Each edge of $Q$ except $e$ belongs to a triangle wholly on sites. Together those three triangles and $e$ provide ten edges in $P'$. Each of the nine triangle edges lies on at least eight exterior squares. Of its twelve squares, any meeting a label must use an edge to a parent of one endpoint, and there are at most four such edges. The edge $e$ has a common parent completing its triangle. That parent cannot occur in a square on $e$, so at least ten of the twelve are exterior.

Start with $7\cdot51$ incidences and subtract one per occurrence of a chosen edge in an exterior square. On a square meeting $P'$ in $j>0$ vertices, at most $j-1$ of its sides were used, unless all four sides were chosen. The only such square is $Q$ since using a tip along the ten edges would give a chord. Hence the number of exterior squares touched is at most
```math
 7\cdot51-9\cdot8-10+1=276,
```
proving the first inequality of (B3).

**One more independent row.** The row of $Q$ vanishes on the columns $E(S)$, since each term retains one corner. It is independent of the 71 rows through $x$, because it has a nonzero entry on an exterior square. To see this take opposite corners $p,r$ and the remaining two $q,s$. Of the twelve site neighbors of $r$, avoid $q,s$, the sites sharing a parent with $p$ (at most four by the two common-neighbor rule), and those adjacent to $q$ or $s$ (at most two by the unique triangles on $rq,rs$). This leaves a site $t$. It is nonadjacent to $p$, since $q,s$ are the only common neighbors of $p,r$. The square with diagonal $pt$ is exterior and meets $Q$ just at $p$. Its coefficient in the row of $Q$ is one, from the change $r\to t$. Thus at least 72 independent rows vanish on $E(S)$, giving (B3) by (B1). $\square$

The new rank requirement concerns a restricted matrix. The count proves existence of a nonzero binary vector **if** the upper bound fails. It has not ruled out that vector.

## Binary equations on a triangle

Continue with $\beta$ from [(B1)](#a-binary-test-after-removing-22-vertices). For vertices $D_0$ let $r(D_0)$ denote the rank of the rows belonging to squares that meet $D_0$. By symmetry this is also the rank using those columns. For every edge $xy$ and every triangle $T$,
```math
 \boxed{r(\{x,y\})=131,\qquad 172\le r(T)\le180.} \tag{B4}
```
This bounds the dependencies between different vertex tests before adding equations outside the triangle. It is not a bound for the sum of ranks over different triangles.

### The three wing assignments

Write $`T=\{1,2,3\}`$, $U_i$ for the twelve neighbors of $i$ outside $T$, and $O$ for the sixty other vertices. Each wing is a matching and distinct wings are joined by perfect matchings. A point $p\in O$ sees a nonmatched pair in each wing. Conversely every nonmatched pair $b,c\in U_i$ has a second common neighbor in $O$, since the other wings see only one member of $U_i$ at a time. Denote the point by $p_i(bc)$.

A vector $Z$ supported on squares meeting $T$ has $3\cdot60+3\cdot12=216$ coordinates.
* $u_i(bc)=Z_{bc}=Z_{i,p_i(bc)}$ for nonmatched pairs of $U_i$.
* $\ell_{ij}$ on the matching from $U_i$ to $U_j$. For $a\in U_i$ matched across to $a'\in U_j$ the value is $Z_{a,j}=Z_{i,a'}$.

Each wing has axes given by its internal mates. Define for three letters on distinct axes of $U_i$
```math
 f_i(a,b,c)=u_i(ab)+u_i(ac)+u_i(bc).
```
For each pair $b,c$ consider those letters $a$ for which $f_i(a,b,c)$ can be nonzero in the kernel of $\beta$ with the specified support. There are **at most four** such letters. Indeed, put $p=p_i(bc)$. The value of $AZ+ZA$ at $a,p$ is $f_i(a,b,c)$. The value at the opposite diagonal is zero if both common neighbors of $a,p$ are in $O$, since $Z$ vanishes on $O\times O$ and between $O$ and the wings. No common neighbor can be in $T$ or $U_i$. Each of the two remaining wings contributes at most two possible letters $a$, by matching its two neighbors of $p$ back to $U_i$.

If the squares used are confined to those meeting two vertices $i,j$ of $T$, the bound falls to **two** for the wings $U_i,U_j$. For $f_i$ to contribute, a common neighbor must now lie in $U_j$. Indeed, if the only common neighbor outside $O$ is in the third wing $U_k$, then the opposite diagonal joins $U_k$ to $O$. Here $u_k=0$ and the corresponding entry of $AZ+ZA$ vanishes. The two common neighbors cannot both be in $U_k$, by the matching. The same proof works whenever $u_k=0$.

On four letters from distinct axes the sum of the four face values $f_i$ is zero, by cancellation. If $f_i(a,b,c)=1$, each of the six letters on the other axes must complete at least one of $ab,ac,bc$ to another nonzero triple. With at most two possibilities per pair, only three further letters can occur in total. Thus in the two-vertex case all $f_i$ vanish.

### The common kernel of the three assignments

For every original edge the vector of all squares containing it belongs to $\ker\beta$. This follows from the cut calculation in [(B2)](#seventy-one-equations-at-a-vertex) at either endpoint, taking the potential on just the other endpoint. At $i$ such edge vectors on $iU_i$ can realize all cuts on the twelve letters in $U_i$. They affect no other $u_j$.

If the three $f_i$ vanish, each $u_i$ is a cut, by the same completion of the mate edges as for (B2). Subtract edge vectors to make all $u_i=0$. Now only the three functions $\ell_{ij}$ remain. For $a\in U_i$ and $b\in U_j$ off their matching, the value of $AZ+ZA$ at $a,b$ is the sum of the two $\ell_{ij}$ values at their matching edges. It must vanish when both common neighbors of $a,b$ are in $O$. For fixed $a$, among the eleven possible $b$, at most three have a common neighbor in a wing. These correspond to the mate of $a$, the mate of the match of $a$, or the match of $a$ in the third wing. Thus on the twelve matching edges we have equality along a graph of minimum degree eight, which is connected. Each $\ell_{ij}$ is constant. These three constants are supplied by the three central edges.

The resulting kernel has precisely $3\cdot11+3=36$ dimensions when all three vertices are allowed, and $2\cdot11+3=25$ for a pair. This follows by first reading the independent cuts on the allowed wings, then the three constants. In the pair case all three central edges still meet the pair. Thus the rank on the $2\cdot84-12=156$ squares at a pair is $156-25=131$. Also for the full triangle the assignment to **any one** $f_i$ is injective modulo the 36 dimensions. If that $f_i$ vanishes one can first subtract the cut on its wing, then apply the two-vertex argument to the remaining vector. It remains to bound the rank of one assignment.

### A bound for the binary triple assignments

Here is the abstract bound used to finish (B4). Take twelve letters on six axes of size two. Let $\mathcal F$ be a binary vector space of functions on the triples from distinct axes. Suppose the four face values sum to zero on every four letters from distinct axes. Suppose also that **in the union of supports** each pair occurs in at most four triples. Then
```math
 \dim\mathcal F\le8 .
```

At a letter $a$ the link is the function $f(a,b,c)$ on the pairs from distinct axes among the other ten letters outside the axis of $a$. The union of supports of all link functions gives a graph $L_a$ with degree at most four. The kernel of the link map at $a$ has dimension at most one. To see this, if the link is zero, all triples avoiding the mate $\bar a$ vanish by the four-face equation. At $\bar a$ the remaining link has zero triangle sums and so is a cut on the graph of all nonmate pairs of the ten letters. Each side of a nonzero cut has size five, since at a vertex of the smaller side at most one vertex of the other side can be its mate and the degree is at most four. All five mate pairs must split. The cut therefore uses four edges at every vertex, exhausting the allowed support at $\bar a$. This proves the kernel assertion.

In the case of such a nonzero kernel, consider the link at $\bar a$. Its support graph is bipartite, with twenty edges. For any edge $bc$ of any link $L_z$, at least three of the six letters $d$ on the other axes beyond $z,b,c$ have $f(b,c,d)=0$ throughout the space. Indeed $bc$ has already used $z$ and has at most three further occurrences. For each of these $d$,
```math
 f(z,b,c)=f(z,b,d)+f(z,c,d). \tag{B5}
```
In a bipartite link at most one term on the right can be nonzero. Hence the coordinate on each edge agrees identically with those on at least three other distinct edges. This gives link rank at most $20/4=5$, and dimension at most six including the kernel.

We may thus assume that each link map is injective. Fix one link $L_z$, with $n\le20$ edges. Order its edges uniformly at random and reveal their coordinates successively. Count an edge only if it increases the rank. Give each edge an independent uniform priority in $[0,1]$ to generate the order. Conditional on priority $t$ at $bc$, each of three equations (B5) determines its value from earlier coordinates with probability at least $t^2$. The three tests are independent at fixed $t$, since their right sides have disjoint edges. Thus the probability that $bc$ increases rank is at most
```math
 \int_0^1(1-t^2)^3\,dt=16/35 .
```
If the endpoints have fewer than three common neighbors in $L_z$, at least one test has just one nonzero term. The bound becomes
```math
 \int_0^1(1-t)(1-t^2)^2\,dt=11/30 .
```
The rank is the sum of the probabilities, since every order gives the same rank.

For $n\le19$ the first bound gives rank less than nine. For $n=20$ the graph is four-regular, and the same strict inequality follows from the second bound on any two edges, since $18\cdot16/35+2\cdot11/30<9$. For an adjacent pair to have three common neighbors their closed neighborhoods must agree. Exactly one exception is impossible, since any other neighbor of an endpoint with the same closed neighborhood would give a second exception on the triangle. With no exceptions, the graph is two disjoint complete graphs of order five. At each edge the three tests must then use the other three vertices in its component. So the link is a cut on each component, giving rank at most eight. This proves the abstract bound. Applied to the image of one $f_i$ it gives $216-36-8=172$ as claimed. $\square$
