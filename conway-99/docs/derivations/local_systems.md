# Local systems

[Index and notation](../square_interval.md) · [Current bounds](../../PROOF.md#current-bounds) · [Previous](positive_forms.md) · [Next](vertex_families.md)

Paper calculations from 30 December 2026. Equation labels refer to the full sequence. Check the linked Lean statements for formal coverage.

## Shortening on a set of vertices

This is a different approach to $m$. It uses restriction and extension of solutions of the original equations. For $W\subset V(G)$ let
```math
 U_W=N(W)\setminus W,\qquad O=V(G)\setminus (W\cup U_W).
```
Say that $i\in U_W$ is private to $a\in W$ when $`N(i)\cap W=\{a\}`$. Let $M(W)$ be the space of $X\in M=\mathrm{squareSpace}(G)$ that vanish on every square disjoint from $W$. Write $t(W)$ for the number of triangles with at least two vertices in $W$. For $\theta=3,-4$ put
```math
 H_\theta(W)=\{v:Av=\theta v,\ v|_W=0,\ v|_O\text{ is constant}\}.
```
The constant may be nonzero. We use $h_\theta(W)=\dim H_\theta(W)$.

**Theorem.** Suppose $W$ and $O$ are nonempty and every member of $W$ has a private neighbor. There is a natural linear map from $M(W)$ to $H_3(W)\otimes H_{-4}(W)$ whose kernel is exactly the span of the $t(W)$ triangle rotations. In particular
```math
 \boxed{ t(W)\le\dim M(W)\le t(W)+h_3(W)h_{-4}(W) .}
```
Neither symmetry of the graph nor a generic-position assumption enters this bound.

**Proof.** In this proof only, abbreviate $U_W$ by $U$. In the order $W,U,O$, write
```math
 A=\begin{pmatrix}A_W&N&0\\N^t&C&D\\0&D^t&H\end{pmatrix},\qquad
 X=\begin{pmatrix}X_W&M_1&R\\M_1^t&F_1&0\\R^t&0&0\end{pmatrix}.
```
For the asserted zero blocks, a nonzero diagonal with one endpoint in $O$ must have its other endpoint in $W$, because neither common neighbor belongs to $W$. Private neighbors make $N$ surjective. Also $ND=2\mathbf1_W\mathbf1_O^t$.

Let $\mathcal B$ be the orthogonal complement of the span of $\mathbf1$, the vectors $e_a$ and the vectors $Ae_a$ for $a\in W$. It is $A$-invariant by the quadratic equation for $A$. With $\Pi$ the orthogonal projection onto $\mathcal B$, $Z=\Pi X\Pi$ satisfies $AZ+ZA+Z=0$. Thus $Z$ consists of a block from eigenvalue $-4$ to eigenvalue $3$ and its transpose. For $i,j\in O$, the vector $e_i-e_j$ belongs to $\mathcal B$ and $X(e_i-e_j)$ is supported on $W$. Therefore $Z(e_i-e_j)=0$. Every vector in the image of $Z$ vanishes on $W$ and is constant on $O$. This image is invariant under $A$ since $AZ=-Z(A+I)$. The block and its transpose consequently have images in $H_3(W)$ and $H_{-4}(W)$ respectively. Taking the first block defines the claimed map.

Suppose that block vanishes. Then $Z=0$. The restrictions to $U$ of vectors in $\mathcal B$ are exactly $\ker N$, since we may adjust their sum on $O$. Consequently $u^tF_1v=0$ for all $u,v\in\ker N$. This is equivalent to
```math
 F_1=N^t B+B^t N
```
for some $W$-by-$`U`$ matrix $B$. To see this, split the $U$-coordinates as a right inverse of $N$ and $\ker N$. In these coordinates $N=(I,0)$ and one takes half of the first diagonal block of the form and all of the upper right block.

Choose one private neighbor $i_a$ for each $a\in W$. The submatrix $`(F_1)_{i_a i_b}`$ is zero since no two distinct chosen vertices have a common neighbor in $W$. Hence the matrix of columns $`(B_{*,i_a})_a`$ is skew. Subtract this skew matrix times $N$ from $B$, preserving $F_1$. Now
```math
 B_{*,i_a}=0,\qquad B_{aj}=(F_1)_{i_a j}.
```
If the second expression is nonzero then $a\sim j$, by the square support condition. The zero diagonal of $F_1$ therefore gives $B^t\mathbf1_W=0$. The $U,O$ block of the mixed equation gives
```math
 0=N^tR+F_1 D=N^t(R+BD),\qquad R=-BD .
```

Let $K_1$ have upper $W,U$ block $B$, lower $U,W$ block $-B^t$ and zeros elsewhere. Then $[A,K_1]=AK_1-K_1A$ agrees with $X$ on $U,U$ and $W,O$, and vanishes on $U,O$ and $O,O$. For every skew $K$,
```math
 L([A,K])=2(JK-KJ)=-2\big(\mathbf1(K\mathbf1)^t+(K\mathbf1)\mathbf1^t\big).
```
Since $K_1\mathbf1$ vanishes on $U$, the $W,U$ block $M_2$ of $X-[A,K_1]$ satisfies $N^tM_2+M_2^t N=0$ by looking on $U,U$. Hence $M_2$ vanishes on $\ker N$ and $M_2=-K_2N$ for a skew $K_2$ on $W$. Add this $W,W$ block to $K_1$ to obtain $K$. Now $Y=X-[A,K]$ is supported on $W,W$. The $W,O$ block of $LY$ is zero, so $K\mathbf1=0$ by the displayed identity and $O\ne\varnothing$. The $U,W$ block gives $N^tY_{WW}=0$. This proves $X=[A,K]$.

It remains to show that $K$ has no entries on nonedges. For every skew matrix supported on edges its commutator with $A$ has opposite values on square diagonals, by cancellation of the four oriented sides. Subtract the edge part of $K$ and denote what remains by $K'$. This is supported on $W,W$ and $[A,K']$ still has opposite values. Given nonadjacent $a,b\in W$, $a,i_b$ are nonadjacent and both their common neighbors are outside $W$. The commutator vanishes on the opposite diagonal, whereas its entry at $a,i_b$ is $-K'_{ab}$. Thus $K'=0$.

For an edge $ij$ with triangle $ijk$, $0=X_{ij}=K_{kj}-K_{ik}$. This makes $K$ a sum of skew cyclic weights on triangles. Since $K$ vanishes on $U,U$ and all pairs meeting $O$, only triangles with at least two vertices in $W$ occur. Conversely each such weight has row sums zero, produces a mixed matrix with the required support, and vanishes after compression to $\mathcal B$ because every side meets $W$ and $\mathcal B$ is invariant. They give independent rotations. Indeed for any combination with $[A,K]=0$, the block $B$ vanishes on the chosen private columns by $K\mathbf1=0$, so $B_{aj}=(F_1)_{i_a j}=0$. Then $K_2N=0$ implies $K_2=0$. $\square$

### An exclusion for all connected triples

For any connected three-vertex set $W$, every member of $M(W)$ is a sum of the rotations on its internal edges' triangles. The dimension is one on a triangle, two on an induced path. For a pair it is one if adjacent and zero otherwise. For a singleton it is zero.

To prove this, write $r_i=|N(i)\cap W|$ for $i\in U_W$, and $c_i$ for its degree inside $U_W$. A vertex of $W$ loses at most three neighbors per other vertex of $W$ to membership in $W$ or to sharing, so it has a private neighbor. On a triangle every $r_i=1$ and the induced graph on $U_W$ is cubic. If $v\in H_{-4}(W)$ and $v|_O=\beta\mathbf1$, summing the equations at $W$ gives $\sum r_i v_i=0$. Since $\sum_x v_x=0$,
```math
 |O|\beta=\sum_{i\in U_W}(r_i-1)v_i .
```
Thus for a triangle $\beta=0$ and the cubic graph cannot have eigenvalue $-4$.

For an induced path there are exactly three shared neighbors, each with $r_i=2$. Two are the tips of the edges and one is the second common neighbor of the endpoints. These are distinct, since a third vertex adjacent to all three would give two common neighbors of an adjacent pair. Hence $|U_W|=35$ and $|O|=61$. For a nonadjacent pair there are two shared neighbors of multiplicity two, $|U_W|=26$ and $|O|=71$. Counting common neighbors of $i$ and each $a\in W$ gives
```math
 c_i\le 2|W|-r_i-\sum_{b\in W\cap N(i)}\deg_W(b).
```
For the path $c_i\le4$ and $c_i\le3$ except possibly at private neighbors of an endpoint. For a nonadjacent pair $c_i\le3$ everywhere.

Writing $C,D,H$ for the blocks above, the equations on $U_W$ and $O$ yield
```math
\begin{aligned}
 \sum_{i\in U_W}(4-c_i)v_i^2+\sum_{ij\in E(C)}(v_i+v_j)^2
 &=-\beta v_{U_W}^tD\mathbf1\\
 &=\beta^2\mathbf1^t(4I+H)\mathbf1\\
 &\le \frac{18}{|O|}\left(\sum_{i\in U_W}(r_i-1)^2\right)
                    \sum_{i:r_i=2}v_i^2 .
\end{aligned}
```
In each case the final coefficient is strictly below one, whereas every shared vertex has coefficient at least one on the left. Hence all shared entries, and then $\beta$, vanish. Every vertex of degree below four has zero entry and the entries sum to zero on every edge of $C$. For a private neighbor $i$ of an endpoint of the path, the two common neighbors of $i$ and the middle vertex are that endpoint and a vertex of $U_W$ adjacent to the middle vertex. The latter has degree below four. Thus $v_i=0$ also. This proves $H_{-4}(W)=0$, giving the assertions for paths, triangles and nonadjacent pairs by the theorem. An adjacent pair is contained in its triangle, and a singleton is contained in a nonadjacent pair.

## Compression of the full space

For arbitrary $W$ let $E_W,F_W$ be the eigenspaces for $3,-4$ restricted by **vanishing on** $W$ with no condition at other vertices. Let
```math
 \rho_W(X)(u,v)=u^tXv,\qquad (u,v)\in E_W\times F_W .
```
Equivalently this is the nonredundant block of the compression in the shortening proof. This time $X$ may belong to the full space $M$.

**Theorem.** For a triangle $T$, $\ker\rho_T$ on $M$ is exactly its one-dimensional rotation space.

**Proof.** Partition the complement of $T$ into the groups $U_a$ of twelve neighbors of $a\in T$ and the sixty vertices of $O$. Then $\mathcal B=E_T\oplus F_T$ consists precisely of the vectors vanishing on $T$ and summing to zero separately on each of the four groups. If $\rho_T(X)=0$, the full bilinear form vanishes on $\mathcal B\times\mathcal B$, since the two same-sign blocks vanish for every mixed matrix. In particular
```math
 X_{ij}-X_{i'j}-X_{ij'}+X_{i'j'}=0
```
whenever $i,i'$ belong to one group and $j,j'$ to another or the same group. Thus each rectangular block has entries $s_i+t_j$. Within a single group, symmetry and the zero diagonal give the zero block. Between two groups it suffices to find a connected spanning bipartite graph of known zero entries.

Between $U_a$ and $O$ the adjacency edges supply this graph. Each $z\in O$ has two neighbors in $U_a$. Each nonadjacent pair in $U_a$ has second common neighbor in $O$, since a common neighbor adjacent to another vertex of $T$ would have two neighbors in $U_a$, contrary to the matching between the two groups. A common neighbor within $U_a$ is excluded by the internal matching. Thus the bipartite graph is the subdivision of the complete graph on twelve vertices with a perfect matching deleted.

For two distinct $U_a,U_b$ an entry can be nonzero only at a nonedge with both common neighbors in the cubic graph on $U_T$. Indeed a common neighbor in $O$ would give an already vanishing opposite entry, and no common neighbor belongs to $T$. From each endpoint there are at most six nonbacktracking paths of length two in that cubic graph. Each potentially nonzero entry uses two, so each row and column in the $12$ by $12$ block has at least nine zeros. This zero graph is connected, since every two rows have a common zero column and every column is met.

Consequently $X$ vanishes on the principal block outside $T$. Apply the shortening theorem to conclude. The rotation itself is killed by $\rho_T$. $\square$

## A local system on nonedges

One can remove the private-neighbor hypothesis completely if one keeps the obstruction to lifting a weight on nonedges. This gives a way to use the compression even on large sets.

For any vertex set $W$, put $w=|W|$ and $S=V(G)\setminus W$. Say that a pair meets $W$ when at least one endpoint belongs to it. Use a skew matrix $C$ supported on **nonedges meeting $`W`$**, with no loops. Define
```math
 r=C\mathbf1,\qquad d=(12I-A)r/72,\qquad Z=AC-CA .
```
Define $\mathcal Z(W)$ by the following linear equations on $C$.
* For every square $iujv$ require $Z_{ij}+Z_{uv}+d_i+d_j+d_u+d_v=0$.
* For a triangle $ijk$ require $Z_{ij}+Z_{jk}+Z_{ki}+2(d_i+d_j+d_k)=0$.
* On every edge $ij$ of a triangle entirely in $S$ require $Z_{ij}+d_i+d_j=0$.

Write $a=54-\dim E_W$, $b'=44-\dim F_W$. Let $z(W)=\dim\mathcal Z(W)$ and
```math
 g(W)=\binom{99}2-\binom{99-w}2-(44a+54b'-ab').
```
Here $g(W)$ counts a freedom in the skew lift and is unrelated to the grid count.

**Theorem.** On the full square space, for every $W$,
```math
 \boxed{\dim\ker\rho_W=t(W)+z(W)-g(W).}
```
In particular
```math
 t(W)+z(W)-g(W)\ \le m\le\
 t(W)+z(W)-g(W)+(54-a)(44-b').
```
When $a=b'=w$, $g(W)=w(w+1)/2$. The system involves no choice of an eigenbasis.

**Proof.** Put $P_1=I-J/99$. On skew matrices supported on pairs meeting $W$, use
```math
 D(K)=P_1(AK-KA)P_1.
```
Its image in the full centered mixed block consists exactly of the matrices whose restriction to $E_W\times F_W$ vanishes. Indeed a decomposable skew matrix $e_i v^t-v e_i^t$, $i\in W$, $v\in F$, maps in the $E,F$ block to $7(P_Ee_i)v^t$. Using $v\in E$ instead gives $-7v(P_Fe_i)^t$. These span exactly the claimed kernel in the unrestricted mixed block. This proves that $D$ has rank $44a+54b'-ab'$ and kernel dimension $g(W)$ before imposing any square equations.

Write $K=B+C$, where $B$ is its skew edge part. Temporarily let $d'=B\mathbf1$. The diagonal of $[A,K]$ is $-2d'$, and its row sums are $(A-14I)(d'+r)$. The total sum is zero. Consequently the zero diagonal of $D(K)$ requires
```math
 (85I+A)d'=(14I-A)r.
```
Since $r$ is centered, $(85I+A)(12I-A)r=72(14I-A)r$ and the coefficient on the left is invertible. Hence $d'=d$ and $D(K)=[A,K]+\mathbf1d^t+d\mathbf1^t$. This proves necessity of the square equations, since the four contributions from $B$ cancel around every square.

Orient each triangle cyclically. On its three edge entries $b_1,b_2,b_3$ the edge part of $[A,B]$ is
```math
 (b_3-b_2,\ b_1-b_3,\ b_2-b_1).
```
This has image the plane of sum zero and kernel the constant triples. Prescribing the three entries to be $-Z_{ij}-d_i-d_j$ therefore requires precisely the stated triangle equation. If the triangle meets $W$ once, one entry of $B$ must vanish and the common additive constant is fixed. If it misses $W$, all three must vanish, giving the last equation. If it meets $W$ at least twice there is one free constant. These choices are independent since triangles partition the edges.

Conversely, construct $B$ in this way from a solution $C$. Its row sums automatically equal $d$. In fact summing $[A,B+C]_{ij}$ over $j\sim i$ gives $-d'_i-2r_i$. The entries of $A(B+C)$ cancel by skew symmetry on $N(i)$, and the other term counts paths of length two. Hence the edge equation gives
```math
 d'=(14I+A)d-2r=d ,
```
since $(13I+A)(12I-A)r=144r$. All three conditions of zero diagonal, zero edges and opposite signs follow for $D(K)$. Thus the preimage of $M$ under $D$ has dimension $z(W)+t(W)$. Its kernel has dimension $g(W)$, proving the result. $\square$

### An explicit choice of 39 vertices

Fix one triangle $T$. Take $W=T\cup N(T)$, so $|W|=39$, and $S$ is the set of sixty vertices outside. Let $c$ count the components of the cubic graph on $N(T)\setminus T$ and let $j$ count its triangles. The [outer eigenspace dimensions](../archive/outer_modes.md) are
```math
 \dim E_W=18,\qquad \dim F_W=7+c.
```
The cubic graph has 54 edges, of which 18 are paired within the groups of twelve. Its remaining 36 edges use three per internal triangle or one per triangle completed outside. Therefore $t(W)=1+18+j+(36-3j)=55-2j$. Each outside vertex has eight neighbors outside, so exactly $240$ edges are disjoint from $W$. The skew calculation uses $3081$ pairs meeting $W$, of which $693-240=453$ are edges. Hence the local system has $2628$ variables on nonedges and $g(W)=831+18c$.

Put $h=\mathop{\mathrm{rank}}\rho_W$. Substituting gives two formulas with no private-neighbor hypothesis,
```math
 m=z(W)-776-18c-2j+h,\qquad 0\le h\le126+18c .
```
Thus the upper target follows from finding one triangle for which the local equations have at least $1428-2j$ independent rows. The lower target follows from finding one triangle where their rank is at most $1402-18c-2j+h$. The triangles may differ. These thresholds are sufficient tests. The estimates on the ranks still need proof.

For any $W$ the functions in $\mathcal Z(W)$ arising from
```math
 K=f\mathbf1^t-\mathbf1 f^t,\qquad
 K=AB+BA+B,\quad B^t=-B,\quad B\text{ supported on }W\times W
```
by taking the nonedge entries account for explicit freedoms. Here $f$ is supported on $W$. Indeed $D(K)=0$ in the first case by centering, and in the second by the identity $[A,AB+BA+B]=2[J,B]$. If $a=b'=w$, these give all $g(W)$ dimensions. To see independence before restriction use the block from $W$ to $S$, which has the form $f_W\mathbf1_S^t+B_{WW}A_{WS}$. The rows of $A_{WS}$ together with $\mathbf1_S^t$ are independent. Indeed the span of $\mathbf1,e_i,Ae_i$ for $i\in W$ has dimension $1+a+b'=1+2w$ by projecting to the three eigenvalues. Restricting to $S$ removes exactly $w$ dimensions. Finally the nonedge restriction is injective on the kernel of $D$, since an edge-supported element of that kernel would be a combination of triangle rotations giving zero, excluded by [rotation independence](../../lean/Conway99/SquareSplit.lean).
