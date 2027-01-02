# Rank of the 36 columns

## The question

For every finite simple graph $G$ satisfying the [locked parameters](../lean/Conway99/MathlibStatement.lean), does there exist a triangle $T$ for which
```math
 \boxed{a_T+3c_T\le534\ ?} \tag{F1}
```
Here $U=N(T)\setminus T$ is the set of 36 neighbors of the triangle, $c_T$ is the number of connected components on $U$, and
```math
 a_T=\mathop{\mathrm{rank}}\nolimits_{\mathbb Q}\big(M\to\mathop{\mathrm{Mat}}\nolimits_{99,36},\ X\mapsto X_{*,U}\big).
```
Use the full space $M$ in the [square dimension question](square_interval.md) and its dimension $m$. See [fringeRank and fringe_rank_exact](../lean/Conway99/OuterColumns.lean). By the [support calculation](derivations/outer_support.md#matrices-supported-outside-a-triangle), (F1) would give $m\le550$ on paper, including for a graph with trivial automorphism group. It is a sufficient condition. For instance, for connected $U$ it requires $a_T\le531$, whereas $m=550$ would allow $a_T$ above 531 whenever fewer than 19 dimensions vanish on $U$.

This is a question about [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf#page=1), which [Brouwer's table](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html) lists as open. See the [literature record](literature_status.md#before-starting-work). The aim here is to bound the number of independent readings by exhibiting relations on the 36 columns. The calculations below are on paper.

## Choosing the triangle when grids are scarce

If there is a vertex $x$ on no grid, **some triangle through that vertex has** $`c_T\le2`$. In particular this holds if there are at most ten grids in the graph, since each grid covers nine vertices. A rank of at most 528 at the selected triangle would suffice. This does not yet bound the rank.

To prove the assertion, use the [cell identities of Zhang, section 1](https://github.com/mxym/math/blob/f3c75aaec08c6c1f43c3d064af69a3bad85809c6/research/conway-99/unpublished-neighbor-sieve/grid-bound-12.md#1-cell-identities). The neighbors of $x$ consist of seven pairs called axes. For two axes $e$, the four sites $C_e$ are the other common neighbors of a choice of one point of each axis. Write $H_e$ for $C_e$, the two axes and $x$, and put $w_e=(A-3I)\mathbf1_{H_e}-\mathbf1$. These vectors are nonzero since $x$ is on no grid. For the triangle consisting of $x$ and axis $a$,
```math
 \sum_{e\ni a}\mathbf1_{H_e}=(A+4I)\mathbf1_T,\qquad
 \sum_{e\ni a} w_e=0 .
```
For distinct $e,f$ containing $a$,
```math
 \langle w_e,w_f\rangle=-7|E(C_e,C_f)|.
```
Indeed $Aw_f=-4w_f$ by $A^2+A=12I+2J$. The vector $w_f$ vanishes on the closed neighborhood of $x$. At any site of $C_e$ its value is the number of neighbors in $C_f$, since one parent contributes to $\mathbf1_{H_f}$.

Each of the six sets consisting of the two vertices of an axis $b\ne a$ and $C_{ab}$ is connected and these sets partition $U$. Their only mutual edges join the site sets. Consequently the six vectors at $a$ have sum zero separately on each component, by orthogonality across components. Each component therefore uses at least two of the six sets. If all seven triangles had three components, each axis would pair its six incident cells into pairs with opposite vectors. The graph of these pairings on the 21 cells is simple and two-regular, since a pair of different cells can share only one axis. Its nonzero vectors alternate, so all cycles are even. This is impossible on 21 vertices. $\square$

## Cost of reading the remaining entries

Let $W=T\cup U$, $O=V(G)\setminus W$ and $j$ be the number of triangles wholly in $U$. Put
```math
 b_T=\mathop{\mathrm{rank}}(X\mapsto X_{WW}),\quad
 \eta_T=\dim\{X_{UO}:X\in M,\ X_{WW}=0\}.
```
The three columns on $T$ are recovered from the columns on $U$. Indeed for the difference of two readings, $XA=-(A+I)X$ implies that the span of the columns on $T$ is invariant under $A$, which there acts through the negative of the all-ones matrix of order three. Neither $0$ nor $-3$ is an eigenvalue of $A$. Consequently
```math
 a_T=b_T+\eta_T,\qquad \boxed{\eta_T\ge32-j}. \tag{F2}
```

To prove the inequality, there are [exactly $`32-j`$ triangles in](derivations/outer_support.md#the-full-neighborhood-of-a-triangle) $`O`$. Put independent cyclic skew weights on these triangles in a matrix $K$. Then $X=[A,K]\in M$ has $X_{WW}=0$. If $X_{UO}=0$, then $A_{UO}K_{OO}=0$. For a fixed $o\in O$ consider the entries of $K e_o$. At most eight are nonzero and they sum to zero. Each position $t$ used has six neighbors in $U$. The sets of six for two positions $t,t'$ overlap in at most one element, since they already share $o$ as a neighbor. If $|K_{to}|$ is maximal and positive, sum the six equations at its neighbors. The opposite sign must have total absolute weight at least $6|K_{to}|$. Since both signs have equal weight, at least twelve positions would be needed. Thus $K=0$, proving (F2).

In particular, writing $d_T=540-b_T$ as in the [neighborhood calculation](derivations/outer_support.md#the-full-neighborhood-of-a-triangle), (F1) requires
```math
 d_T\ge 38+3c_T-j.
```
This necessary condition still allows additional independent readings beyond the exterior rotations. The exact requirement is $d_T\ge 38+3c_T-j+(\eta_T-32+j)$.

## A bound from the commuting space

Let $f$ be the number of squares in $U$, and $\ell_T=\dim M^o$ the number of mixed solutions invisible on the full columns. Let $C_0$ consist of symmetric centered matrices that commute with $A$, vanish on the diagonal and edges and take equal values on opposite square diagonals. By [the dual identity](../lean/Conway99/BalancedMargins.lean) and [centering](derivations/commuting_pairs.md#comparing-the-two-spaces-on-the-same-columns), $\dim C_0=m+66$.

Set
```math
 J_C=\{X\in C_0:X_{WW}=0\},\qquad h_C=\dim J_C.
```
For each $T$,
```math
 \boxed{a_T\le474-f+h_C-\ell_T.} \tag{F3}
```
In particular, $h_C\le60-3c_T+f$ suffices for (F1), with no estimate of the number of exterior mixed solutions. For connected $U$ this asks for at most $57+f$ dimensions in $J_C$.

Indeed, the three columns at $T$ use $3\cdot84-3\cdot12=216$ squares. Each column has a private square with opposite corner in $O$. Its sum thus saves one dimension independently, leaving 213. If these columns vanish then $X$ kills the three wing indicators by commutation, and all three principal wing blocks vanish by the square rule. Each of the three cross blocks costs at most 109, as for the opposite sign. Each square in $U$ supplies a further equality between cross entries. The diagonals must both be cross entries, since a pair in one wing already has a common neighbor on $T$.

These $f$ equalities are independent modulo row and column sums. At most three diagonals of squares in $U$ meet any one vertex, by its three neighbors in $U$. In any cross block a combination of the equality coefficients that is a row plus a column potential must therefore vanish on a bipartite graph of minimum degree at least $12-1-3=8$ on two parts of size twelve. This graph is connected, so the potential vanishes throughout the block. Each diagonal belongs to just one square, proving independence. Thus $m+66\le540-f+h_C$, giving (F3). The same subtraction of $f$ applies to the mixed principal block.

For reference, the number $q$ of squares entirely in $O$ is exactly
```math
 q=171+3j+f.
```
In the [single column count](derivations/outer_support.md#a-restriction-on-the-support-of-a-single-column), put $`b_i=|\{a\in U\setminus D_i:l_a=2\}|`$. Then $|L_i|=15-3d_i-b_i$, with $\sum_{i\in O}d_i=36-3j$. Also $\sum_{i\in O}b_i=108-3j-4f$. Indeed the 36 vertices of $U$ give three pairs of neighbors in $U$ each. Remove three pairs per triangle there and four per square there. The two neighbors in each remaining pair belong to different wings and their second common neighbor is thus in $O$. Summing $|L_i|$ gives $4q$.

### Removing the exterior edge entries

There is a description of $J_C$ using only symmetric weights on the 1530 nonedges of $O$, with a correction if $U$ is disconnected. In this calculation write $c=c_T$. Let $h$ count components of the graph on $O$ consisting only of the edges on triangles wholly in $O$. Every vertex lies on $1+d_i$ such triangles, so $h\le20$.

Use the spaces $E^o,F^o,H$ from [the neighborhood calculation](derivations/outer_support.md#lifting-an-invisible-matrix), of dimensions $18,7+c,c-1$. Here $H$ consists of centered vectors on $U$ constant on components, extended by zero, and belongs to the eigenspace at three. Put $G_1=H\odot E^o$, the span of $ab^t+ba^t$ for $a\in H,b\in E^o$. Use the following variables.
* $Z$ is a symmetric weight on the nonedges in $O$, extended by zero, with $s=Z\mathbf1$.
* $G\in G_1$ is arbitrary.

Set $LZ=AZ+ZA+Z$, $Y=LZ+G$, and $t_{ij}=Y_{ij}-2s_i-2s_j$ on edges. Impose these equations, whose joint rank is denoted by $r_C$.

1. Require $Y_{ij}=Y_{uv}$ on opposite square diagonals.
2. On each triangle require the three $t_{ij}$ to have one value $-\lambda$. Require it to be zero if the triangle has fewer than two vertices in $O$. The symbol $\lambda$ denotes the negative of a chosen one of the three entries.
3. For each component $D$ counted by $h$, require
```math
 \sum_{i\in D}s_i=
  2\sum_{L\subset D}\lambda_L+
  \sum_{\substack{L\text{ with exactly two vertices in }O}}
      |L\cap D|\,\lambda_L ,
```
where $L$ runs over triangles in the two sums.

Then
```math
 \boxed{h_C=1390-2j+h-r_C.} \tag{F4}
```
The rank requirement from (F3) is therefore $r_C\ge1330+3c-2j+h-f$ if one discards $\ell_T$. Formula (F4) separates the $4-2j+h$ parameters from exterior triangle edges from the remaining $1386-r_C$. It does not assert the required rank.

**Proof.** First ignore the diagonal, edge and square conditions. All centered symmetric matrices commuting with $A$ and vanishing on $W\times W$ that kill the columns of $T$ have the form
```math
 X=LK+G,\qquad K=K^t,\quad K\mathbf1=0,\quad
 K\text{ supported on }O\times O,\qquad G\in G_1.
```
These are necessary column zeros for $J_C$ by the square rule. For surjectivity, a centered commuting matrix killing $T$ is a pair of symmetric forms on the eigenspaces vanishing at $T$, of dimensions $51,41$. These matrices kill the wing indicators. On the 33-dimensional space of functions on $U$ of sum zero on each wing the projection to the first eigenspace is injective, since the cubic graph on $U$ has no eigenvalue $-4$. Thus the remaining block condition costs $\binom{34}2$ equations and the dimension is $\binom{52}2+\binom{42}2-\binom{34}2=1626$.

The displayed construction lies in this space since $A^2+A=12I+2J$. The kernel of $K\mapsto LK$ consists of the mixed block between $E^o$ and $F^o$, of dimension $18(7+c)$, since the image of a mixed $K$ is invariant under $A$ and supported on $O$. The image of this construction kills $H$ before adding $G$, and no nonzero $G$ kills $H$. This gives $\binom{60}2-18(7+c)+18(c-1)=1626$ dimensions as required.

Split $K$ into $Z$, a symmetric weight $B$ on edges in $O$, and a diagonal. The diagonal of $X$ and centering of $K$ force $B\mathbf1=s$ and $K_{ii}=-2s_i$. The added close entries have the same shift on opposite square diagonals, namely the sum on the four sides. The equation on an edge is $t_{ij}+\sum_{e\subset L}B_e=0$ for its triangle $L$. This proves conditions 1 and 2, and fixes the weight on the unique exterior edge of each triangle with two vertices in $O$. On a triangle entirely in $O$ the three weights have prescribed sum. Their changes induce arbitrary changes of sum zero on its three vertex totals, by transferring a weight between two edges. Thus precisely the component totals in condition 3 are needed. The free edge dimension is
```math
 2(32-j)-(60-h)=4-2j+h.
```
Conversely these choices give the required matrix, including centering. After subtracting the kernel in the preceding paragraph we get
```math
 h_C=1530+18(c-1)-r_C+4-2j+h-18(7+c),
```
which is (F4). $\square$

## What is missed by the block on sixty vertices

Write $D=A_{UU}, B=A_{UO}, C=A_{OO}$ in this section. For $X\in J_C$ write $Y=X_{UO}$ and $Z=X_{OO}$. Put $P=YB^t$. Then
```math
 P=P^t,\qquad DP+PD+P=-B Z B^t,\qquad P_{uu}=0. \tag{F5}
```
In fact the pair $(P,Z)$ determines all of $X$. To see this, commutation gives
```math
 Y B^t=B Y^t,\qquad DY+BZ=Y C,\qquad
 B^tY-Y^tB=ZC-CZ.
```
Now $CB^t=2J-B^t(D+I)$ and $Y\mathbf1=0$. This gives (F5), with the diagonal zero by edge vanishing.

Suppose $P=Z=0$. Every row of $Y$ belongs to $\ker B=E^o\oplus F^o$ on $O$. The equation $DY=YC$ kills the part on $F^o$ since $D$ is cubic. On $E^o$ the image must be constant on each component of the cubic graph. Fix a column indexed by $o$. On a component meeting $N(o)$ it vanishes by an edge. On a component missing $N(o)$, a vertex $u$ has both common neighbors with $o$ in $O$. Thus $Y_{uo}=0$ by the square rule and $Z=0$. This proves injectivity even for disconnected $U$.

Consequently, if $z_T$ is the rank of the block $X_{OO}$ on $J_C$ and $t_\lambda$ denotes the multiplicity of a real eigenvalue $\lambda$ of $D$ on functions summing to zero on every wing, then
```math
 z_T\le h_C\le z_T+
 \sum_{\lambda<-1/2} t_\lambda t_{-1-\lambda}. \tag{F6}
```
Take the sum over distinct eigenvalues, with absent multiplicities zero. Indeed on the kernel of the block reading, $P$ is a symmetric solution of $DP+PD+P=0$. It kills wing indicators, since $Y^t$ does. The rational number $-1/2$ cannot be an eigenvalue of an integer matrix, so only blocks between distinct eigenvalues adding to $-1$ can contribute. Real scalar extension leaves the ranks unchanged. In particular with no such pair the exterior block alone determines $X$. This block includes many more entries than the [exterior squares](exterior_squares.md#the-census).

### Sixty independent equations on the block

Consider the following space $\mathcal Z$ of possible exterior blocks **before centering**. Use symmetric matrices on $O$, zero on the diagonal, on edges and on pairs with two common neighbors in $U$. On pairs with exactly one common neighbor in $U$ that are nonedges allow arbitrary entries. Give the two diagonals of each exterior square the same entry. By the [square counts](exterior_squares.md#the-census),
```math
 \dim\mathcal Z=(900-9j-4f)+(171+3j+f)=1071-6j-3f .
```
For $X\in J_C$ we have $Z\in\mathcal Z$ by the square rule. Also $Z\mathbf1=0$ since $X$ kills the wing indicators and is centered.

**Proposition.** The map $\mathcal Z\to\mathbb Q^{O}$ sending $Z$ to $Z\mathbf1$ has rank exactly 60 for every $T$. Consequently
```math
 z_T\le1011-6j-3f . \tag{F7}
```
This first subtraction in (F6) is insufficient to reach (F1). The point of the proof is to exclude all dependencies even after identifying the two exterior diagonals.

At $i\in O$ keep $D_i,H_i,d_i,b_i$ from the single column count. Let $q_i=15-3d_i-b_i$ be the number of exterior squares at $i$. For $s=1,2$ let $n_s$ count its nonneighbors in $`O\setminus\{i\}`$ sharing exactly $s$ neighbors in $U$ with $i$. Then
```math
 n_1+n_2=51-q_i,\qquad
 n_1+2n_2=6\cdot9-(6-2d_i),\qquad
 n_1=24+4d_i+2b_i .
```
The second equality counts the nine other exterior contacts of each label in $D_i$, removing the $6-2d_i$ neighbors paired with those labels at $i$.

A dependence among the row sums has coefficients $w_i$ with $w_i+w_k=0$ on every pair counted in $n_1$, and with sum zero on every exterior square. The graph of these pairs has minimum degree 24. A component supporting a nonzero coefficient must be bipartite with at least 24 vertices in each part. There is then no room for another component, which would have at least 25 vertices. Rescale to signs. Every exterior square has two vertices of each sign.

Take $i$ on a side of size at least 30. After the pairs counted in $n_1$, there are at most
```math
 \rho=6-4d_i-2b_i
```
remaining vertices of the opposite sign. Among them let $k$ count neighbors of $i$ and $t$ count opposite corners in exterior squares. The squares with both neighbors of opposite sign number at most $\binom k2$ by uniqueness of the other common neighbor. All others must use a vertex counted in $t$, each at most once. Thus
```math
 15-3d_i-b_i\le\binom{k}{2}+t,\qquad k+t\le\rho .
```
Nonnegativity of $\rho$ gives $2d_i+b_i\le3$, hence the left side is at least eleven. For $k+t\le5$ the right side is at most ten. We must have $\rho=6$, $d_i=b_i=0$ and $k=6$. This uses thirty opposite vertices, so both sides have size thirty. The argument now applies at every vertex.

Let $R$ be the bipartite graph of the edges in $O$ joining opposite signs. It is six-regular and every two incident edges lie on a square of $R$, since all fifteen pairs occur and the fourth vertex has the sign of the central vertex. Two vertices at distance two have exactly two common neighbors. Also $R$ is connected. For a component of size $s$, its indicator gives at least $6s$ ordered internal edges in the eight-regular graph on $O$. Subtracting its constant part leaves adjacency quotient at most three, by extending the centered vector by zero to the whole graph. Thus
```math
 6s\le8s^2/60+3(s-s^2/60),\qquad s\ge36.
```

We finish by proving directly that this six-regular graph cannot have order 60. At any vertex of $R$ take the distance layers of sizes $a_i$. A vertex in layer $i$ has at least $i$ neighbors in layer $i-1$. Indeed choose one predecessor and complete each of its steps back to layer $i-2$ to a square with the given vertex. The new predecessors are distinct since two vertices at distance two have only two common neighbors. This proves the claim by induction from layer one. There are no layers past six, and counting consecutive edges gives $a_i\le\binom6i$. We have
```math
 a_0=1,\quad a_1=6,\quad a_2=15,\quad
 a_4+a_6=14,\quad a_3+a_5=24 .
```
There are sixty edges from layer two to three. Since $a_6\le1$,
```math
 6a_3-60\ge4a_4\ge52,
```
so $a_3\ge19$ and $a_5\le5$. This rules out layer six. Now $a_4=14$ gives $a_3=20$. Each vertex at distance three therefore has exactly three predecessors, for every choice of root.

Here are the details giving a covering by the six-dimensional cube. Name three distinct neighbors of a root $a,b,c$, and write $p_{ab},p_{ac},p_{bc}$ for their three pair completions in layer two. The other common neighbor of $p_{ab},p_{ac}$ besides $a$ lies in layer three, since each has just its indicated predecessors. It must see $p_{bc}$ as well. Indeed each of $b,c$ needs a second common neighbor with it, and there is only one predecessor slot left. Thus every three directions complete to a cube.

At a vertex label its six incident edges bijectively by $1,\ldots,6$. Move along a chosen label, keeping that label on the reverse edge and transporting each other label along the unique square. The new labels are distinct by the two-common-neighbor rule. These six moves on labeled vertices are involutions and commute. For the two labels used this follows on their square, and for each third label it follows on the cube just proved. Starting at one labeling therefore gives a map from $\mathbb F_2^6$ to the vertices of $R$ taking the six unit steps bijectively to the neighbors at every point. It is onto by connectivity. Fibers at adjacent vertices are in bijection by lifting their common edge in either direction. Thus $60$ divides $64$, a contradiction. This proves (F7). $\square$

## Testing one additional column

For $u\in U$ let $\tau_u$ be one if $u$ lies in a triangle in $U$, zero otherwise. Let $f_u$ be the number of squares in $U$ through $u$. Put
```math
 J_C(u)=\{X\in J_C:Xe_u=0\},\qquad h_u=\dim J_C(u).
```
A smaller sufficient estimate for (F1) is
```math
 \boxed{h_u-\ell_T\le14-3c_T-\tau_u+f-f_u} \tag{F8}
```
for **one** choice of $T,u$. In particular $h_u\le 11$ suffices for connected $U$ and $u$ outside its triangles. The allowance is ten in the connected case if $\tau_u=1$ and every square in $U$ goes through $u$.

Indeed in $J_C$ the column at $u$ is supported on $O$, with a zero at each of its ten contacts $P_u=N(u)\cap O$. A further $3-\tau_u-f_u$ entries vanish. Take a pair of its three neighbors in $U$. The adjacent pair, if present, accounts for $\tau_u$. For any other pair the second common neighbor is in $U$ or $O$, since the two vertices are in different wings. An occurrence in $U$ accounts for a square counted in $f_u$. An occurrence in $O$ forces zero by the square rule. These last vertices are distinct, since three common neighbors with $u$ are impossible. Using the column sum gives
```math
 h_C\le46+\tau_u+f_u+h_u,\qquad
 a_T\le520+\tau_u-(f-f_u)+h_u-\ell_T .
```
This proves the implication. Failure of (F1) at $T$ would force
```math
 h_u\ge 15-3c_T-\tau_u+f-f_u+\ell_T
```
simultaneously for all $u\in U$. If $j<12$ and $c_T=1$, this includes at least twelve dimensions at every vertex outside the triangles, even ignoring $\ell_T$.

To apply this test it matters that $J_C(u)$ has more zeros than the one free column. It vanishes on the principal block of $N[u]$ by the square rule. In particular $Z_{P_u,P_u}=0$, and $X_{v,p}=0$ for all three neighbors $v$ of $u$ in $U$ and all $p\in P_u$. Also $X A e_u=0$. These conditions follow without an extra dimension charge.

## The contribution from exterior triangle edges

There is a subspace of $J_C$ for which the one-column estimate can be proved. Let $\mathcal K$ consist of symmetric edge weights supported on the triangles wholly in $O$, with zero vertex sums and zero sum on each triangle. Write $b=\dim\mathcal K$ locally in this section. For $u\in U$ let $\rho_u$ be the rank on $\mathcal K$ of $K\mapsto K\mathbf1_{P_u}$.

**Theorem on paper.**
```math
 b=4-2j+h\le16,\qquad
 \boxed{\sum_{u\in U}\rho_u\ \ge\ \frac{28}3 b .} \tag{F9}
```
The rank inequality holds on **every linear subspace** of $\mathcal K$, with its own dimension on the right. The map $K\mapsto LK$ injects $\mathcal K$ into $J_C$ and its reading on column $u$ is $K\mathbf1_{P_u}$. In particular, if $c_T=1$, some $u$ satisfies
```math
 \dim(J_C(u)\cap L\mathcal K)\le11-\tau_u+f-f_u .
```
Thus the edge weights in (F9) fit the budget of (F8) at one column, including the cost of the column itself. This is a result for a subspace. The whole $J_C(u)$ can in principle contain other matrices.

### Size of the edge space

The zero triangle sums leave two degrees of freedom per triangle. Vertex sums have rank $60-h$ by the transfers in (F4). Thus $b=2(32-j)-60+h$. For any set of $s$ vertices in $O$, the number of ordered edges inside it is at most $3s+s^2/12$, by centering its indicator as in (F7). In a component of size $s$ formed by exterior triangles, put $d=\sum d_i$ over that component. It supplies $2s+2d$ ordered edges, hence
```math
 d\le s/2+s^2/24 .
```
For $6\le s\le24$ this is at most $12(s-3)/7$, since $(24-s)(7s-36)\ge0$. At $s=24$ equality is impossible. Equality would require the induced graph to consist only of the triangle edges and to be regular of degree five. Indeed the centered indicator would attain quotient three, hence be an eigenvector, giving constant internal degree. But all degrees on the triangle edges are even. A component of size three has $d=0$. There is no component of size four since two triangles meet in at most one vertex. At size five two intersecting triangles already leave no room for a third and $d=1$.

If $b\ge17$, then $h\ge13+2j$ and all components have size at most 24. Unless all are isolated triangles, summation gives
```math
 36-3j < 12(60-3h)/7\le 36-72j/7,
```
which is impossible. With only isolated triangles $b=0$. This proves $b\le16$. The same argument gives $b\le15$ if $j\ge1$: $b\ge16$ would imply $h\ge12+2j$ and $36-3j < 12(24-6j)/7$, impossible for $j\ge1$.

### Choosing a vertex in the active triangles

Fix a nonzero subspace $\mathcal L\subseteq\mathcal K$. Call a triangle active when some member is nonzero on it. Let $r_i$ count active triangles through $i$ and use only vertices with $r_i>0$. Each of these has a nonzero row for at least one member, by the zero triangle sums. Put $e_i=r_i-1$ on this support of size $s$. We have
```math
 \sum e_i\le \min(36,\ s/2+s^2/24)\le3s/2.
```
Indeed $e_i\le d_i$, and the active triangles supply $2\sum r_i$ ordered edges. The last comparison uses the quadratic bound for $s\le24$ and the constant bound for $s\ge24$.

Use a vertex $i$ with $r_i=1$ if present. Otherwise there is a vertex $i$ with $r_i=2$ for which the three smallest $e_p$ among its four neighbors on active triangles have sum at most five. More specifically we can take one with at least two neighbors of degree $r_p=2$, or with at least one such neighbor and at most one neighbor of degree $r_p=4$.

To prove this, let $l,m_3,n$ count vertices with active degrees $2,3,4$. The last bound gives $l\ge m_3+3n$. There are at least
```math
 2l-\frac{2l+3m_3+4n}{3}>2n
```
edges on active triangles joining two degree-two vertices. Indeed a triangle with $k$ of those vertices contributes $\binom k2\ge k-1$. The strict inequality follows from $l\ge m_3+3n$ and nonempty support. If no indicated $i$ existed, these edges would form a matching with each endpoint adjacent to at least two degree-four vertices. This would require more than $8n$ incidences at the degree-four vertices.

### How many column ranks are gained

Read row $i$ of $K$ on $\mathcal L$, let $r$ be its rank, and let $\mathcal L'$ be its kernel. For each $u$ the increase of column rank from $\mathcal L'$ to $\mathcal L$ is the rank of the column image modulo the image on $\mathcal L'$. We exhibit coordinate readings that vanish on $\mathcal L'$ and are independent on $\mathcal L$ separately for each $u$.

Write $D_p=N(p)\cap U$. Each has six labels. The two other vertices of a triangle through $i$ have disjoint label sets, since they already have a common neighbor on their edge. The two sets are also disjoint from $D_i$. Vertices on different active triangles through $i$ share at most one label, since they already share $i$.

First use the $i$-th coordinate at each label $u$ outside $D_i$. This reads $`\sum_{p:\,u\in D_p}K_{ip}`$. If $r_i=1$ then $r=1$ and the two opposite coefficients give twelve nonzero readings at different labels. Suppose $r_i=2$.
* For $r=3$ the four coefficients range over the whole space of sum zero. Their label sets have union of size at least $24-4=20$. At each label only one or two of the four positions occur, so every label in the union gives a nonzero reading.
* For $r=2$ at least three positions occur. If exactly three occur, their values fill the plane of sum zero. There are at least $18-2=16$ labels in the union, all giving nonzero readings. With four positions at least $24-2\cdot4=16$ labels occur just once.
* For $r=1$ at least ten labels occur just once. For two, three or four nonzero positions the respective lower bounds are $12-2$, $18-4$ and $24-8$.

Next choose $r$ independent coordinate functionals $K_{ip}$ on this row. For each chosen $p$, look at the $p$-th coordinate of $K\mathbf1_{P_u}$ for $u\in D_i$. At least $6-2e_p$ of these coordinates read exactly $K_{pi}$. The other vertex of the triangle through $pi$ shares no label with $i$, and the $2e_p$ other neighbors of $p$ on active triangles share at most one each with $i$. At a fixed label these additional readings are independent by the choice of coordinates. Their labels are disjoint from those used at the first step.

For $r=3$ take the three smallest $e_p$. They supply at least $18-2\cdot5=8$ additional readings. For $r=2$ we can gain at least four. If two neighbors have $e_p=1$, one of them must give a nonzero functional, which we can include in a basis. Otherwise at least three have $e_p\le2$, and their functionals span by the sum-zero equation. Thus the rank increments summed over labels are at least $28,20,10$ for $r=3,2,1$ respectively. Each is at least $28r/3$. Induction on the dimension, passing to $\mathcal L'$, proves (F9).

For $K\in\mathcal K$, the matrix $LK$ is centered, commuting, far and even on squares by the edge and triangle sums, and it vanishes on the principal block of $W$. Its columns on $U$ are the asserted readings. A common kernel of these readings would contradict (F9) on that subspace, proving injectivity.

### The part still needed

For each $u$ define
```math
 e_u^*=\dim\big(J_C(u)/(J_C(u)\cap L\mathcal K)\big).
```
Averaging (F8) and using (F9) and the sums $\sum_u\tau_u=3j$, $\sum_u f_u=4f$ gives the sufficient condition
```math
 \boxed{\frac1{36}\sum_u e_u^*+\frac{20b}{27}+\frac j{12}
      < 15-3c_T+\frac{8f}{9}+\ell_T .} \tag{F10}
```
The strict bound gives the required integer estimate at one vertex. In the connected case, the edge terms alone satisfy $20b/27+j/12<12$. For $j=0$ use $b\le16$, for $1\le j\le4$ use $b\le15$, and for $5\le j\le12$ use $b=4-2j+h\le24-2j\le14$.

A direct estimate of the additional classes $e_u^*$ is still required. Their representatives and the edge shifts used to identify them both vanish at $u$.
