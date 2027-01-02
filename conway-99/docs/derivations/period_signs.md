# Period signs

[Index and notation](../square_interval.md) · [Current bounds](../../PROOF.md#current-bounds) · [Previous](tensor_relations.md)

Paper calculations from 30 December 2026. Equation labels refer to the full sequence. Check the linked Lean statements for formal coverage.

## A signed form on the periods

All spaces are rational. Real orthogonal diagonalization can be used to calculate inertia since scalar extension preserves rank. Matrices carry the inner product $\langle X,Y\rangle=\mathop{\mathrm{tr}}(X^tY)$. Write $L X=AX+XA+X$ and let $P$ be orthogonal projection onto $D$. A matrix is *centered* if its row sums vanish. A *close* matrix has support on the diagonal and edges. A *far* matrix vanishes there. The adjacency relation gives
```math
A^2=12I-A+2J,\quad
\mathbb Q^{99}=\langle\mathbf1\rangle\oplus E\oplus F,
\qquad (A|_E,A|_F)=(3I,-4I),\quad (\dim E,\dim F)=(54,44).
```
Here $J=\mathbf1\mathbf1^t$. These decompositions are orthogonal. Write $\mathcal C=\mathrm{Sym}^2 E\oplus\mathrm{Sym}^2 F$ for the centered symmetric matrices commuting with $A$, and $\mathcal V$ for its far part. On $\mathcal C$ the form
```math
 [X,Y]=\langle LX,Y\rangle/7
```
is positive on the first block and negative on the second. On centered symmetric matrices $L^2=49\Pi_{\mathcal C}$.

**Proposition.** The inertia of $`[\, ,\,]`$ on $\mathcal V$, in the order positive, negative, zero, is
```math
\boxed{(792+k,\ 527+k,\ 364-k).}
```
Its radical consists of $LZ$ for thin edge weights $Z$, meaning symmetric edge matrices with zero sums at vertices and on triangles. In particular every direction in that radical has equal entries on opposite diagonals of each square.

**Proof.** The orthogonal projection of close matrices into $\mathcal C$ has rank $792-k$. Indeed, if a symmetric close $Z$ projects to zero, its centered compression is mixed and $LZ=f\mathbf1^t+\mathbf1 f^t$ for some $f$. On a nonedge $ij$ this is the perimeter sum on its square. Thus $f_i+f_j=f_u+f_v$ on each square $iujv$. Summing over the 84 distinct nonneighbors $j$ of $i$ gives
```math
83 f_i+\mathbf1^tf-13(Af)_i=0.
```
Each neighbor is used twelve times. On $E,F$ the coefficients $83-13\theta$ are nonzero, so $f$ is constant. If $LZ=\alpha J$, the centered compression of $Z$ is mixed and its row sums are constant, since $(A+15I)Z\mathbf1=99\alpha\mathbf1$. Thus $Z=Z_{\rm mix}+\alpha J/29$. Pairing with $J-I-A$ gives $`0=99\cdot84\,\alpha/29`$, since $Z$ is close and the mixed block is orthogonal to $J,I,A$. This proves $LZ=0$. The converse follows by restricting $L$ to the two nonconstant pure blocks. Hence
```math
\dim\mathcal V=1485+990-792+k=1683+k .
```
For a thin $Z$, its shift is far by the edge and triangle sums, centered and commuting by $A^2+A=12I+2J$. The identity $[LZ,V]=7\langle Z,V\rangle=0$ holds for $V\in\mathcal V$. These shifts have dimension $364-k$ by [`edge_shifts_rank`](../../lean/Conway99/BalancedPeriods.lean). The far positive block $\mathcal E_0=\mathrm{Sym}^2 E\cap\mathcal V$ has dimension $792+k$ by [`positive_far_rank`](../../lean/Conway99/BalancedPositive.lean).

To fill the remaining dimensions, let $\mathcal G$ consist of trace-free $Y\in\mathrm{Sym}^2 F$ such that, writing $d_i=Y_{ii}$,
```math
 Y_{ij}+d_i+d_j=\lambda_T\quad\text{for all three edges }ij\text{ of each triangle }T .
```
There are $462$ scalar comparisons. At least $k$ of them are dependent. Indeed a kernel edge weight $W$ has zero row and triangle sums and $LW=0$, so
```math
\sum_{ij\ {\rm edge}} W_{ij}(Y_{ij}+d_i+d_j)=\tfrac12\langle W,Y\rangle=0.
```
Here edges are unordered. This gives independent relations because the comparison space is the full direct sum of the planes of triangle sum zero. Thus $\dim\mathcal G\ge989-462+k=527+k$.

Let $B$ be the triangle-by-vertex incidence. Summing the three-edge rule at a vertex and using $YA=-4Y$ gives
```math
 (10I+A)d=2 B^t\lambda,\quad
 \mathbf1^t\lambda=0,\quad
 \|d\|^2\le\tfrac13\|\lambda\|^2.
```
For the last inequality use $B^tB=7I+A$. The squared singular values of $2(10I+A)^{-1}B^t$ off constants are $40/169$ and $1/3$.

Choose linearly a symmetric close $Z$ with diagonal $-d$, edge sums $d_i$ at vertices and triangle sums $\lambda_T$. These margins are consistent. The only relation between arbitrary vertex and triangle sums of edge entries is that the former total twice the latter. Indeed a relation $a_i+a_j+b_T=0$ on every edge makes $a_i$ constant on each triangle and therefore constant by connectedness. Here both totals vanish. Different choices of $Z$ differ by a thin matrix.

Then $Z$ is centered and $LZ$ agrees with $Y$ on the diagonal and edges. For example its entry on $ij$ is $-d_i-d_j+\lambda_T$. Consequently
```math
 \psi(Y)=Y-LZ\in\mathcal V .
```
On centered close matrices of this form,
```math
 \langle Z,LZ\rangle
 =\sum_T 2\lambda_T^2-3\sum_i d_i^2\ge\|\lambda\|^2 .
```
In fact the edge contribution is $2\sum_T\lambda_T^2-2\sum_i d_i^2$ and the diagonal contribution is $-\sum_i d_i^2$. Since $\psi(Y)$ is far,
```math
 [\psi(Y),\psi(Y)]
 =-\|Y\|^2-7\langle Z,LZ\rangle .
```
For this identity use $[LZ,\psi(Y)]=0$, $LY=-7Y$ and $\langle Y,Z\rangle=\langle LZ,Z\rangle$. The image is negative definite. It is orthogonal for the signed form to $\mathcal E_0$ by the same calculation with a far positive matrix in place of $\psi(Y)$. The three spaces have total dimension at least
```math
 (792+k)+(527+k)+(364-k)=1683+k,
```
so equality holds throughout. This proves the proposition. $\square$

## Two projections and their signs

Let $`U=\{H\in D:(HA)_{ij}=0\ \text{on edges}\}`$. Its dimension is $1386+s$ by the [boundary rank](../../lean/Conway99/BoundaryRank.lean). Each $H\in U$ is centered, since the sum of $`(HA)_{ij}`$ over $j\sim i$ is $`2(H\mathbf1)_i`$. For a far $W$, exchanging its two entries on each square interchanges $`(WA)_{ij}`$ and $(WA)_{ji}$ on edges. Indeed each edge $ij$ gives a matching between the twelve neighbors of $i$ outside the triangle and the corresponding twelve at $j$, by uniqueness of the other common neighbor. Thus $P\mathcal V\subset U$. Also $LH$ is far and commuting for $H\in U$ by $A^2+A=12I+2J$. The restriction of $T=PLP$ to $U$ is self-adjoint with nullity $b$.

Give $\mathcal E_0$ its usual norm and $\mathcal G$ the positive norm
```math
 \|Y\|_*^2=\|Y\|^2+14\|\lambda\|^2-21\|d\|^2 .
```
Let $\mathcal H=\mathcal E_0\oplus\mathcal G$ with this orthogonal sum metric, $\Sigma(X,Y)=(X,-Y)$, and
```math
 \Phi:\mathcal H\longrightarrow U,\qquad
 \Phi(X,Y)=P(X+Y),\qquad \Phi=(\Phi_+,\Phi_-).
```
This is the map induced by $P$ on the signed quotient $\mathcal V/\mathop{\mathrm{rad}}\mathcal V$. In fact $(X,Y)$ represents $X+\psi(Y)$, and $PLZ=0$ for every close $Z$. Its kernel identifies isometrically for the signed form with the periods. This follows by taking the centered far commuting matrices with equal square entries and dividing by the thin shifts, or equivalently taking the orthogonal complement to those shifts inside that space, as in [BalancedPeriods](../../lean/Conway99/BalancedPeriods.lean).

**Proposition.** Write $C_\pm=\Phi_\pm\Phi_\pm^*$ with the adjoints for the given positive metrics. Then
```math
 \boxed{T|_U/7=C_+-C_-,\qquad 0\le C_++C_-\le I_U .}
```
In particular, if the period form has inertia $(p_+,p_-,p_0)$, then
```math
 \mathop{\mathrm{In}}(T|_U)
 = (792+k-p_+-p_0,\ 527+k-p_--p_0,\ b).
```
For $r=\mathop{\mathrm{rank}}(C_++C_-)$ the exact two-sided test is
```math
 \boxed{m=1617+k-r,\qquad 450\le m\le550\iff1067+k\le r\le1167+k.}
```

**Proof.** For $H\in U$, $V\in\mathcal V$ with class $v\in\mathcal H$, we have
```math
 [LH,V]=7\langle H,V\rangle=7\langle H,\Phi v\rangle.
```
Hence $LH$ has class $7\Sigma\Phi^* H$. Project by $P$ to get the first identity. Since $X,Y$ are in orthogonal blocks, $`\|P(X+Y)\|^2\le\|X\|^2+\|Y\|^2\le\|X\|^2+\|Y\|_*^2`$. This gives the operator inequality.

The image of $\Sigma\Phi^*$ is the signed orthogonal complement to $\ker\Phi$ in $\mathcal H$. Removing the definite parts of $\ker\Phi$ consumes $p_+,p_-$ dimensions of the two signs. Its radical then consumes one of each sign per dimension. To see the latter, pair an isotropic basis $u_i$ with dual vectors $v_i$ in the remaining nondegenerate space. Subtract $\tfrac12\sum_j[v_i,v_j]u_j$ from each $v_i$ to make the dual space isotropic. The resulting planes have one sign each and their intersection with $(\ker\Phi)^\perp$ consists of the $u_i$. Pulling the form back to $U$ preserves the positive and negative indices and gives the asserted inertia. Finally
```math
 r=\mathop{\mathrm{rank}}\Phi=1319+2k-p=1617+k-m
```
by $p=\dim\ker\Phi$ and $m=298+p-k$. $\square$

### An independent sign check

On the entire 2079-dimensional sign space, $T$ has 98 additional positive directions (the two vertex eigenvalues $11/2,9$) and $595-s$ additional zero directions by the [contact partition](../../lean/Conway99/BalancedContact.lean). In the hypothetical case $p=k=0$ this gives
```math
 \mathop{\mathrm{In}}(T)=(890,527,662).
```
This differs from the earlier informal count in [spectral relations](../archive/spectral_relations.md). One can decide which count to use without constructing $\mathcal G$.

In $\mathcal C$ the signed orthogonal complement to $\mathcal V$ is the image of close matrices $Z$ by $Z\mapsto L(Z_c)/7$, with $Z_c=(I-J/99)Z(I-J/99)$. Write $a$ for the diagonal, $r=Z\mathbf1$, $\lambda$ for the triangle sums of edge entries, and $r_\theta$ for the spectral components of $r$. Seven times the pullback of the signed form is
```math
\begin{aligned}
\langle Z_c,LZ_c\rangle
&=-3\|a-2r/3\|^2+2\|\lambda\|^2\\
&\quad+\left(\tfrac43-\tfrac{29}{99}\right)\|r_{14}\|^2
+\sum_{\theta=3,-4}\left(\tfrac43-\tfrac{2(15+\theta)}{99}\right)\|r_\theta\|^2 .
\end{aligned}
```
In fact $`\langle Z,LZ\rangle=\|a\|^2+4a^t(r-a)+2\|\lambda\|^2`$. Compression removes the constant-constant block and the two transposed constant-to-centered blocks, of eigenvalues $29$ and $15+\theta$ for $L$.

The only margin relation is $2\mathbf1^t\lambda=\mathbf1^t(r-a)$. Eliminating the mean of $\lambda$ adds $`(3/14)\|(r-a)_{14}\|^2`$. The form is negative definite on the 99 dimensions $r=\lambda-\mathop{\mathrm{mean}}(\lambda)\mathbf1=0$ and positive definite on the $99+230$ dimensions $a=2r/3$. Its radical before taking the image has dimension $364$, precisely the thin weights. The image loses $k$ of those dimensions. Subtracting $329+(364-k)$ from 1485 and $99+(364-k)$ from 990 recovers both indices of $\mathcal V$ above.

## What grids can supply

Let $g$ count induced $3\times3$ rook grids, and let $H$ be the adjacency matrix on these grids, two being joined if they share a triangle. Put $e=\tfrac12\mathbf1^t H\mathbf1$. A grid has six triangles. By [grid closure and the corner rule](../archive/grid_tests.md), distinct grids meet in at most a point or a triangle. For the indicator $v_S$ of a grid $S$, $A v_S=3v_S+\mathbf1$. Write $J_S=v_Sv_S^t$ and $t_S$ for the indicator of its six triangles.

**Proposition.** The functionals $V\mapsto\langle J_S,V\rangle$ on the periods have representing vectors $G_S$ for the signed form. Their Gram matrix is
```math
 \boxed{([G_S,G_T])_{S,T}=\tfrac{12}{11}\mathbf1\mathbf1^t-12I-8H .}
```
This is also the pairing matrix in the [grid witness argument](../archive/grid_tests.md) divided by 2079. In particular its positive and negative indices are lower bounds on $p_+,p_-$. Put $\epsilon=1$ if $g+4e\equiv3\bmod 8$, and $\epsilon=0$ otherwise. Then
```math
 p-p_0\ge g-\epsilon,\qquad
 m\ge289+g-\epsilon+p_0,\qquad b\ge49+s+g-\epsilon+2p_0 .
```
The [parallel proof of the congruence](../few_grids.md#the-period-lost-by-grids) now includes the implication $p<g\Rightarrow g\equiv3+4e\bmod8$ in [GridResidue](../../lean/Conway99/GridResidue.lean). The signed-form argument here applies to $p-p_0$. A single grid gives a negative direction, with squared signed norm $-120/11$.

**Proof.** Set $\alpha=-13/1617$ and $a=20/1617$. Choose a close $Z_S$ with constant diagonal $a$, row sums $r=(v_S+(a-\alpha)\mathbf1)/2$ and triangle sums $t_S-(\alpha+2a)\mathbf1$ on the edges. This is possible by the margin argument above since $825\alpha+1749a=15$. Then
```math
 G_S=J_S-\alpha J-L Z_S
```
is far, by its prescribed margins, and centered, since $29a+169\alpha=-1$ and $(LZ_S)\mathbf1=(15I+A)r$. Its centered compression commutes with $A$ because $v_S-\mathbf1/11\in E$. It has equal entries on each square, hence represents a period modulo the thin shifts. For $V\in\mathcal V$,
```math
 [G_S,V]=\langle J_S,V\rangle ,
```
since $LJ_S=7J_S+v_S\mathbf1^t+\mathbf1 v_S^t$ and $\langle Z_S,V\rangle=0$. Representing vectors need not be unique if $p_0>0$.

For $n=|S\cap T|$ and $u=t_S^t t_T$, pairing $G_S$ with $J_T$ gives $n^2-n-14u+96a+12\alpha$. In fact $\langle Z_S,J_T\rangle=9a+2u-12(\alpha+2a)$ and $2v_T^t r=n+9(a-\alpha)$. For equal grids $(n,u)=(9,6)$, for an edge of $H$ they are $(3,1)$, and otherwise $n\le1$ and $u=0$. This gives the matrix.

Now $D_g=3I+2H$ has odd determinant. Our matrix is $-4D_g+(12/11)\mathbf1\mathbf1^t$. It can lose at most one rank, and singularity requires $\mathbf1^t D_g^{-1}\mathbf1=11/3$. Reducing rational numbers with odd denominators modulo 8, one has
```math
 D_g^{-1}\equiv3I-2H+4H^2,\qquad
 \mathbf1^tD_g^{-1}\mathbf1\equiv3g-4e\pmod8 .
```
Here the sum of the squared degrees is even. Since $11/3\equiv1$, multiplying by 3 gives the asserted necessary congruence. The Gram rank cannot exceed $p-p_0$, proving the inequalities. $\square$

The [single-vector theorem](../../lean/Conway99/BalancedVectors.lean) identifies the span of rank-one tests modulo the old tests with the grid span. For a lower bound of 450, let $p_{\rm miss}$ count periods on which **all** grid sums vanish. Rank-nullity gives
```math
 p_{\rm miss}\ge p-g\ge152+k-g .
```
Every grid supplies six distinct prisms by choosing two rows or two columns. A prism belongs to at most one grid, because it contains a nonedge. Hence $6g\le849$ by [`prism_cap`](../../lean/Conway99/GridTrade.lean), so even these local bounds demand $p_{\rm miss}\ge11+k$. Using [Zhang's reported bound of 63](https://github.com/mxym/math/blob/3d2ce621c392e47246540d39a83c8283016c5305/research/theory-2026-12-13/conway-99/grid-bound-63/README.md) instead demands $p_{\rm miss}\ge89+k$. The latter comparison uses the external bound and does not certify its chain of prior inputs. Neither calculation provides the missing periods.
