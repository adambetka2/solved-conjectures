# A symmetric cubic pencil

## Question on 30 December 2026

Keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) and the [locked statement](../../lean/Conway99/MathlibStatement.lean), including asymmetric graphs. For every finite graph with Mathlib parameters $99,14,1,2$ seek
```math
450\le m\le550,\qquad m=\dim_{\mathbb Q}\mathrm{squareSpace}(G).
```
The [prior work record](../literature_status.md#before-starting-work) reports the existence question open. The [square channel](square_channels.md) uses exchange of the two opposite diagonals. Here the aim is to represent the equations by a symmetric tensor on triples of vertices, with no restriction that a triple be distinct, and to control the common eigenspace by varying a scalar. The formulas below are on paper.

Write $A$ for adjacency, $U_t=A+tI$, $p_t=(t+3)(t-4)$, and
```math
 g_t(i,j,k)=\sum_a(U_t)_{ia}(U_t)_{ja}(U_t)_{ka},\quad
 H_t(X)_{ij}=\sum_{k,l}g_t(i,j,k)X_{kl}g_t(i,j,l).
```
Let $L X=AX+XA+X$ and let $P$ project to opposite diagonal signs in the symmetric far matrices. The word far means zero on edges and the diagonal. Write $\sigma$ for exchange of the two diagonals, on far symmetric matrices.

## A common eigenvalue

Among all symmetric rational matrices, the simultaneous eigenvectors
```math
 H_t(X)=-2p_t X\qquad\text{for all }t
```
form exactly the square space, with zero included. For a nonedge $ij$ with opposite $uv$, an edge $ij$ with third vertex $k$, and a repeated pair $ii$, respectively, set $b_{ij}=U_t e_i\circ U_t e_j$ with entrywise multiplication. Then
```math
 b_{ij}=e_u+e_v,\qquad
 b_{ij}=t(e_i+e_j)+e_k,\qquad
 b_{ii}=(A+t^2 I)e_i.
```
The entry of $H_t$ is $b_{ij}^t U_t X U_t b_{ij}$.

The coefficient of degree six at $ii$ forces $X_{ii}=0$. The coefficient of degree four on edges then forces $X_{ij}=0$. At a nonedge the coefficient of degree two forces $X_{uv}=-X_{ij}$. The linear coefficient there forces $`(AX+XA)_{uv}=X_{ij}`$, since $\mathop{\mathrm{diag}}(AX)=0$. Thus $LX=0$ on nonedges. It also vanishes on edges by the opposed square signs and on the diagonal by far support.

Conversely, a solution is centered and $U_t X U_t=p_t X$. The three formulas for $b$ give the claimed eigenvalue, since $`(AXA)_{ii}=-12X_{ii}=0`$ at a repeated pair. In particular no independent contribution to this eigenspace can arise just from diagonal or edge variables.

## Moving eigenvectors

Work on centered symmetric far inputs. For $t$ rational with $t(t-1)(t+2)p_t(2t-1)\ne0$, one has on paper
```math
 \ker(H_t+2p_t I)=
 \left\{ Z-\frac{L Z}{2t-1}:\quad P Z=Z,\quad Z\mathbf1=0,\quad PLZ=0\right\}.
```
At $t=1/2$ the kernel is the direct sum of the mixed square space and the centered commuting equal-sign space, hence has dimension $2m+66$ by [the channel calculation](square_channels.md).

Indeed $Y=U_t X U_t$ has zero diagonal for any input in this kernel. On the diagonal $H_t(X)$ equals $(t^2+t-1)^2\mathop{\mathrm{diag}}(AXA)$ since $U_t(A+t^2 I)=(12+t^3)I+(t^2+t-1)A+2J$. The prefactor is nonzero over the rationals. On a triangle with vertices $i,j,k$, one then gets $t Y_{ij}+Y_{ik}+Y_{jk}=0$ and its cyclic variants. As $t\ne1,-2,0$ this gives $Y=0$ on edges, so $Y=-p_t\sigma X$.

Write $Z=PX$ and $C=X-Z$. The identity
```math
 (L+(2t-1)I)L X=2(Y-p_t X)=-4p_t C
```
forces $C$ to be centered and commuting. In particular $Z$ is centered. On the centered commuting part $L^2=49I$. Substitution and $4p_t=(2t-1)^2-49$ give
```math
 (L+(2t-1)I)\big(LZ+(2t-1)C\big)=0.
```
This first factor is invertible on the centered commuting part since $p_t\ne0$. At $t=1/2$ this gives $LZ=0$ with no further restriction on $C$. At the other values it gives the stated formula. Reversing the calculation proves sufficiency.

Thus using several generic values to estimate a single nullity loses information. One must separate the constant eigenvectors from the families of degree one. The new numerical targets are a common multiplicity of 450 through 550, or a multiplicity of 966 through 1166 at $t=1/2$ on the centered far domain.

## No side conditions at the middle parameter

There is a stronger candidate identity at $t=1/2$. Let $M=2A+I$, $g(i,j,k)=\sum_p M_{ip}M_{jp}M_{kp}$, so $g=8g_{1/2}$. Put $H=64H_{1/2}$. On **all** symmetric rational matrices the intended formula is
```math
 \ker(H-1568I)=\mathrm{squareSpace}\oplus\mathrm{centeredDual},\qquad
 \dim\ker(H-1568I)=2m+66.
```
This avoids a restriction or projection in taking powers of $H$.

Here is a paper proof. Write $Y=MXM/49$ and suppose $H X=1568 X$. For $b_{ij}=M e_i\circ M e_j$ this reads $32X_{ij}=b_{ij}^tYb_{ij}$. Write $x,y$ for the diagonals of $X,Y$, $r=X\mathbf1$, $w=Mr$, $a=\mathbf1^tr$, and $u,v$ for the sums of $X,Y$ along the edges at each vertex. Write a bar for the sum of a vector. The repeated, edge and nonedge entries give
```math
\begin{aligned}
32 x_i &= ((2M-I)Y(2M-I))_{ii},\\
8 X_{ij} &= y_i+y_j+4y_k+2Y_{ij}+4Y_{jk}+4Y_{ik} && (ijk\text{ a triangle}),\\
X_{ij} &=Y_{pq}+(y_p+y_q)/2 &&(i,p,j,q\text{ a square}).
\end{aligned}
```
Sum the eigenvalue equation at a vertex. For $D_i=\mathop{\mathrm{diag}}(M e_i)$,
```math
 \sum_j b_{ij} b_{ij}^t=D_i M^2 D_i
 =49(2D_i-e_ie_i^t)+8M e_ie_i^t M.
```
Using $M^2=49I+8J$ gives
```math
 (4A+I)y+8x+\frac{96}{49}r+\frac{512}{2401}a\mathbf1=0. \tag{1}
```
The following five expressions are zero by tracing $Y$, pairing it with $A$, adding the ordered edge equations, adding the diagonal equations and summing (1), respectively.
```math
\begin{gathered}
\bar y-\bar x-8a/49,\qquad
\bar v-\bar u-112a/49,\qquad
8\bar u-84\bar y-10\bar v,\\
32\bar x-193\bar y+8\bar v-32\cdot841a/49,\qquad
57\bar y+8\bar x+96a/49+99\cdot512a/2401 .
\end{gathered}
```
The determinant in the order $a,\bar x,\bar y,\bar u,\bar v$ is $-20563968/343$. All five quantities vanish individually.

On each nonedge the difference $X-Y$ is an opposite-sign matrix plus $D(y)$, where $D(y)_{ij}=(y_i+y_j)/2$ on nonedges and zero elsewhere. The sum $X+Y$ has equal signs minus $D(y)$ there. On an edge $ij$ with third point $k$ one has
```math
 (LD(y))_{ij}=\tfrac12\big(((A+11I)y)_i+((A+11I)y)_j-2y_k\big),\quad
 [A,D(y)]_{ij}=\tfrac12\big(((A-11I)y)_i-((A-11I)y)_j\big).
```
Use $`L(X-Y)_{ij}=-4(w_i+w_j)/49`$. Subtracting the equations at $ij$ and $ik$ shows $x+(A+11I)y/2+4w/49$ is constant on triangles. It has sum zero and the graph is connected, hence it vanishes. The same edge equation now gives $`\sum_{e\subset ijk}(X-Y)_e=y_i+y_j+y_k`$. Summing the three edge formulas for $`8X_{ij}`$ gives $\sum_{e\subset ijk}Y_e=y_i+y_j+y_k$.

Use $`[A,X+Y]_{ij}=4(w_j-w_i)/49`$. With $b=x+(A-9I)y/2-4w/49=-10y-8w/49$, the weights $`(X+Y)_{ij}+b_i+b_j`$ are constant on each triangle. Their sum and the formula for $8X_{ij}$ give
```math
 X_{ij}=\tfrac12(y_i+y_j)+\tfrac19(b_i+b_j-2b_k),\qquad
 Y_{ij}=\tfrac12(y_i+y_j)-\tfrac49(b_i+b_j-2b_k).
```
Consequently $v-u=-5(14I-A)b/9$. The diagonal of $YM-MX=8MXJ/49$ gives $y-x+2(v-u)=8w/49$. Combining this with (1) yields
```math
 43y+(32M-96I)r/49=0,\qquad
 \left(\tfrac12(A+13I)+\tfrac{100}9(14I-A)\right)y
 +\left(\tfrac{80}9(14I-A)-4I\right)w/49=0.
```
After eliminating $y$, the two multipliers on the $3,-4$ parts of $r$ are $34676/6321,18484/2107$. Both are nonzero and $\bar r=0$. Hence $r=0$, then $y=x=b=0$. In particular $X$ and $Y$ vanish on the diagonal and on edges. Now $Y=\sigma X$ and the earlier splitting applies. The converse follows by the same calculation with $X$ centered and far.
