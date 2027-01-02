# Triangle vanishing

[Index and notation](../square_interval.md) · [Current bounds](../../PROOF.md#current-bounds) · [Previous](neighbor_tests.md) · [Next](root_compression.md)

Paper calculations from 30 December 2026. Equation labels refer to the full sequence. Check the linked Lean statements for formal coverage.

## Vanishing on several triangles through a vertex

The following on-paper consequence uses the same $T$ as the [triangle theorem](triangle_columns.md#three-zero-columns-at-once). Choose **any** of its vertices $x$ and write $N=N(x)$. One can find sets $S$ that are unions of two or three triangles through $x$, including $T$. They need not be nested. Write
```math
 Z_S=\{X\in M:X e_i=0\ (i\in S),\ (P_F X)_{N,N}=0\}.
```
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
```math
 \mathop{\mathrm{codim}}\nolimits_{M_T}Z_S\le55+107s.
 \tag{6}
```

### Rotations seen on the new columns

There are $N_0=32-p_T\ge20$ triangles outside the closed neighborhood of $T$, by the [count below](outer_support.md#the-full-neighborhood-of-a-triangle). For the inequality, a prism mate requires one vertex in each of the three wings, and each vertex in a wing can occur at most once by the matchings. The $N_0$ rotations belong to $R_T$. In the site coordinates at $x$, each such triangle consists of three disjoint label pairs among the remaining six axes. Any two of its sites having a label in common would put their edge in two triangles.

Choose $s$ axes uniformly from those six. Each triangle uses at least three axes. Let $t$ count triangles avoiding the chosen axes. By averaging, we can choose the axes so that
```math
 t\le N_0/2 \quad(s=1),\qquad t\le N_0/5 \quad(s=2).
```
Indeed when four axes remain, the probability of retaining three specified axes is $\binom43/\binom63=1/5$.

Order the new labels and assign each of the $N_0-t$ other triangles to its first label. Its rotation vanishes at all earlier columns and contributes a link difference there at the assigned column. For a fixed column these links form a subgraph of its pairing cycles, so the resulting rank is at least three quarters of the number of links. The readings in order thus detect at least $\lceil3(N_0-t)/4\rceil$ rotations. The $t$ remaining rotations still vanish on all columns of $S$.

### Rotations seen on the projected block

For a site $p$ write $r_p=e_i+e_j$ on $N$ for its label pair. A remaining triangle with sites $p,q,r$ gives, up to sign and the factor $1/7$, the following skew matrix on $N$,
```math
 D_{pqr}=(r_p-r_r)\wedge(r_q-r_r),\qquad u\wedge v=uv^t-vu^t .
```
Indeed for its circulation $K$, $P_F[A,K]=-7P_F K P_E$, and the restrictions of the two projections across $N$ and the sites are $-A/7,A/7$. At a label in the pair of $p$, the row of this skew matrix is $\pm(r_q-r_r)^t$. This is a ternary vector of squared length four. For a fixed label its nonzero rows from different triangles are projectively distinct. A proportional row specifies the other two sites, whose edge has a unique triangle.

Any three of these matrices are independent. In a minimal dependence of size at most three, a label cannot occur just once or twice by the row observation. Hence in a three-term dependence all triangles use the same six labels. At any one label the three nonparallel rows would lie in a plane supported on the other five labels. Including both signs contradicts the six-coordinate equality case of the [plane bound](triangle_columns.md#cost-of-the-longer-cycles).

If $t\ge8$, the rank is at least four. Otherwise the span has dimension three, and at most two of the triangles can miss any label that occurs. Each occurring label thus meets at least six triangles. Its rows span three dimensions by the plane bound, so the row map on the span is injective. Consequently every triangle uses that label. All $t$ triangles would use the same six labels.

For six labels, let $d\le15$ count their nonmate pairs. The root, these six labels and the corresponding $d$ sites induce at least
```math
 6+(15-d)+2d+3t=21+d+3t
```
edges. On $7+d$ vertices the adjacency quotient gives average degree at most $3+(7+d)/9$, by separating the indicator into constant and centered parts. At $t\ge8$ this is impossible, since $2(45+d)/(7+d)\ge120/22>3+22/9$.

### Combining the readings

Put $b(t)=\min(t,3)$ for $t<8$ and $b(t)=4$ otherwise. We proved
```math
 \mathop{\mathrm{codim}}\nolimits_{R_T}(R_T\cap Z_S)
 \ \ge\ \left\lceil\frac{3(N_0-t)}4\right\rceil+b(t).
```
For $s=1$ the right side is at least twelve. If $t\ge8$ the two terms are at least eight and four. For $3\le t\le7$ they are at least ten and three, while $t<3$ already gives fourteen from the first term. For $s=2$ the sum is at least fifteen, using $N_0-t\ge16$ for $t\ge3$, and $N_0\ge20$ otherwise.

Subtract the cost (6) from $\dim Q_T\ge m-283$ and add back the rotation rank. This gives the two asserted lower bounds. For the real conclusions, the projections of $S$ are independent on both sides, since the fourteen neighbor projections are independent and the projection of $x$ uses all fourteen with nonzero coefficients. Apply the [real lemma](triangle_columns.md#when-the-witness-can-be-real) with one kernel vector to $B^t$. For five vertices use $(n,a,d_1)=(39,49,33)$ and $h=16$. For seven use $(37,47,36)$ and $h=11$. The binomial coefficients are odd by factoring $(1+z)^{49}$ and $(1+z)^{47}$ modulo two. The available dimensions are at least 17 and 14, respectively. $\square$

## Extension from eight labels

Here is a version involving only the 84 sites at a root. It tests the seven-vertex conclusion just obtained. Fix any three axes there, and take $S$ to consist of their six labels and $x$. No choice of an extremal triangle is necessary for the following calculation.

Use the vertex order $x,N,O_x$ and put
```math
 A=\begin{pmatrix}0&\mathbf1^t&0\\ \mathbf1&P&R\\0&R^t&C\end{pmatrix},
 \qquad
 X=\begin{pmatrix}0&0&0\\0&0&Y^t\\0&Y&Z\end{pmatrix}.
```
Here $P$ exchanges mates and $R$ is the incidence matrix of the fourteen labels with the 84 sites. In this section $R$ denotes incidence only. Let $H=\ker R$, $G_1=RR^t=11I+J-P$. The matrix $G_1$ is invertible. Extension by zero identifies $H$ with $E_{N[x]}\oplus F_{N[x]}$, of dimensions $40,30$ respectively. Indeed $Rz=0$ forces centering, and $RC$ vanishes on $H$ by the quadratic relation for $A$.

### The local data

For $X\in Z_S$, the columns $Y_a$ vanish on the six selected labels in the sense that $Y_a=0$ for those $a$. The others satisfy
```math
 Y_a\in H,\qquad Y\mathbf1=0,\qquad
 Y_a(p)=0\quad(a\in p).
```
For each unselected axis $a,b$ let $P_a,P_b$ be the twelve sites containing each label. There is a perfect matching between these strips from the twelve squares on $ab$. At corresponding sites $p\in P_a,q\in P_b$ impose $Y_b(p)=-Y_a(q)$. The condition $Y\mathbf1=0$ follows from $XA e_x=0$.

These conditions define a space of dimension **358**. For one pair, the values on the opposite strips give eleven parameters, the twelve numbers subject to zero sum. For each of the two columns the remaining sixty entries have twelve prescribed sums. They can always be filled because the twelve-by-sixty incidence matrix has full row rank. This gives $11+2\cdot48=107$ dimensions per pair.

To verify the last subtraction of 70, write $V_i\subset H$ for the image of the sum of the two columns on axis $i$. It contains the entire part of $H$ supported away from the two labels of $i$, by using just one column. Thus any functional on $H$ annihilating $V_i$ has a representative supported on the two strips of $i$. Representatives differ by vectors of the form $h_a+h_b$ on the site $ab$. Suppose a functional annihilates both $V_i,V_j$ with $i\ne j$. The difference of the two representatives is zero on sites avoiding $i,j$. By the odd-cycle argument for the other ten labels, $h$ vanishes there. Subtract the contributions of $h$ on $i$ from the first representative. What remains is supported on the four sites using both $i$ and $j$. Repeating with a third axis $k$ gives a representative on the four sites using $i,k$. The difference is again of the form $h_a+h_b$. It vanishes on sites avoiding $i$, so $h$ vanishes at all labels off $i$, then on $i$ by considering any fourth axis. The two representatives must both be zero. Thus the sum map is onto $H$ already for any three axes. For the four unselected axes the count is $4\cdot107-70=358$.

### Completing the mixed matrix

For any of these local data put
```math
 D=-(C+I)Y-YP,\qquad
 Z=D G_1^{-1}R+R^t G_1^{-1}D^t+Z_0 .
 \tag{7}
```
Here $Z_0$ is any symmetric matrix on $H$ mixed between $E_{N[x]}$ and $F_{N[x]}$, extended by zero on $H^\perp$. There are $40\cdot30=1200$ parameters in $Z_0$.

This construction gives exactly the mixed matrices with the stated local data. Indeed $D$ has columns in $H$ and $D\mathbf1=0$. The $O_x,N$ block of $AX+XA+X$ requires $ZR^t=D$, which fixes $Z$ up to its $H,H$ block. Conversely the matrix in (7) is centered since $R\mathbf1=12\mathbf1$ and $G_1$ preserves constants. The result $L X=AX+XA+X$ vanishes on every column of $N[x]$ by direct multiplication. Since $X$ is centered, $L X$ commutes with $A$ by $A^2+A=12I+2J$. Thus its image lies in $H$. Its restriction to $H,H$ vanishes precisely when $Z_0$ has the stated mixed form. This proves the equivalence. In particular $B_{N,N}=0$ since $RY=0$.

### Remaining equations

On the $1558$ parameters of (7) impose the following linear readings in order.

1. For the sixty nonmatched pairs of sites $p,q\in P_a$ at each label $a$, let $r$ be their other common neighbor. Read $Z_{pq}+Y_a(r)$. These are 840 equations. The neighbor $r$ is a site since two different sites in $P_a$ have no other common label.
2. On each square wholly in $O_x$ read the sum of its two entries of $Z$. There are $2079-84-7\cdot12-840=1071$ such squares. The terms removed concern $x$, a matched pair of labels, or a single label. Two nonmate labels on a square already put $x$ on it.
3. On the common kernel read the edge entries of $Z$ on triangles wholly in $O_x$. This costs at most 197 dimensions.

For the third assertion the square signs now hold everywhere, and the known edges incident to $x$ or a label are zero. Write $d_i=X_{ii}$. At an edge $ij$ with triangle $ijk$, the mixed equation reduces by square cancellation to
```math
 d_i+d_j+X_{ij}+X_{jk}+X_{ki}=0.
```
Hence $d$ is constant on triangles and vanishes by connectedness since $d_x=0$. Triangle sums vanish, so all site edges with a common label are zero as well. The diagonal mixed equations give zero sums on incident edges. The remaining graph on the sites is ten-regular and partitioned into 140 triangles. It is connected. Otherwise a centered vector constant on its components has adjacency quotient ten there. Adding the two-regular links could reduce this by at most two, violating the bound three on centered vectors. On each triangle, edge entries of sum zero give arbitrary incident sums of sum zero on its three vertices. By connectedness these generate all centered site functions. The remaining freedom is $2\cdot140-83=197$, as asserted.

Let $r_S$ be the combined rank, counting each stage on the kernel of its predecessors. By the equivalence above and the vanishing conditions,
```math
 \dim Z_S=1558-r_S,\qquad
 m=2040-r_S-\delta_S,\qquad
 \delta_S=482-\mathop{\mathrm{codim}}\nolimits_M Z_S\ge0.
```
The inequality uses $83+78+3\cdot107=482$ for reading the central column, the skew block on the thirteen-dimensional centered label space and three mate pairs. Thus
```math
 \boxed{450\le m\le550\quad\Longleftrightarrow\quad1490\le r_S+\delta_S\le1590.}
```
In particular 1490 independent equations in this system at any root and three axes suffice for the upper target. Keeping the last rank separate, the first two stages must have combined rank at least $1293-\delta_S$ for that target to hold. The rank estimate is open. The count 358 includes local data that may fail to extend.
