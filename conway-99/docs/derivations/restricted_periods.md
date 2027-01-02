# Restricted periods

[Index and notation](../square_interval.md) · [Current bounds](../../PROOF.md#current-bounds) · [Previous](edge_circulations.md) · [Next](neighbor_tests.md)

Paper calculations from 30 December 2026. Equation labels refer to the full sequence. Check the linked Lean statements for formal coverage.

## Removing columns of periods

There is a second use of the two triangles. This time the auxiliary edge weights are **symmetric** and a single compatibility check over all four pairs of leaves suffices. We obtain a loss of at most three dimensions of periods.

Let $C_0$ be the centered symmetric matrices commuting with $A$, vanishing on the diagonal and edges, and **equal** on opposite square diagonals. Write $\mathcal Z_0$ for the centered symmetric matrices supported on the diagonal and edges, and put
```math
 \widehat C=C_0+L\mathcal Z_0,\qquad
 \widehat H=L\mathcal Z_0,\qquad LZ=AZ+ZA+Z.
```
Every member of $\widehat C$ commutes with $A$ by the adjacency equation. On a nonedge $LZ$ is the sum of the four side weights of the square. For $Z\in\mathcal Z_0$ the diagonal of $LZ$ is minus the diagonal of $Z$. On an edge $ij$ of a triangle $T$,
```math
 (LZ)_{ij}=Z_{ii}+Z_{jj}+\lambda_T,\qquad
 \lambda_T=\sum_{uv\text{ edge of }T}Z_{uv}.
```
Hence $C_0\cap\widehat H$ consists of the shifts of thin edge weights, those of sum zero at vertices and triangles. Thus $\widehat C/\widehat H$ is the [period quotient](../archive/balanced_periods.md) of dimension $p=m+k-298$. In particular the quotient removes the diagonal and edge freedoms that were added.

**Theorem on paper.** For any triangle the entire quotient has representatives vanishing on the three columns. For every $S$ consisting of two triangles through one vertex, write $\widehat Q_S$ for the quotient image of representatives vanishing on $S$. Then
```math
 \boxed{p-3\le\dim\widehat Q_S\le p .}
```

For a single triangle start with $X\in C_0$ and use the proof of [the circulation construction](edge_circulations.md#any-triangle), making the weights symmetric. The matched prescriptions now agree without a minus sign. Transfers at an exterior point still change the two private row sums by opposite amounts. At the end take the diagonal on $O$ to center $Z$, since it does not affect the specified columns of $LZ$.

For two triangles use $x,I,J,P_i,D,O,H_{ab},f,j,g,e$ from [the five-vertex construction](edge_circulations.md#two-triangles-through-a-vertex). Put $\mathscr H=\bigcup_{a\in I,b\in J}H_{ab}$ on the forty private **leaf** points and write $h$ for its component count. We will control the cost by $h$, with a correction depending on the paths in the four separate graphs.

### Prescribing the entries at the center

Start with $X\in C_0$. We seek $Z$ as above with $`(LZ)_{it}=X_{it}`$ for $i\in S$. In each step $Z$ denotes the partly assigned matrix, with remaining weights to be filled. Set the diagonal to zero at $S$ and put weight $c$ on the edge in $I$, $-c$ on the edge in $J$, and $-c/2,+c/2$ on the edges from $x$ to $I,J$ respectively. This gives zero sums on the central triangles and at $x$. Set the edges from $x$ to $P_x$ to zero. On the edges from the two leaves to $d=d_{ab}$ prescribe
```math
 Z_{ad}+Z_{bd}=X_{ab},\qquad Z_{ad}-Z_{bd}=\eta_d .
```
Here $a\in I,b\in J$, and this order is retained in defining $\eta$. Complete the row sums at the leaves to zero by choosing $Z_{ip}$ on private points $p\in P_i$. Thus one can still vary these ten weights by an arbitrary vector of sum zero per leaf. All entries on $S\times S$ and from $x$ to $D$ are correct.

For triangles through one vertex of $S$ choose the remaining edge for triangle sum zero. The only exception allowed is when $g=1$, in which case use a common triangle sum $\lambda$ on the four triangles containing an edge of $D$. Set the diagonal to zero on all private points and to $-\lambda$ on $D$, taking $\lambda=0$ if $g=0$. This gives the prescribed edge entries of $LZ$ incident with $S$. The edge formula used here does not require the unfinished row sums to vanish. The diagonal entries of $LZ$ at $S$ are already zero by the row sums there.

For the matching edges from $P_x$ to a private leaf set, and between mate wings, fill their weights by the sums around the corresponding squares. As before, consistency under reversing a match follows from the sign rule, here with equal entries. At the exceptional matches the following equations remain.

* For an edge $dd'$ with $d=d_{ab},d'=d_{\bar a b}$ the required value is
```math
 X_{\bar a,d}=c+\lambda+\eta_d+\eta_{d'}.
```
For an edge from $d$ to $d_{a\bar b}$ it is $X_{\bar b,d}=-c+\lambda-\eta_d-\eta_{d_{a\bar b}}$.
* For a diagonal edge $d d'$ with $d'=d_{\bar a\bar b}$ its two prescriptions agree precisely when
```math
 X_{\bar a,d}-X_{\bar b,d}=2c+\eta_d+\eta_{d'} .
```
* At any $o\in O$ take the remaining weights from its private and double neighbors by the supplier equations in step 3 of (G), subtracting the already chosen edges from $S$. If it sees all of $D$, the single required compatibility is
```math
 \sum_{a\in I}X_{ao}-\sum_{b\in J}X_{bo}=\sum_{d\in D}\eta_d .
```

These equations are always soluble. For $f>0$ we have $j=e=0$. With fewer than four edges the pair sums on a forest are independent. In the four-cycle the only consistency relation is equality of the two sums on opposite edge pairs after solving for $\eta_d+\eta_{d'}$. The parameter $\lambda$ has opposite signs on the two pairs, so this fixes it and the pair sums can be realized. For $f=0$ there are only disjoint diagonal pairs and possibly the total sum. If both pairs and the total are prescribed, vary $c$ to make the two pair sums add to the total. The leaf row sums can always be completed again. This proves that none of these exceptional matches costs a dimension.

### A single graph for the four pairs

The residual equations for each $a,b$ on the unassigned edges of $H_{ab}$ are now unsigned demands at their two endpoints. Use the difference of the sums on its two sides as the component condition. As in (G), the total difference is zero, this time by commutation. More explicitly, $X-LZ$ commutes with $A$ on the entry $ab$ even before centering away from $S$, because $[A,LZ]=2[J,Z]$ and both row sums of $Z$ at $a,b$ vanish. All the demands at double points have been met.

Changing the ten weights from $a$ to $P_a$ by a sum-zero vector $u$ changes the component conditions in both graphs at $a$ by the signed sums of $2u_p$ on the components. To see the coefficient, each $p$ has two contacts with $U_b$. A private contact $q$ changes the side weight contribution to $`(LZ)_{a q}`$ by $u_p$. A contact with $`d_{ab}`$ changes $Z_{p,d_{ab}}$ by $-u_p$ by the triangle sum. A contact with $d_{\bar a b}$ changes $Z_{p,d_{\bar a b}}$ by $-u_p$ by its match at $\bar a,p$. In both latter cases the change is read on the other side of the component difference. This proves the coefficient including possible isolated vertices. The same calculation holds at $b$ with reversed sign. These variations preserve all exceptional equations above. Private suppliers at $O$ may be retaken after the variations.

Here is a bound for the dimension left by these adjustments. A functional on the demands amounts to a function $w_{ab}$ constant on each component of $H_{ab}$, modulo constants on the whole pair. To annihilate every private adjustment, the two functions incident at each leaf must add to a constant on its ten points. Shift each $w_{ab}$ by a constant so that these sums are zero at three of the four leaves. This is possible by solving along the four-cycle of leaf names. The fourth sum is then a scalar $t$. If $t=0$, alternating the signs of the four functions gives one function constant on each component of $\mathscr H$, modulo a global constant. Thus the remaining cost is at most $h-1$, with at most one extra condition if $t\ne0$ is possible.

To see when this extra condition can occur, order the leaf names cyclically, alternating the axes. At a private point record the value of the function on the forward pair. Passing across an edge to the next leaf changes this value to its negative, plus the leaf sum at the new point. Four consecutive forward steps thus translate the value by $t$ or $-t$. Any closed walk with nonzero winding around the four leaf names forces $t=0$. Reversing a step uses the inverse transformation, proving this for walks with either direction of traversal.

### The number of components

For a component of $\mathscr H$ let $n$ count its points and $s$ count all its path components in the four separate pair graphs, including isolated points in those graphs. Then
```math
 2s=\sum_{p\ \text{in the component}}(4-\deg_{\mathscr H}p),\qquad
 \sum s=8-2f-2j .
```
No point is isolated in $\mathscr H$. A private point at $a$ loses at most one of its four contacts to its mate in $D_a$ and at most two to double points with subscript $\bar a$. There is also no component consisting of a single edge $p q$ with $p\in P_a,q\in P_b$. Both ends would need to lose all three contacts. They would both see $d_{\bar a\bar b}$. Then $p$ could not see $d_{a\bar b}$ since $q$ sees it and the edge has only one common neighbor. Likewise $q$ could not see $d_{\bar a b}$. They would therefore both see $d_{ab}$, a contradiction.

Each component meets at least three leaf sets. In fact if it meets only $P_a,P_b$, the two other pair graphs meeting these sets each lose two contacts per point in the component on the occupied side, with at most two lost on that side in the entire graph. That would give a single edge. Consequently each of the four pair graphs has vertices in the component. A pair with no path there must use at least three vertices on each side for a cycle. Therefore
```math
 n+\tfrac94s\ge12 .
```
For $s\le1$ at least three pairs have cycles, covering all four leaf names with at least three points each. For $s=2$ two such pairs cover at least three names. For $s=3$ there is still a cycle of length at least six. For $s\ge4$ use $n\ge3$. Summing gives $12h\le40+18=58$, hence $h\le4$.

If $t\ne0$ is possible then each component lifts to a graph on integer levels, with levels reducing modulo four to the leaf names and forward steps adding one. This follows by assigning levels along paths, since every closed walk has zero winding. Each nontrivial component loses at least two contacts at its lowest level and two at its highest, so $s\ge2$. Equality requires a single point at each extreme, all other contacts present. If there are intermediate levels the neighbors of the bottom point cannot have two contacts to that single point. With just two levels the component would be a single edge. So $s\ge3$, whence $h\le2$. In particular the cost in all cases is at most three. In the grid case $s=0$ everywhere, so $h\le3$ and the cost is at most two.

After setting the component sums correctly, solve the unsigned edge demands on each bipartite component. To center $Z$, let $r=Z\mathbf1$. At this stage $r_i=0$ on $S$, and $(A+15I)r=(LZ)\mathbf1$ vanishes there by the prescribed columns. The sum of $r$ on each $U_i$ is therefore zero. The same transfers through $O$ as in (G) kill the sums at double points first and then at private points. Symmetry does not change the transfer between two private points since the two weights are varied by opposite amounts at their common exterior neighbor. In the grid case it costs at most one further condition by the [spanning tree argument](edge_circulations.md#rotations-preserving-the-central-block). Finally use the exterior diagonal to set all remaining row sums to zero. This proves the theorem. $\square$

The implication for the two targets, for every $S$ in the theorem, is
```math
 298+\dim\widehat Q_S-k\ \le\ m\ \le\
 301+\dim\widehat Q_S-k .
```
Thus $m\ge551$ forces $\dim\widehat Q_S\ge250+k$, and $m\le449$ forces $\dim\widehat Q_S\le151+k$. The representatives in this result need not have zero entries on edges away from $S$. The two thresholds do not settle either test.

## A test for the lower bound at the same triangle

A one-sided version of the mixed equation has more solutions for dimension reasons. We use the [positive block calculation](../archive/edge_readings.md#reading-one-eigenspace-first), with extra column conditions on **both** the matrix and its remaining diagonal block. Define
```math
 \mathcal B=\{X\in D:P_E X P_E=0\},\qquad
 Y(X)=P_F X P_F,\qquad
 n_+=\dim\mathcal B-595 .
```
Here $n_+\ge0$. There are 2079 signs and at most $\binom{55}2-1=1484$ independent equations, because $\langle X,P_E\rangle=0$ on $D$. Every $X\in\mathcal B$ is centered. Indeed $\mathop{\mathrm{diag}}(AXA)=-2X\mathbf1$ by summing the opposite diagonals at each vertex. Taking the diagonal of $49P_E X P_E$ then gives $(19I+2A)X\mathbf1=0$, whose coefficient is invertible. Therefore
```math
 LX=-7Y(X),\qquad Y(X)\in\mathcal F_0
   =\{Y=Y^t:AY=-4Y,\ Y_{ij}=0\text{ on the diagonal and edges}\}.
```
The zeros follow by cancellation of the opposite entries in $LX$ at every edge. Also $\ker(Y|_{\mathcal B})=M$.

For a triangle $T$ put
```math
 \mathcal B(T)=\{X\in\mathcal B:X e_i=Y(X)e_i=0\ (i\in T)\},\qquad
 \nu_T=\dim Y(\mathcal B(T)).
```
The two sets of zero columns say equivalently that $X$ kills $e_i$ and $Ae_i$ for each $i\in T$. In particular these matrices kill the three wing indicators as well. Unlike $X$, the matrix $Y(X)$ need not have opposite signs across squares.

**Theorem on paper.** The triangle selected in the [triangle theorem](triangle_columns.md#three-zero-columns-at-once) can be taken to satisfy
```math
 \boxed{m\ge453+n_+-\nu_T.}
```
In particular $\nu_T\le3+n_+$ at this triangle would give the lower target. If $m\le449$, at least $4+n_+$ linearly independent negative blocks survive **with lifts having the same three zero columns**. Only this implication is established.

**Proof.** The column cost in $\mathcal B$ at any triangle is at most 213 since the three readings use only signs and centering. Each $Y e_i$ belongs to $F_{N[i]}$, of dimension 30. Thus
```math
 \dim\mathcal B(T)\ge595+n_+-213-90=292+n_+,\qquad
 \dim M_T=\dim\mathcal B(T)-\nu_T .
```
In the triangle proof every upper estimate for $\lambda_T$ used the rank cap 213 on $M$. The proof in fact gives $213-\mathop{\mathrm{codim}}\nolimits_R R_T\le52$ for the selected triangle. Hence $\mathop{\mathrm{codim}}\nolimits_M M_T\ge161$ there. Adding proves the bound. $\square$

The precise balance at the selected $T$ uses the nonnegative numbers
```math
 a_T=\dim\mathcal B(T)-292-n_+,\qquad
 b_T=213-\mathop{\mathrm{codim}}\nolimits_M M_T\le52 .
```
Then
```math
 m=505+n_++a_T-\nu_T-b_T,\qquad
 450\le m\le550\iff -45\le\nu_T+b_T-a_T-n_+\le55 .
```
The lower test discarded both $a_T$ and $52-b_T$. It does not assume surjectivity of the column maps.

If $m\le449$, we can also prescribe two homogeneous linear equations on $Y$ and still obtain a nonzero **real** $Y=Y(X)$ in this family with at most twenty positive and at most twenty negative eigenvalues. On $F_T$ the matrices have order 41. Choose a real two-plane of surviving matrices and join one member of its unit circle to its negative along the circle. The middle eigenvalue is continuous by the min-max characterization and changes sign or is already zero. The resulting block has rank at most forty. This statement concerns the symmetric negative block, independently of the real rank bound for the rectangular mixed block.

### A second necessary condition for failure of the lower target

Without asking the lift $X$ to vanish on $T$, one can force more zeros on $Y$. Let $I_-=Y(\mathcal B)$. If $m\le449$, then $\dim I_-\ge146+n_+$. At **every** $x$ and every triangle $T$ through it,
```math
 \dim\{Y\in I_-:Y_{N[x],N[x]}=0,\ Y e_i=0\ (i\in T)\}\ \ge\ 8+n_+ .
```
At **every pair** $x,y$ there are at least $6+n_+$ independent members vanishing on both principal blocks $N[x],N[y]$.

To check the count, the block on $N[x]$ of any $Y\in\mathcal F_0$ is given by 84 entries on nonmate pairs. Their fourteen sums vanish by $AY=-4Y$ on the edges at $x$. These sums are independent by connectedness and an odd cycle, giving a cost of 70. This proves the assertion for two neighborhoods. After imposing one block, killing $Y e_x$ costs at most 30. Each of the two remaining columns at $`a\in T\setminus\{x\}`$ lies in $F_{N[x]\cup N[a]}$, of dimension 19. Thus the cost is at most $70+30+2\cdot19=138$.

For the last dimension, the 27 vertices of $N[x]\cup N[a]$ are $T$ and the two wings $U_x,U_a$. A vector $w$ supported there and orthogonal to $F$ satisfies $(3I-A+J/9)w=0$. On the two wings, projection to the subspace centered on each wing removes all terms from $T$ and $J$. Their induced adjacency has degree two and preserves this subspace. Thus the centered part of $w$ there is zero. At an exterior vertex of $T$, the adjacency sum is twice the sum of the two wing constants. At a vertex of the third wing it is the sum of those two constants plus the entry on the third root. Comparing fixes that entry. More directly, subtract multiples of $(4I+A)e_x,(4I+A)e_a$, both orthogonal to $F$, to kill the constant entries on the two wings. A vector remaining on $T$ alone must vanish by independence of its negative projections. The kernel therefore has dimension two, the projection rank is 25 and the vanishing space has dimension $44-25=19$.

### Real ranks on the lower side

In [Friedland and Krattenthaler, §1, (1.4)–(1.5) and Theorem 3.1](https://www.sciencedirect.com/science/article/pii/S0024379507001693), the symmetric rank locus of corank $q$ in order $n$ has odd degree if $n\equiv\pm q\bmod 2^{\lceil\log_2(2q)\rceil}$. In that case any real space of dimension greater than $\binom{q+1}2$ contains a nonzero matrix of corank at least $q$. We apply this to the negative blocks, which are symmetric.

If $m\le449$, choose **any** triangle $T$. Requiring $Y e_i=0$ on $T$ leaves at least $146+n_+-90=56+n_+$ dimensions in $I_-$. Restrict to $F_T$ and use $n=41,q=9$. Then $41-9=32$ and the threshold is 46. So a real $Y\ne0$ of rank at most **32** exists even after $10+n_+$ further homogeneous linear equations. Here the lift need not have zero columns on $T$.

A different choice allows a pinned lift. For **any** edge $xy$, require $Y e_x=Y e_y=0$ and require a lift $X$ with $X e_x=0$. The latter costs at most twenty more dimensions, since a column of the lift is centered on 84 sites and the rotations account for at least 63 of those dimensions. Thus we still have $66+n_+$ dimensions, and $n=42,q=10$ needs just 56. This gives rank at most 32 with the same allowance of further equations and with $X e_x=0$. In particular the resulting $Y$ has $12$ or more independent null vectors in $F$, and $X$ kills both $e_x$ and $Ae_x$.

There is also a mixed block test independent of the value of $m$. For the selected triangle with rotation rank at least 161,
```math
 \dim(\mathcal B(T)/R_T)\ge292+n_+-(231-161)=222+n_+ .
```
Choose any real complement and apply the [real lemma](triangle_columns.md#when-the-witness-can-be-real) to $B^t:F_T\to E_T$ for $B=P_F X P_E$. If the map from the complement to these blocks has a kernel, a nonzero kernel element already works. Otherwise use $k=10$, $d_i=28,32,33,\ldots,40$. The index is $h=203$. Row 28 modulo two picks out $b_9$ and the last nine rows are triangular on $b_0,\dots,b_8$ in the notation of the lemma. This forces a nonrotation $X\in\mathcal B(T)$ with $\mathop{\mathrm{rank}} B\le31$, even with $18+n_+$ further homogeneous linear equations on $X$. It may have $Y\ne0$. Proving this last block vanishes is a separate issue from finding the small mixed rank.

### Independent positive forms from grids

Write $g$ for the number of grids. The one-sided dimension obeys
```math
 \boxed{n_+\ge g.}
```
This is a statement about $\mathcal B$ before the negative block is imposed. That distinction matters for the lower bound on $m$.

For a grid $D_0$ let $v$ be its indicator, $\phi=v-\mathbf1/11$. By [grid closure](../archive/grid_tests.md), $Av=3v+\mathbf1$, and $v_i v_j$ is equal on opposite diagonals. Use the pure positive form
```math
 Z_{D_0}=\phi\phi^t-\frac{49}{25}P_E\mathop{\mathrm{diag}}(v) P_E .
```
On a nonedge $ij$ with opposite $u w$ its entry is
```math
 v_i v_j-\frac{v_i+v_j+v_u+v_w}{25}+\frac3{275},
```
and its diagonal is $4v_i/25-8/275$. Both formulas follow by expanding $7P_E=4I+A-2J/11$. Hence it annihilates $D$ under entrywise pairing. The dimension of all pure positive forms annihilating $D$ is $1485-(2079-\dim\mathcal B)=1+n_+$. It includes the projector $P_E$.

Suppose $\sum c_{D_0}Z_{D_0}$ is a multiple of $P_E$. The diagonal formula makes $\sum c_{D_0}v_{D_0}$ constant. Therefore $\sum c_{D_0}v_{D_0,i}v_{D_0,j}$ is constant over nonedges. A nonedge belongs to at most one grid, as distinct grids intersect in at most a point or triangle. Some nonedge belongs to no grid. Otherwise every cell at every root is a grid, contrary to the [packing argument](triangle_columns.md#excluding-six-grids-everywhere). Thus the constant is zero. Evaluating at a nonedge of each grid gives $c_{D_0}=0$, proving the assertion.

### Five zero columns of the lift

Call $\widetilde X=X-[A,W]$ an extended lift of $Y=Y(X)$ when $X\in\mathcal B$ and $W$ is an edge circulation. It has $P_E\widetilde X P_E=0$, $P_F\widetilde X P_F=Y$, and $L\widetilde X=-7Y$. Allowing edge entries preserves both pure blocks. Use $`S=\{x\}\cup I\cup J`$ as in the [two-triangle construction](edge_circulations.md#two-triangles-through-a-vertex). Define $I_-(S)$ to consist of $Y\in I_-$ with an extended lift vanishing on columns $S$.

**Proposition.** If the lower target fails, then at every such $S$
```math
 \dim I_-(S)\ge134+n_+\ge134+g.
```
Moreover for $`T=\{x\}\cup I`$ and $b\in J$ we have the following simultaneous bounds.

| Additional zeros on $Y$ | Dimension remaining in $I_-(S)$ at least |
|---|---:|
| Columns $T$ | $48+n_+$ |
| Columns $`T\cup\{b\}`$ | $20+n_+$ |
| Columns $S$ | $n_+-8$ |

To prove this choose a linear lift in $\mathcal B$. For the construction to work, first require $Y_{ab}=0$ at the four pairs $a\in I,b\in J$. This is necessary, since a symmetric matrix with zero columns on $S$ has zero $L$-image on $S\times S$. It suffices for the use of $`(LX)_{ab}=0`$ in step 2 of (G). All the other steps including [the sharpening](edge_circulations.md#rotations-preserving-the-central-block) need only the signs, original edge and diagonal zeros and centering. Hence an additional cost of at most eight suffices. Subtracting these twelve conditions from $`146+n_+`$ proves the first assertion.

For the table impose the desired zeros of $Y$ first. The three columns on $T$ cost at most 90, automatically including all four entries across $I,J$. A further column at $b$ costs at most 28 since it belongs to $F_{N[b]}$ and vanishes on the two nonneighbors $I$. Indeed the corresponding evaluations are independent on $F_{N[b]}$. To check this, view the members of $I$ as sites at $b$. On all sites the principal projector to $F$ has matrix $(3I-C+J/9)/7$ with $C$ the site adjacency. For the subspace $F_{N[b]}$ one must also remove the part coming from the fourteen labels. The following direct calculation checks that this removal leaves independence.

Multiply the projector throughout by seven. The label block is $K=3I-P+J/9\ge2I$ for the matching $P$. The two columns of the label-to-site block $Q$ have squared length $2-4/9+14/81=140/81$ each. The two-site principal matrix is at least $2I$. Subtracting $Q^tK^{-1}Q$ lowers it by at most $140/81$ times the identity, by Cauchy's inequality. This is precisely the removal in question since the projection of the root lies in the span of the label projections. This proves independence. The other leaf on the second axis costs at most 28 as well. Finally subtract eight for the lift. The bound for $`T\cup\{b\}`$ is therefore $146+n_+-90-28-8=20+n_+$.

The table concerns the extended lift, and each row refers to its own subspace. At a single triangle with no other columns prescribed for the lift, there is no further cost by [the triangle construction](edge_circulations.md#any-triangle). Thus in the first real rank test above one can require the extended lift to vanish on $T$ as well. For the five-column lift with no additional columns required of $Y$, take $n=44,q=12$ in the same parity test. This gives a nonzero real $Y$ of rank at most **32** even with $55+n_+$ extra homogeneous linear conditions. Over $\mathbb C$ one can instead force rank at most **29**, since symmetric forms with kernel dimension at least fifteen have codimension $15\cdot16/2=120$ in order 44.
