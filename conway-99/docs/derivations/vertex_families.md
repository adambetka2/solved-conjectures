# Vertex families

[Index and notation](../square_interval.md) · [Current bounds](../../PROOF.md#current-bounds) · [Previous](local_systems.md) · [Next](tensor_relations.md)

Paper calculations from 30 December 2026. Equation labels refer to the full sequence. Check the linked Lean statements for formal coverage.

## Families indexed by vertices

Here is a second way to use the incidence equations. Instead of asking how many columns determine one solution, take a **linear family** of solutions and compare neighboring members. Put $M=\mathrm{squareSpace}(G)$, write $E,F$ for the vertex eigenspaces of $A$ at $3,-4$, and use $u_i=P_E e_i$, $v_i=P_F e_i$ for the projected vertices. Take
```math
 X\in\mathop{\mathrm{Hom}}(E,M),\qquad
 X^i=X(u_i),\qquad B_i=P_F X^i .
```
A solution is mixed since $AX+XA+X=0$, so $B_i=P_F X^i P_E$ and $X^i=B_i+B_i^t$. These conditions follow by restricting the equation to each pair of eigenspaces. The family has $54m$ degrees of freedom. In particular $B_i$ depends linearly on $u_i$.

On unordered edges measure
```math
 g_{ij}=(B_i-B_j)(e_i-e_j)\in F .
```
Write $h_i=B_i e_i$. We first give the **exact dimension of the space defined by three local rules**. A further obstruction may prevent extension to a family $X$.

**Proposition.** The following equations on $g,h$ define a space of dimension $28875$, with $h$ uniquely determined by $g$. They hold for every family as above.
```math
\begin{aligned}
 & h_i(i)=0,\qquad \sum_{j\sim i}g_{ij}=8h_i+\sum_{j\sim i}h_j,\\
 & g_{ij}(i)=g_{ij}(j)=h_i(j)+h_j(i),\\
 & \sum_{\mathrm{cyc}(i,j,k)} \big(g_{ij}(k)-h_i(k)-h_j(k)\big)=0
                   &&(ijk\text{ a triangle}).
\end{aligned}
```

**Proof.** Each $B_i$ is skew on the principal block of every triangle, since $X^i$ is zero there. This gives the diagonal and endpoint equations. In the last sum the terms from a fixed $B_i$ are $`-(B_i)_{kj}-(B_i)_{jk}`$, which cancel. For the first vector equation use both $B_i A=3B_i$ and $\sum_{j\sim i}B_j=3B_i$. The coefficient $14-3-3$ is eight. Thus $h$ is recovered by inverting $8I+A$ on the vertex index.

For the converse dimension count, the restrictions of $F$ to a triangle are onto. In fact the $v_i$ on **two** triangles sharing a vertex are independent. Their Gram submatrix is $1/7$ times $3I-A_{\rm sub}+J/9$. The two triangles have no other cross edges since $N(i)$ is a matching. The largest eigenvalue of their adjacency is $(1+\sqrt{17})/2<3$, by splitting into constants on each of the two pairs and their differences, then using the center equation. This proves independence.

Choose arbitrary $h_i\in F$ with $h_i(i)=0$, giving $99\cdot43$ parameters. Prescribe the two endpoints of $g_{ij}$ by the formula and its third triangle value freely subject to one sum per triangle, yielding $2\cdot231$ more parameters. Lift each triple to a vector of $F$. For these lifts the error in the first vector equation is zero at $i$ because $\sum_{j\sim i}h_i(j)=-4h_i(i)=0$.

For a set $S$, write $`F_S=\{w\in F:w|_S=0\}`$. The allowed corrections to the lifts form the domain of
```math
 \bigoplus_{ij\ \mathrm{edge}} F_{T(ij)}
 \longrightarrow \bigoplus_i F_{\{i\}},
 \qquad w\longmapsto \left(\sum_{j\sim i}w_{ij}\right)_i ,
```
where $T(ij)$ is the unique triangle of $ij$. This map is onto. Indeed a tuple $`a_i\in F_{\{i\}}`$ orthogonal to its range must have $a_i+a_j$ in the span of the three projected vertices of $T(ij)$. Combining the three pairwise sums puts $a_i$ in that span for every triangle through $i$. Two of these spans intersect in just $\mathbb Qv_i$ by independence. As $a_i(i)=0$, we have $a_i=0$. Thus the remaining freedom is $693\cdot41-99\cdot43$. The total is
```math
 99\cdot43+2\cdot231+(693\cdot41-99\cdot43)=28875 .
 \qquad\square
```

Let $\ell$ be the dimension of families giving zero readings and let $d$ be the codimension of the actual readings in this local space. It follows that
```math
 54m=28875+\ell-d,\qquad
 \begin{cases}
  m\le550 &\text{if }\ell\le878,\\
  m\ge450 &\text{if }d\le4575 .
 \end{cases}
```
In the upper test use $54\cdot551=29754$. Both tests are sufficient. In particular the dimension $28875$ alone does not bound $m$ in either direction.

### The kernel as a trilinear form

Let $V_{ij}=B_i e_j$ and $V_{ijk}=V_{ij}(k)$, so $V\in E\otimes E\otimes F$. Then the kernel condition is **exactly**
```math
 V_{ii}=0,\qquad V_{ij}=-V_{ji}\quad(i\sim j).
```
Indeed $g=0$ forces $h=0$ by the first rule, and the rest follows by subtraction. On a triangle with distinct vertices $V_{ijk}$ is alternating in all three indices, since the last two interchange with a minus sign on every edge. Also $\sum_{j\sim i}V_{ij}=0$ at every vertex.

For an additional condition put $R_{ij}=X^i_{ij}$ and $S_{ij}=V_{ij}+V_{ji}$. The matrix $R$ has rows in $E$, is zero on the diagonal and edges, and has zero column sums. Indeed $R_{ij}=V_{iji}$, and the contraction over the first and last indices vanishes by $E\perp F$. Each scalar component of $S$ is a symmetric form in $\mathrm{Sym}^2 E$ vanishing on the diagonal and edges. For a square $iujv$ one has
```math
 S_{ij}(i)=R_{ij},\quad S_{ij}(j)=R_{ji},\quad
 S_{ij}(u)=-R_{uv},\quad S_{ij}(v)=-R_{vu}.
```
For example
```math
 S_{ij}(u)+S_{ju}(i)+S_{ui}(j)
       =X^i_{ju}+X^j_{ui}+X^u_{ij}= -X^u_{uv}
```
and the second and third terms on the left vanish. The kernel conditions concern all tensors in $E\otimes M$, including sums of tensors of rank one.

### An exclusion for every graph

The edge map has **no nonzero decomposable tensor in its kernel**, even after extending scalars to $\mathbb C$. In fact it has a stronger restriction property for one solution.

**Lemma.** Let $T$ be a set of vertices such that $z^t A_{TT} z\le3z^t z$ for all real $z$ on $T$. For $X\in M_{\mathbb C}$ put $B=P_FX$. If $B e_i=0$ outside $T$, then $X=0$.

**Proof.** Each row of $B$ is a $3$-eigenvector supported in $T$. On a connected component $C$ of $G[T]$ on which some row is nonzero, the top eigenvalue is exactly three. Its eigenspace is spanned by a strictly positive real vector $a$ on $C$. To see this, take the absolute value of a real eigenvector, which cannot decrease its quadratic form and so still attains equality. A zero propagates to all neighbors. Subtracting a multiple of this positive vector from any other real eigenvector to obtain a zero at one vertex proves simplicity by the same argument. Apply this to real and imaginary parts.

Consequently $B e_i=a_i w$ on $C$ for a fixed $w\in F_{\mathbb C}$. Vanishing of $X=B+B^t$ on the diagonal gives $w_i=0$ there. Every neighbor $j$ of $C$ outside $C$ is outside $T$. At an edge $ij$ with $i\in C$, vanishing of $X_{ij}$ and $B e_j=0$ now gives $w_j=0$. Thus $w$ is supported away from $C$ with no edges to it.

For any nonempty sets $S_1,S_2$ with no intersections or edges between them, suppose each supports a nonnegative nonzero vector with adjacency quotient at least three. Neither quotient can exceed three. Indeed take a linear combination with total sum zero. Its quotient is the weighted mean of the two quotients with both weights positive, whereas on $\mathbf1^\perp$ adjacency has top eigenvalue three. Here $a$ has quotient three, and if $w$ were nonzero the vector of absolute values $|w|$ would have quotient at least four, since $Aw=-4w$ and all entries of $A$ are nonnegative. This is impossible. Hence there is no such component and $B=0$. $\square$

**Corollary.** For every nonzero $f\in E_{\mathbb C}$, the map
```math
 X\longmapsto
 \left(P_F X(e_i-e_j)\right)_{ij\ \mathrm{edge},\ f_i\ne f_j}
```
is injective on $M_{\mathbb C}$.

**Proof.** Suppose all the displayed vectors vanish. For any row $y$ of $B$, we have $(f_i-f_j)(y_i-y_j)=0$ on every edge. Summing this product over $j\sim i$, and using $Af=3f$, $Ay=3y$, gives
```math
 (8I+A)(f\circ y)=0 ,
```
where $\circ$ denotes coordinatewise multiplication. Thus $y$ vanishes on the support of $f$. Across an edge from this support to its complement the values of $y$ are equal, so $y$ vanishes on its neighbors too.

Put $T=V(G)\setminus N[\mathop{\mathrm{supp}}f]$. If $A_{TT}$ had a vector with quotient above three, its absolute value would also have quotient above three, contradicting the preceding two-set argument with $|f|$ on the first set. The lemma gives $X=0$. Taking $X^i=f_iX$ proves the exclusion. $\square$

## Projected columns at a vertex

There is a separate calculation for a single matrix, using one closed neighborhood. Fix $i$ and use the order $i,N,O$ for $i$, its fourteen neighbors and its 84 nonneighbors. Let $R$ be the adjacency block from $N$ to $O$, and $C$ the adjacency on $O$. Each column of $R$ labels its vertex by the two common neighbors with $i$. They are a nonmatched pair in $N$, and all such pairs occur exactly once.

### A consequence of the outside triangles

For each $a\in N$, the twelve neighbors of $a$ in $O$ come in six pairs $x,y$ with $axy$ a triangle. Let $D_i$ be the graph on $O$ of all these pairs. This is the union of cycles in [the column construction](../archive/column_cycles.md). Write $F_{N[i]}$ for the vectors of $F$ vanishing on the closed neighborhood. Then for any real $z\in F_{N[i]}$,
```math
 \boxed{\quad
 \sum_{xy\in E(D_i)}(z_x-z_y)^2
   = \sum_{T\subset O}\left(\sum_{x\in T}z_x\right)^2
         +\sum_{x\in O} z_x^2 ,
 \quad}
```
where $T$ runs over triangles. Indeed $Cz=-4z$ on $O$. Every vertex of $O$ lies on two edges of $D_i$ and five triangles wholly in $O$. The latter triangles partition the remaining edges of $C$. Thus for their incidence matrix $H$ one has $H^tH=5I+C-A(D_i)$. This proves the identity and shows that the differences on $D_i$ determine $z$.

In particular the [231 rotations](../../lean/Conway99/SquareSplit.lean) alone have image of dimension at least $37$ under $X\mapsto P_F X e_i$. The whole image has dimension at most $43$ because $`(P_FX)_{ii}=0`$. To see the lower estimate, take $`w\in F_{\{i\}}`$ orthogonal to the projected rotation columns. A triangle $axy$ as above has column $\pm(e_x-e_y)$ by [the rotation rule](../../lean/Conway99/TriangleRotation.lean). A triangle through $i$ with other vertices $a,b$ has column $\pm(A+I)(e_a-e_b)$ by the commutator formula. Thus $w$ is constant along $D_i$ and on each of the seven pairs in $N$. The entries on $N$ sum to zero. They give at most six parameters and determine $w$, by applying the boxed identity to the difference of two choices with the same restriction. This proves the lower estimate $43-6$. No extension property of general columns is used.

### The local count for a whole neighborhood

Write $B=P_FX$ and
```math
 K_i=\{X\in M:B e_j=0\text{ for every }j\in N[i]\}.
```
The following estimates are on paper,
```math
 \dim(M/K_i)\le551,\qquad
 X\in K_i\ \Longrightarrow\ X e_i=0,\quad
 X e_a\in E_{N[i]}\quad(a\in N).
```
Here $E_{N[i]}$ also means vanishing on the closed neighborhood. To check the local dimensions, the principal blocks on $N$ of the two projections multiplied by seven are $4I+A_N-2J/11$ and $3I-A_N+J/9$. Both are nonsingular, as is seen on the constants, the centered functions constant on pairs, and the functions antisymmetric on pairs. Hence $\dim E_{N[i]}=40$ and $\dim F_{N[i]}=30$. Vanishing on $N$ implies vanishing at $i$ by the eigenvector equation.

First record $B e_i$, costing at most $43$ parameters. On its kernel put $w_a=B e_a$ for $a\in N$. They sum to zero by $BA=3B$. Each vanishes at $i$ by skew symmetry on edges. Write $Y_{ab}=w_a(b)$ on $N$. The diagonal is zero, the row and column sums are zero, and $Y_{ab}+Y_{ba}=0$ on matched pairs. The skew part is a skew matrix of order fourteen with zero sums, of dimension $\binom{13}2=78$. For each nonmatched pair $a,b$ with corresponding site $x\in O$, the symmetric part satisfies
```math
 Y_{ab}+Y_{ba}=X_{ab}=-X_{ix}.
```
Now $X e_i=B^t e_i\in E_{N[i]}$. This gives at most $40$ more parameters. Once these restrictions are fixed, the differences of two lifts $w_a$ lie in $F_{N[i]}$ and sum to zero, costing at most $13\cdot30$. The total is $43+78+40+390=551$. If all the readings vanish, so does $X e_i$ by the same square rule. Then $X e_a=B^t e_a$ has the required eigenvalue and vanishing entries.

### Which prescriptions have been counted

The local count is exact if one imposes only the conditions used at the center. Specifically take $B=P_FBP_E$ with $X=B+B^t$. Impose the diagonal and edge conditions on the closed neighborhood, and the square conditions at $i$. The dimension of the attainable tuples $(B e_a)_{a\in N[i]}$ under these rules is exactly $551$.

To see this take arbitrary $`h\in F_{\{i\}}`$ and $t\in E$ such that $`t|_N=-h|_N`$. The independent projected coordinates on $N$ allow these choices with $43+40$ parameters. Then $t_i=0$ and $r=h+t$ vanishes on the closed neighborhood. Prescribe $`Y_{ab}+Y_{ba}=-r_x`$ on each nonmatched pair with label $x$, zero on matched pairs and on the diagonal. The row sums of $Y+Y^t$ are $7h_a$ because $`(Ar)_a=-4h_a+3t_a=-7h_a`$. Give the skew part of $Y$ row sums $h_a/2$. This is possible since $`\sum_{a\in N}h_a=0`$, with $78$ free parameters. Thus $Y$ has row sums $4h_a$ and column sums $3h_a$.

Lift each row $Y_{a*}$ to a vector $w_a\in F$, which necessarily has $w_a(i)=-h_a$. The condition $\sum w_a=3h$ can be imposed by correcting one lift in $F_{N[i]}$. There are $390$ parameters left in all the lifts. Define $B$ on $P_Ee_a$ by $w_a$. This prescribes $B e_i=h$ since $3P_Ee_i=\sum_{a\in N}P_Ee_a$. Extend to a map $E\to F$ with $B^t e_i=t$. The extension is possible because evaluation at $i$ is onto on $F$, and already has the required values $-h_a$ on the prescribed basis vectors' images. The resulting local data satisfy all the conditions above. Conversely the tuple recovers $h,Y$, and $r$ by the squares at $i$, hence also $t$. This proves the claimed dimension.

Write $\delta_i$ for the codimension of the tuples that extend to the **full** square space within this local space. Now
```math
 m=551+\dim K_i-\delta_i,\qquad
 450\le m\le550\quad\Longleftrightarrow\quad
 1\le\delta_i-\dim K_i\le101 .
```
The count of $551$ concerns local prescriptions. One must still compare the extensions of those prescriptions to the solutions invisible at the vertex.
