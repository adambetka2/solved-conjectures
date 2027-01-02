# Fringe equations

[Index and notation](../square_interval.md) · [Current bounds](../../PROOF.md#current-bounds) · [Previous](outer_support.md) · [Next](positive_forms.md)

Paper calculations from 30 December 2026. Equation labels refer to the full sequence. Check the linked Lean statements for formal coverage.

## Testing the equations on 39 vertices

The rank $a$ above is defined on solutions of the full system. Here is a different test, defined directly on the **2079 independent square variables**. It uses $W=T\cup U$, the triangle and its 36 neighbors. Write $c$ for the number of components on $U$, $r=7+c$ and $Y=LX$.

Choose 18 vertices $D_E\subset O$ forming a basis of evaluations on $E^o$. Choose $s$ vertices $D_F\subset O$ giving independent evaluations on $F^o$, with $0\le s\le r-3$. The [dimensions](../archive/outer_modes.md) guarantee these choices. Overlap between the two sets is allowed. For every signed square matrix $X\in D$, impose
```math
 \begin{aligned}
 Y e_i &=0 && (i\in W),\\
 ((A+4I)Y)_{ij}&=0 &&(i,j\in D_E,\ i<j),\\
 Y e_i&=0 &&(i\in D_F).
 \end{aligned} \tag{O2}
```
After the 39 columns there are just 153 scalar checks in the middle line. The final line is optional. Let $h$ be the nullity of (O2). Let $a'$ be the rank of the restriction to the 36 columns on $U$ on this **partial** kernel.

**Theorem on paper.** Uniformly in the triangle and the choices,
```math
 \boxed{h-\binom{r-s-2}{2}\le m\le h,\qquad
       a'-\binom{r-s-2}{2}\le m\le a'+16+3c .} \tag{O3}
```
For example $s=c-1$ requires at most five further columns and gives $h-15\le m\le h$. Writing $b'=2079-h$ for the rank of (O2), it would suffice to prove
```math
 1529\le b'\le1614
 \qquad\text{or}\qquad
 465\le a'\le534-3c
```
at one triangle. With no additional columns the error in using $h$ as an upper estimate is at most $15,21,28,36,45,55$ for $c=1,\ldots,6$, respectively. These are bounds on the error. Neither of the displayed rank intervals has been proved.

**Reduction to a far negative form.** For $X\in D$ the matrix $Y$ is zero on edges and the diagonal by cancellation on the squares. Also
```math
 [A,Y]=2(JX-XJ).
```
If the first line of (O2) holds, every row of this commutator on $T$ vanishes because all neighbors of $T$ belong to $W$. Therefore $X\mathbf1$ is constant. Its sum is zero by the opposite signs, so $X$ and $Y$ are centered and $Y$ commutes with $A$. In particular the image of $Y$ is invariant and contained in $E^o\oplus F^o$. The matrix $(A+4I)Y=7P_E Y$ is symmetric with image in $E^o$ and has zero diagonal since $Y$ vanishes at all close pairs. Therefore its whole block on $D_E$ vanishes after the second line of (O2). By the choice of evaluations this kills the entire matrix. It follows that $Y$ is a symmetric far form with image in $F^o$ vanishing on the $s$ chosen vertices. The ambient space for its image has dimension $r-s$. Also $X$ now belongs to [the one-sided space](restricted_periods.md#a-test-for-the-lower-bound-at-the-same-triangle) $\mathcal B$.

**Small ranks.** In any complex subspace $H\subseteq F$ of dimension $d\ge3$, the symmetric far matrices with image in $H$ have dimension at most $\binom{d-2}{2}$. To see this, first note that the support of a nonzero $-4$ eigenvector is connected. Otherwise each of two anticomplete connected components of the support has adjacency eigenvalue $-4$ by restriction. Each then has maximum adjacency eigenvalue at least four, for instance by taking absolute values. Their top vectors span a plane of adjacency quotient at least four. A centered vector in that plane contradicts the upper bound three. The same connectivity holds for the set of nonzero rows of a symmetric matrix with image in $F$, by taking a generic linear combination of its columns.

For a nonzero symmetric form of rank $k$ write its entries as $(z_i,z_j)$ with the $z_i$ spanning a nondegenerate complex symmetric space of dimension $k$. Each $z_i$ is isotropic and adjacent vectors are orthogonal. For $k\le3$ a totally isotropic subspace has dimension at most one, since it lies in its own orthogonal complement. Thus adjacent nonzero vectors are proportional. By connectivity all the nonzero vectors are proportional, impossible since they span the nondegenerate space. This excludes ranks one through three.

In symmetric order $d$, the complex rank-at-most-three cone has dimension at least $6+3(d-3)$ by using an invertible symmetric leading block of size three, arbitrary entries in the first three rows to its right, and vanishing Schur complement. Its codimension is therefore at most $\binom{d-2}{2}$. The [projective dimension theorem](https://www.sciencedirect.com/science/article/pii/S0024379507001693) now gives the dimension bound, since the linear space intersects this cone only at zero. Complexification preserves the ranks of the rational linear systems.

**Counting the two kernels.** The kernel of $X\mapsto Y$ on (O2) is exactly $M$. Applying the preceding bound with $d=r-s$ proves the first inequality of (O3), including $m\le h$. For the second, $a'\le h$ gives the lower side. Since $M$ is a subspace of the partial kernel, the rank $a$ on $M$ is at most $a'$. The [column support theorem](outer_support.md#matrices-supported-outside-a-triangle) applied on $M$ gives $m\le a+16+3c$. This proves (O3). $\square$

The use of the full equation in that last application matters. A zero column of a partial solution need not be known to force the corresponding row of $P_F X$ to vanish. The estimates require no such implication on the partial space.
