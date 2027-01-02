# Root compression

[Index and notation](../square_interval.md) · [Current bounds](../../PROOF.md#current-bounds) · [Previous](triangle_vanishing.md) · [Next](commuting_pairs.md)

Paper calculations from 30 December 2026. Equation labels refer to the full sequence. Check the linked Lean statements for formal coverage.

## Compression onto the 84 sites

We next use (7) to study the full compression $\rho_{N[x]}$ to $E_{N[x]}\times F_{N[x]}$. This is a $40$ by $30$ block. Its vanishing means $Z_0=0$ in (7) when the matrix is in the domain of that formula. It does **not** require the site entries $Z$ to vanish.

**Theorem on paper.** For every vertex $x$,
```math
 \boxed{\dim\ker(\rho_{N[x]}|_M)\le309,\qquad
 \dim(\rho_{N[x]}M/\rho_{N[x]}R)\ge m-533.}
```
In the quotient on this line $R$ denotes the rotation space. Thus $m\ge551$ forces at least eighteen independent compressed classes at every root. It also forces a rank of at least eight for compression of $Z_S$ for **any** three axes in [the eight-label construction](triangle_vanishing.md#extension-from-eight-labels). These are different conclusions since the latter rank is before quotienting.

### The two sets of readings

Use the notation of (7), with $R$ now the label-to-site incidence. Inside the kernel first prescribe $Xe_x=0$ at cost at most 83. Next require $RY=0$, costing at most 78. Indeed the $N,N$ block is now zero, so the mixed equation there makes $RY$ skew. Its row sums vanish by $Y\mathbf1=0$. We can now use (7), whose derivation is valid with all labels active. Alternatively, start with $Z_S$ for a choice of full axes and pay neither cost. Let the active labels be the remaining $2l$ labels, consisting of $l$ full axes.

Put $Q=DG_1^{-1}$. On this kernel,
```math
 Q\mathbf1=0,\quad RQ=0,\quad Z=QR+R^tQ^t,\quad
 Y=QP-CQ .
 \tag{C1}
```
For the last equality multiply by $G_1$, use $C^2+C=12I$ on $H$, and note $(C^2+C-I)Y-YP=YG_1$. All inactive columns of $Q$ vanish since $Y$ is zero there, $P$ preserves the active labels and $D\mathbf1=0$.

For a site $ab$ read $g_{ab}=Q_a(ab)$, where $Q_a$ is column $a$. The formula for $Z$ and its zero diagonal give $g_{ab}=-g_{ba}$. Thus only nonmate pairs of active labels matter. The sums at each label vanish by $RQ=0$. Setting these entries to zero costs at most
```math
 \binom{2l}2-l-(2l-1)=2l^2-4l+1\qquad(l\ge2)
```
by connectedness of the graph of nonmate pairs. Next set $Y_a$ to zero on $K_{\bar a}$, at cost at most $11l$ by the matching and the zero sum on each strip. The original edges already give $Y_a=0$ on $K_a$.

### What these readings miss

Write $D'$ for the sum of squares of $Q_a(o)$ over $o\in O_a$, and $B'$ for the sum over $o\in K_{\bar a}$, in both cases summed over labels. Since all $g_{ab}$ vanish, these account for the entire squared norm of $Q$.

The opposite sign equation for $a,o$ as in (L1) now reads
```math
 (C Q_a)(o)=Q_{\bar a}(o)+Q_{b'}(q)+Q_{c'}(p),
 \qquad p=ab',\quad q=ac'.
```
On $K_a$ the column $C Q_a$ is $Q_{\bar a}$ by (C1), and on $K_{\bar a}$ it is zero by the two sets of readings. The occurrence count in (L1) and Cauchy's inequality give
```math
 9(D'+B')\le\sum_a\|CQ_a\|^2
   \le B'+3(D'+2D'+B')=9D'+4B'.
```
The first inequality uses the two eigenvalues on $H$. Hence $B'=0$, and each $Q_a$ lies in the eigenspace at three. Equality requires the three terms on the right of the ordinary square equation to agree. Since $C Q_a=3Q_a$, they also equal $Q_a(o)$. As in [the triple argument](neighbor_tests.md#the-remaining-coefficients-at-eigenvalue-minus-four), the entries of $Q$ are thus given by a symmetric function on triples of the $l$ active axes with all pair sums zero. The opposite sign has changed the value at the other diagonal but the symmetry and the pair sums are unchanged. By (C1) this determines the matrix.

### Excluding the last fourteen parameters

We show that $t$ in the preceding calculation is zero. This uses the **zero edge entries** of the original space $M$ and the eigenvalue **three** of the vectors $Q_a$. The corresponding calculation for pure negative forms with free edge entries has different hypotheses.

Use all seven axes, extending $t$ by zero. A cell $AB$ consists of the four sites formed by one label on axis $A$ and one on $B$. Two disjoint pairs of axes $AB,CD$ have a common value of $Z$ between their two cells. By (C1) it is
```math
 \sum_{I\subseteq\{A,B,C,D\},\ |I|=3}t_I=-t_{EFG},
```
where $E,F,G$ are the remaining three axes. The equality follows by inclusion and exclusion since the sum of all coefficients containing any fixed pair is zero, as are the sums containing a single letter and the total. Thus $t_{EFG}\ne0$ forbids **every** edge between the two cells.

For a pair of axes $e$ let $r_e$ be the number of nonzero triples disjoint from $e$. Let $j_e$ be the number of edges within cell $e$. We claim
```math
 4r_e+3j_e\le16. \tag{C2}
```
In fact each site in the cell has twelve site neighbors. Exactly two of them use its first axis and two use its second, counting a neighbor in the same cell twice. For either axis there is one neighbor with the same parent by the triangle on the parent edge. There is one with the opposite parent since the site and that opposite label already have one common neighbor on the axis. Thus there are $32+2j_e$ contacts from the cell to the ten cells on disjoint axes. Only $10-r_e$ of these cells can receive any. Counting pairs of sites of $e$ with a common neighbor among the receivers gives at least
```math
 32+2j_e-4(10-r_e)
```
pairs with multiplicity, since $d$ contacts at a point give at least $d-1$ pairs. But the six pairs in $e$ have $12-j_e$ common neighbors with multiplicity in the whole graph. Four of these occurrences are already at the parent labels. This proves (C2).

Let $s$ count all nonzero triples. Each contributes to six numbers $r_e$, so $6s\le21\cdot4$, or $s\le14$. For an axis $A$ form its link, the graph with edges $BC$ of nonzero weight $t_{ABC}$. Its weighted sums at vertices vanish. Every nonempty link therefore has minimum degree at least two on its support. A support of three edges could only be a triangle, forbidden by the sums. Five edges are impossible too. On five vertices they would give an odd cycle. On four vertices the graph would be $K_4$ minus an edge, and the sum of the two degree-three equations minus the sum of the two degree-two equations kills the weight on the edge joining the higher degrees. Thus a nonempty link either has four edges on a four-cycle, or has at least six edges.

**Exclusion of a four-cycle link.** Suppose the link of $A$ is a four-cycle on a set $B$ of four axes. Call the other two axes $U,V$. Since $r_{UV}\le4$, the four triples through $A$ already account for all nonzero triples inside $`\{A\}\cup B`$. Thus triples inside $B$ vanish. For $b\in B$, the sum of the four triples inside $`\{A,U,V,b\}`$ is zero since the complementary triple is in $B$. Three terms containing $A$ vanish, so $t_{UVb}=0$ as well.

Every nonzero triple therefore has one axis from $`\{A,U,V\}`$ and two from $B$. In each of the three links on $B$ the weights at opposite edges agree. Indeed subtracting the sums at one opposite pair of vertices from the other two sums gives twice the difference of the corresponding disjoint edge weights.

Choose a label $a$ on $A$ and rescale $t$ so its four-cycle alternates $1,-1$. The positive set $P$ of $Q_a$ consists of the eight sites on two disjoint cells $e,f$ of $B$. The only other nonzero values are $-1$. Since $t_{Ae}=1$ we can name $U,V$ so that $t_{Ue}\ne0$, by the pair sum at $e$. Then $t_{Uf}\ne0$ also. Both cells $UV$ and $AV$ are anticomplete to $P$ by the complementary triple rule.

Each $p\in P$ has degree $d_p\ge3$ in $P$ since $AQ_a=3Q_a$ after extending by zero. Consequently the number of common-neighbor occurrences outside $P$ for pairs of $P$ is
```math
 8\cdot7-\tfrac12\sum_{p\in P} d_p^2\le20 .
```
Here each pair starts with two occurrences, we lose one per edge and remove the internal common neighbors. But each of the eight labels on $B$ sees two points of $P$, using eight occurrences. Each of the two labels on $V$ is nonadjacent to all eight points of $P$ and needs sixteen contacts to them through its neighbors. The root and its mate contribute none. Of its twelve site neighbors, four lie in cells $UV,AV$ and contribute none either. Thus sixteen contacts use at most eight sites, contributing at least eight further pair occurrences for each label on $V$. Their site sets are disjoint. This gives at least $8+2\cdot8=24$ occurrences, a contradiction.

**The larger links.** A nonzero $t$ uses at least six axes by the pair-sum argument. If an axis were unused then $3s=\sum_{e\ \text{containing that axis}} r_e\le24$, incompatible with at least six links of size at least six. Hence all seven links are nonempty. Now $3s\ge42$ forces $s=14$ and every link has six edges. Also $r_e=4$ and $j_e=0$ everywhere by (C2). The number of nonzero triples containing both letters of a pair is $4-14+6+6=2$ by inclusion and exclusion. Each link is therefore two-regular on its six vertices and has alternating nonzero weights along cycles. It must be a single six-cycle.

The positive set of $Q_a$ now consists of the sites on three disjoint cells, from alternate edges of this six-cycle. The cells have no internal edges since $j_e=0$. Each two are anticomplete since the complementary triple consists of the axis of $a$ and the third positive cell. This leaves an independent positive set of a $3$-eigenvector, impossible by the equation at any positive entry. This finishes the exclusion.

### Dimension count

Thus (C1) gives $Q=0$, then $Y=Z=0$, after the two sets of readings. The kernel costs at most
```math
 83+78+71+77=309 .
```
Each of the seven triangle rotations through $x$ is killed by $\rho_{N[x]}$ since its skew matrix is supported on $N[x]$ and both test spaces vanish there. So the compressed rotations have dimension at most $231-7=224$, proving the quotient bound. For three axes prescribed, $l=4$ and the kernel costs at most $17+44=61$. Since $\dim Z_S\ge m-482$, this gives $\dim\rho_{N[x]}Z_S\ge m-543$. $\square$

The rank needed for a conclusion on $m$ is still open. For example, a bound of seventeen on $\dim(\rho_{N[x]}M/\rho_{N[x]}R)$ for one root would suffice for $m\le550$. A bound of seven on $\dim\rho_{N[x]}Z_S$ at one choice would suffice separately.

## The 1008 squares near a root

Fix any vertex $x$, with labels $N$ and sites $O$. Call a square exterior if it is entirely in $O$. Of the 2079 squares, 1071 are exterior and 1008 meet $N[x]$, as counted in [the site equations](triangle_vanishing.md#remaining-equations). Let $M^{\rm loc}$ and $C^{\rm loc}$ be the subspaces of $M$ and $C_0$ respectively whose entries vanish on the diagonals of every exterior square.

**Theorem on paper.** At every root,
```math
 \boxed{\dim M^{\rm loc}\le200,\qquad \dim C^{\rm loc}\le231.} \tag{N1}
```
In particular $\Delta$ on $\mathop{\mathrm{Sym}}\nolimits^2 E\oplus\mathop{\mathrm{Sym}}\nolimits^2 F$ has rank at least **808 on the 1008 local squares**. This follows by duality. A dependence among those rows is a signed matrix supported there with both pure blocks zero. It is centered by [the one-sided calculation](restricted_periods.md#a-test-for-the-lower-bound-at-the-same-triangle), so it belongs to $M^{\rm loc}$.

The proof uses the same norm comparison for the two signs. In the mixed case we can leave the part of $RY$ between the two mate eigenspaces free. For both spaces we can leave the entries on opposite strips free. Forced equality in the comparison removes these unknowns.

### What has to be prescribed

Use the blocks $P,R,C,Y,Z$ of [(7)](triangle_vanishing.md#completing-the-mixed-matrix), with $R$ denoting incidence. In each space kill the column at $x$ at cost at most 83. Then the principal block on $N[x]$ is zero, $Y\mathbf1=0$ and $Y^t\mathbf1=0$. Also $Z\mathbf1=0$. At a site $p$ the entries of $Y$ in both parent columns are zero. With $D=RY$, block multiplication gives
```math
\begin{array}{c|c|c}
 & D & ZR^t\\ \hline
 M & D^t=-D & -(C+I)Y-YP\\
 C_0 & D^t=D & CY-YP
\end{array}
```
In each case $D$ has zero diagonal and kills constants. The centered label space splits into $L_+,L_-$ of dimensions six and seven for $P=+1,-1$.
* For $M$, set the two diagonal blocks of $D$ on these spaces to zero. This costs at most $\binom62+\binom72=36$.
* For $C_0$, require only the $L_+,L_+$ block to remain. This costs at most 63. Indeed a symmetric zero-diagonal matrix with zero sums on fourteen letters has dimension $91-14=77$, by independence of the fourteen sums. The same calculation on seven letters gives $21-7=14$. Repeating both rows and columns on each mate pair realizes the latter space.

For a site $ab$ read
```math
 g_{ab}=(ZR^t)_{ab,a}=\sum_{q\in K_a} Z_{ab,q}.
```
By the support assumption $Z_{p,q}$ can be nonzero only between two different sites with a common parent. In fact for a nonedge with no common parent both common neighbors are sites. The row sums of $Z$ now give $g_{ab}=-g_{ba}$. Its label sums are the diagonal of $RZR^t$. Using $RC=2J-(I+P)R$, we have
```math
 RZR^t=
 \begin{cases}
 PD-DP & (M),\\
 -(I+P)D-DP & (C_0).
 \end{cases}
```
In the first case the sums are opposite within each pair of labels. In the second they vanish by the block condition. Skew weights on the 84 nonmate pairs have sum map onto the thirteen-dimensional centered label space, since this graph is connected. Thus killing $g$ costs at most $84-13+7=78$ or $84-13=71$, respectively.

### A norm comparison on the remaining columns

Use the ordinary sums of squares of the entries of each individual matrix. The nonzero entries $Z_{pq}$ with common parent $a$ are determined up to the fixed sign by $Y_a(o)$, where $o\in O_a$ is the other common neighbor. This correspondence is a bijection of unordered nonmatched pairs in $K_a$ with $O_a$, as in [(L1)](neighbor_tests.md#comparison-at-a-square). Thus
```math
 \|Z\|^2=2\sum_a\sum_{o\in O_a}Y_a(o)^2 .
```
For $p=ab$ the two parent coordinates of $`(ZR^t)_{p,*}`$ vanish by the $g$ condition. At a different label $d$ only $q=ad,bd$ can contribute to the sum, ignoring nonexistent sites. Each ordered nonzero entry $`Z_{p,q}`$ occurs once among these sums, at the label of $q$ which is not the common parent. Hence
```math
 \| ZR^t\|^2\le2\|Z\|^2\le4\|Y\|^2. \tag{N2}
```

To see the reverse bound, split the centered site space as $H=\ker R$ and $R^t L_+,R^t L_-$. On $H$ the eigenvalues of $C$ are $3,-4$. On the other two spaces they are $-2,0$ by the formula for $RC$. This splitting is orthogonal since $RR^t=11I+J-P$. On a block of $Y$ with site eigenvalue $c$ and label eigenvalue $p$ the multiplier giving $ZR^t$ is $-(c+1+p)$ for $M$ and $c-p$ for $C_0$. On $H$ these have absolute value at least two. Off $H$ the allowed blocks are exactly as restricted for $D$, since $R$ maps each $R^tL_\pm$ isomorphically to $L_\pm$. In the mixed case only $(c,p)=(-2,-1),(0,1)$ are allowed and both have absolute multiplier two. For $C_0$ only $(-2,1)$ is allowed, with absolute multiplier three.

This forces equality throughout (N2). In particular $Y_a$ vanishes also on $K_{\bar a}$. For $C_0$ only $(c,p)=(3,1)$ remains. For $M$ the only possible $H$ block is $(-4,1)$. Each difference $Y_a-Y_{\bar a}$ must then belong to $R^t L_+$. Write its entries as $h_b+h_c$ at site $bc$ with $h$ constant on mate pairs and of sum zero. Vanishing on $K_a$ gives $h_b=-h_a$ on the other six axes, so $h=0$. Hence $Y P=Y$. The skew symmetry of $D$ now removes the other off-diagonal block as well. We have proved
```math
 ZR^t=2Y,\qquad YP=Y,\qquad
 CY=-4Y\quad(M),\qquad CY=3Y\quad(C_0).
```

### The last parameters

Equality for each two-term sum gives
```math
 Z_{ab,ad}=Z_{ab,bd}=Y_d(ab)
```
when $a,b,d$ have distinct axes. Use zero for a missing term or an edge. If just one site exists the remaining term vanishes by equality. Symmetry of $Z$ and permutation of the three letters now make $Y_a(bd)$ symmetric in its letters, invariant under replacing any letter by its mate and zero for repeated axes. The resulting triple weights satisfy the pair sums by $Y\mathbf1=0$. This gives at most fourteen dimensions by [the pair-sum argument](neighbor_tests.md#the-remaining-coefficients-at-eigenvalue-minus-four). In the mixed case the opposite sign moreover gives $Y_a(o)=-Y_d(ab)$ for $ab,ad$ opposite $a,o$. Thus $f_a=Y_a$ satisfies the local negative test with $u=0$. Indeed on the ordinary pairs this is (L1) using mate invariance, on opposite strips both sides vanish, and the sums at $x$ vanish. The [seven-axis bound](neighbor_tests.md#why-the-negative-kernel-needs-all-seven-axes) gives at most three dimensions. In both cases $Y$ determines $Z$. The costs are therefore
```math
 83+36+78+3=200,\qquad 83+63+71+14=231,
```
proving (N1). $\square$

If $m\ge551$, the restrictions of $M$ and $C_0$ to exterior squares must consequently have dimensions at least $351$ and $386$ respectively. For example, an upper bound of $350$ on the first dimension at any one root would suffice to prove $m\le550$. The estimates do not establish this bound.

### Testing only at the boundary

The two estimates on local solutions did not use any adjacency equation in the $O,O$ block. This lets us restrict the **test forms** as well as the **squares**.

Let $\mathcal B_\partial$ be the pure forms in $\mathop{\mathrm{Sym}}\nolimits^2 E\oplus\mathop{\mathrm{Sym}}\nolimits^2 F$ whose restriction to $H\times H$ vanishes. It has dimension
```math
 \binom{55}2+\binom{45}2-\binom{41}2-\binom{31}2=1190 .
```
Let $\mathcal M_\partial$ be the mixed forms whose restriction to $H\times H$ vanishes, of dimension $2376-1200=1176$. No entry conditions are imposed on these two spaces. Write $\Delta_{\rm loc},\Sigma_{\rm loc}$ for the differences and the sums respectively on the local squares. Then
```math
 \boxed{\mathop{\mathrm{rank}}\Delta_{\rm loc}(\mathcal B_\partial)\ge808,\qquad
        \mathop{\mathrm{rank}}\Sigma_{\rm loc}(\mathcal M_\partial)\ge776.} \tag{N3}
```

For the first assertion take a signed far matrix $X$ on the local squares in the annihilator of the indicated image. Put $P_1=I-J/99$. Then $L(P_1XP_1)$ is supported on $O\times O$. Indeed its mixed block is zero and the two pure blocks of $P_1XP_1$ are supported on $H\times H$, on which $L$ preserves support. Thus $LX$ differs from a matrix on $O\times O$ by $\mathbf1d^t+d\mathbf1^t$. But $LX$ vanishes on the diagonal and edges by the square signs. The diagonal on $N[x]$ forces $d$ to vanish there, and every site has a parent in $N$, so $d=0$. Now $LX=L(P_1XP_1)$ is centered, whence $(A+15I)X\mathbf1=0$ gives centering of $X$. All equations in the preceding proof at the root and labels therefore hold. The cost is again at most 200.

For the other assertion take an equal-sign far matrix $B$ on the local squares in the annihilator. Now $[A,P_1 B P_1]$ is supported on $O\times O$ because the mixed block of the centered compression is supported on $H\times H$ and the pure blocks commute. The difference $[A,B]-[A,P_1 B P_1]$ has entries $d_i-d_j$. The commutator vanishes on edges by equal signs and the two matchings of square terms. The edges meeting $N[x]$ connect the graph, so all $d_i$ agree. Thus $[A,B]$ is centered, giving $(A-14I)B\mathbf1=0$. Hence $B$ has constant row sums. It now costs at most 84 to kill its column at $x$, after which it is centered. The remaining proof costs $63+71+14$, giving $1008-232=776$.

For another application take $Z_S$ with three axes prescribed as in [the eight-label construction](triangle_vanishing.md#extension-from-eight-labels). On $Z_S\cap M^{\rm loc}$ both initial readings, at $x$ and on $D$, already vanish. If $a$ is prescribed, then $Z_{K_a,K_a}=0$ by the squares on $a$, and $g_{ab}=0$. Thus $g$ is a skew circulation on the eight remaining labels, with the four mate pairs missing. Its dimension is at most $28-4-7=17$. After killing $g$ the triple weights vanish since some labels are omitted. Hence
```math
 \dim(Z_S\cap M^{\rm loc})\le17,\qquad
 \dim\left(Z_S\big|_{\rm exterior\ squares}\right)\ge m-499.
```
In particular $m\ge551$ forces at least 52 independent exterior restrictions for every choice of three axes, even under the additional conditions defining $Z_S$.
