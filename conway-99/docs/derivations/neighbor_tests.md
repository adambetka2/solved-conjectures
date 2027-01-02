# Neighbor tests

[Index and notation](../square_interval.md) · [Current bounds](../../PROOF.md#current-bounds) · [Previous](restricted_periods.md) · [Next](triangle_vanishing.md)

Paper calculations from 30 December 2026. Equation labels refer to the full sequence. Check the linked Lean statements for formal coverage.

## Tests using the neighbors of one vertex

Here we compare two families of symmetric forms using the **same local squares**. The first uses vectors at eigenvalue $3$, the second at $-4$. The main calculation is a norm inequality for a single list of vectors. It proves injectivity for as many as 228 parameters of the second family using only squares at the root and at selected neighbors. It also bounds the kernel with both families present.

Fix any vertex $x$, write $N=N(x)$ and use labels $a\in N$, mates $\bar a$, and sites $ab$ as in [the cycle argument](triangle_columns.md#pairing-cycles-and-prisms). Let $K_a$ be the twelve sites with parent $a$. Let $O_a$ be the sixty sites with neither $a$ nor $\bar a$ as a parent. For symmetric $Z$ let $\Delta Z$ give the differences $Z_{ij}-Z_{uv}$ on opposite square diagonals, in any fixed order. Put $v\odot w=vw^t+wv^t$.

For a set $L\subseteq N$ of $n$ labels take
```math
 u_a\in E_{N[x]\cup N[a]},\qquad f_a\in F_{N[x]\cup N[a]}\qquad(a\in L).
```
These spaces have dimensions 29 and 19 by [restriction on an edge](../neighbor_modes.md#prescribing-pairs). In particular $f_a,u_a$ vanish on $N[x]$ and on $K_a$. Set the vectors at all other labels to zero. Define
```math
 U(u)=7\sum_{a\in N}P_E e_a\odot u_a,\qquad
 V(f)=7\sum_{a\in N}P_F e_a\odot f_a .
```
Let $b$ count axes contained in $L$, meaning both labels are chosen. Use
```math
 \tau(b)=\max\{0,\tbinom b3-\tbinom b2\}.
```
This is zero through five axes, then five and fourteen.

**Theorem on paper.** Even on just the squares containing $x$ or a label in $L$,
```math
\begin{aligned}
 \mathop{\mathrm{rank}}(u\mapsto\Delta U(u))&=29n,\\
 \mathop{\mathrm{rank}}(f\mapsto\Delta V(f))&\ge19n-\tau(b),\\
 \mathop{\mathrm{rank}}((u,f)\mapsto\Delta(U(u)+V(f)))&\ge48n-11b-\tau(b).
\end{aligned}
```
In the last bound $11b$ can be reduced if a matched pair of readings has further constraints. For all fourteen labels the three lower bounds are 406, 252 and 581. For twelve labels omitting one label on each of two different axes the second map is injective on its 228 parameters. When at most one label per axis is chosen, **the joint map is injective**.

### Comparison at a square

Suppose $\Delta(U+V)$ vanishes on the specified squares. All entries on $N\times N$ vanish by construction. Thus the squares at $x$ give, on the sites,
```math
 0=(U+V)_{x,*}=\tfrac9{11}\sum_a u_a-\tfrac89\sum_a f_a.
```
This equality also holds on $N[x]$, so orthogonality makes both sums zero. Put
```math
 y_a=u_a-f_a,\qquad z_a=4u_a+3f_a.
```
Each vector has sum zero on every $K_d$, by the eigenvector equations at $d$ for its summands.

For $o\in O_a$ the other diagonal of the square on $a,o$ is a pair $p=ab',q=ac'$ of nonmatched sites of $K_a$. Conversely every such nonmatched pair arises once. In fact $K_a$ is paired by the triangles through $a$ other than $xa\bar a$. The other common neighbor of a nonmatched pair cannot be $x$ or a label. Nor can it be in $K_a$, by the internal matching, or in $K_{\bar a}$, by the perfect matching across $K_a,K_{\bar a}$. Thus it belongs to $O_a$. There are $\binom{12}2-6=60$ pairs.

Since the constant terms of the two projections disappear, the square equation reads
```math
 z_a(o)+y_{\bar a}(o)=y_{b'}(q)+y_{c'}(p) . \tag{L1}
```
Indeed in the entry on $a,o$ only the label $a$ and its mate contribute. On $p,q$ only their parents contribute, with the two terms from $a$ zero.

Write $D$ for $\sum_a\sum_{o\in O_a}y_a(o)^2$ and $B$ for $\sum_a\sum_{o\in K_{\bar a}}y_a(o)^2$. Thus $`\sum_a\|y_a\|^2=D+B`$. In (L1) summed over $a\in L$, each ordinary coordinate $y_d(rs)$ with $rs\in O_d$ can occur on the right at most twice. The center must be $r$ or $s$, and then the other site is forced. A mate coordinate on $K_{\bar d}$ occurs at most once since the center $\bar d$ is impossible. Consequently the sum of squares of the individual right-hand terms is at most $2D+B$.

### Using both eigenvalues

For $p\in K_a$ matched across to $q\in K_{\bar a}$, the square on the edge $a\bar a$ gives
```math
 z_a(q)=z_{\bar a}(p).
```
The extra terms $y_{\bar a}(q),y_a(p)$ vanish. Hence making all $z_a$ vanish on $K_{\bar a}$ costs at most $11b$ dimensions, since each common list sums to zero and it is already zero if one label is absent.

With these zeros, square (L1) after moving $y_{\bar a}$ to the right. Cauchy's inequality on the three terms gives
```math
 9(D+B)+7\sum_a\|u_a\|^2
  =\sum_a\|z_a\|^2
  \le 3(D+2D+B).
```
Here the equality uses orthogonality of $u_a$ and $f_a$. This forces $u_a=0$ for every $a$ and $B=0$. To use this conclusion it remains to bound the pure $V$ kernel. We can do so without the extra $11b$ conditions.

### A bound for the mate coordinates

In the pure $V$ case (L1) reads
```math
 3f_a(o)-f_{\bar a}(o)=-f_{b'}(q)-f_{c'}(p).
```
The sum of the squares on the right is at most $4D+2B$. The left side has squared sum at least
```math
 4D+\tfrac{12}{5}B . \tag{L2}
```
In fact, for two selected mates the excess above four times their contribution to $D$ is
```math
 6\|(f_a-f_{\bar a})|_{O_a}\|^2.
```
The difference lies in $F$, sums to zero on each wing $K_a,K_{\bar a}$ and is supported on these wings and $O_a$. On the two wings the projector onto $F$ has principal matrix $(3I-C+J/9)/7$, with $C$ of degree two. The restriction of a vector in $F$ of zero sums on these wings has squared norm there at most $5/7$ of its total squared norm. Indeed pair the vector with its restriction extended by zero, projecting the latter back to $F$ before Cauchy's inequality. Thus the squared norm on $O_a$ is at least $2/5$ of that on the wings, which gives (L2) for this pair. For a single selected label the excess is five times its ordinary squared norm. Its one possible mate wing has a matching, so the same argument gives the stronger fraction $4/7$ on the wing. Hence the ordinary squared norm is at least $3/4$ of the mate contribution, enough again.

We conclude $B=0$. All inequalities are equalities, so $f_a=f_{\bar a}$ on all sites, including the zero vectors at omitted labels. Every nonzero ordinary coordinate must occur exactly twice on the right. Moreover equality in squaring the two terms requires $f_{b'}(ac')=f_{c'}(ab')$ for every pair in (L1).

For completeness consider the pure $U$ case. Here the left side is $4u_a(o)+u_{\bar a}(o)$ and its squared sum is at least $9D$ by the reverse triangle inequality. Again the right side is at most $4D+2B$. The single-wing projector to $E$ has bound $5/7$, so $B\le(5/2)D$. Thus equality holds. In the reverse triangle inequality this forces $u_{\bar a}=-u_a$ on the ordinary sites, since the mate permutation restricted to the selected labels is a contraction. This forces zero ordinary entries also for an unpaired selection. Now $u_a+u_{\bar a}$ is an eigenvector at three supported on the two wings. Their induced degree is two, so this sum vanishes. Hence both mate restrictions vanish too. This gives $B=0$ and $9D\le4D$, as required.

### The remaining coefficients at eigenvalue minus four

For three labels $a,d,e$ on distinct axes consider $f_d(ae),f_e(ad)$. If $a$ is omitted, or if $ae,ad$ are paired in $K_a$, the two coordinates must vanish since they cannot occur twice on the right of (L1). Otherwise they agree by the equality just proved. Permuting the three labels shows that $f_a(de)$ is symmetric in all three labels. It is unchanged by replacing a label by its mate, and zero unless all three axes are fully selected. Thus the kernel injects into the space of functions $t_{ABC}$ on unordered triples of the $b$ fully selected axes, subject to
```math
 \sum_{C\ne A,B} t_{ABC}=0
```
for each pair. The sums follow from $\sum_a f_a=0$.

For $b\ge5$ these equations are independent. If coefficients $w_{AB}$ satisfy $w_{AB}+w_{AC}+w_{BC}=0$ on all triples, fix two letters $C,D$. Subtraction gives $(w_{AC}-w_{AD})+(w_{BC}-w_{BD})=0$ for all different $A,B$ off those two letters. There are at least three remaining letters, so every difference is zero. Thus $w$ is constant and then zero. For $b<5$ one can extend a solution $t$ by zero to five letters, where the system is square and nonsingular. The dimension is $\tau(b)$ as claimed. This finishes all three estimates. $\square$

Only the injection is needed at this step. For instance $t_{ABC}=0$ if sites $ad,ae$ on these three axes are paired in $K_a$ for any choice of signs. Also if $o$ has axes $D,E$ and is opposite $a$ to $ad,ae$, the two corresponding values of $t$ have opposite signs by (L1). A repeated axis here gives the value zero.

### Why the negative kernel needs all seven axes

In fact the test $f\mapsto\Delta V(f)$ on the listed local squares is **injective whenever any label is omitted**. We give the proof because the entries on edges are free here and the [later exclusion for mixed matrices](root_compression.md#excluding-the-last-fourteen-parameters) uses their vanishing. We still write $t$ for the symmetric triple weights just obtained, setting a repeated index to zero.

For every axis $A$ the link has weights $t_{ABC}$ on pairs $BC$ of the other axes. Its sums at vertices vanish. Each nonzero weight occurs as often as its negative. Indeed fix a label $a$ on $A$. The sixty sites in $O_a$ correspond to the sixty nonmatched pairs of sites in $K_a$. The formula (L1) says that the value of $f_a$ on the site corresponding to $ab,ac$ is the negative of $t_{ABC}$. Matched pairs contribute only zeros. Thus each nonzero link weight occurs four times on the pair side and four times with the opposite sign on the site side, counting all edges carrying it.

**No link can have just four edges.** Such a link would be a four-cycle with alternating weights. The vector $f_a$ would take a common positive value on two cells $BC,DE$ and its negative on two other cells $BD,CE$, with zeros elsewhere. Here and below a cell is the set of four sites formed by choosing one label from each of the indicated axes. At a positive site all possible negative neighbors must use one of its two axes. The site has exactly two site neighbors on each of its axes, one for each sign. Hence the equation at $-4$ forces exactly four negative neighbors, two on each axis, and no positive neighbors. The same applies with the signs reversed.

The eight positive sites form an independent set. Their pairs have $2\binom82=56$ common-neighbor occurrences, of which $8\binom42=48$ are at negative sites. The eight labels on $B,C,D,E$ account for the remaining eight. The same holds for the pairs of negative sites.

For two cells of opposite signs sharing an axis, let $L$ be their four-by-four adjacency block. It has row and column sums two. Each row sees one vertex of either sign on the shared axis, and likewise for each column. Two rows having the same sign on the shared axis thus have disjoint supports. Two rows with equal sign on the other axis have **one** common column. Indeed they have one common site after counting their common label. In the other cell of opposite value they cannot have a common neighbor because they have equal sign on its shared axis.

Write $L_{PQ}$ for this block from cell $P$ to cell $Q$. For the two positive cells $P=BC,P'=DE$ and the negatives $Q=BD,Q'=CE$, all common neighbors across the positive cells are in the negative cells, so
```math
 L_{PQ}L_{QP'}+L_{PQ'}L_{Q'P'}=2J .
```
Multiply on the left by the row of signs on $C$ in $P$. It kills $J$ and $L_{PQ'}$. On $L_{PQ}$ it gives the difference of the sums of two rows with each $C$ sign. The two positive-coefficient rows overlap in one column, and the column sums are two. Thus the product has one entry $2$, one $-2$ and two zeros. Its two nonzero entries in $Q$ have the same $B$ sign, since each row of $L_{PQ}$ meets either $B$ sign once. The corresponding rows of $L_{QP'}$ have just one common column, since the shared axis there is $D$. They cannot cancel. This contradicts the displayed identity.

**Six active axes.** If the kernel is nonzero and a label is omitted, there are exactly six active axes by the [pair-sum calculation](#the-remaining-coefficients-at-eigenvalue-minus-four). On these six axes complementary triples have opposite coefficients. This follows by summing $t$ on triples avoiding a given triple and using inclusion and exclusion with the zero single and pair sums. Every link therefore has the same number $d$ of edges, half the size of the support. It is even and at most ten. A nonzero link needs at least four edges since its minimum degree on its support is two and an odd cycle cannot have all sums zero. The preceding argument gives $d\ge6$.

For a pair of axes $AB$ let $s_{AB}$ count nonzero triples on it. It is either zero or between two and four. On a nonzero triple $ABC$,
```math
 s_{AB}+s_{BC}+s_{CA}=d+2. \tag{L4}
```
In the link of $A$ the edges missing $B,C$ correspond by complementation to all other nonzero triples on $BC$. There are $d-s_{AB}-s_{AC}+1$ such edges, proving (L4).

Choose a triple $ABC$ of maximum absolute weight and scale it to one. If $s_{BC}\le3$, none of the other coefficients on $BC$ is positive. They sum to $-1$ with at most two nonzero terms of absolute value at most one. For the vector $f_a$, the weights on cells disjoint from $BC$ are therefore nonnegative, by complementation, including the zero cells using an inactive axis or $A$. Thus a site in $BC$ can have negative neighbors only with axis $B$ or $C$. All four available contacts must have weight $-1$ by the eigenvector equation. This requires a $-1$ on each of the pairs $AB,AC$. Neither can have count three, since a third nonzero term would violate the pair sum.

For $d=6$, (L4) gives sum eight. The rule just proved excludes two counts of three, so the counts are $4,2,2$, say $s_{AB}=4$. In the link of $A$, $B$ sees all four remaining axes. Each of the four needs another contact, so the two edges off $B$ are a perfect matching. The pair sums force the weights at $B$ to be equal within each matched pair and opposite across them. Name the six axes $A,B,C,D,E,F$ so that
```math
 t_{ABC}=t_{ABD}=1,\quad t_{ABE}=t_{ABF}=-1,\quad
 t_{ACD}=-1,\quad t_{AEF}=1 .
```
The other nonzero terms are their complements with opposite sign. Now at a site of cell $AC$, $f_b$ has value $1$ and its negative cells are $AE,AF,CD$. Both contacts using $A$ must go to $AE$ or $AF$. But $f_d$ has value $-1$ there and its positive cells are $AB,CE,CF$. Both contacts using $A$ must go to $AB$. This is impossible.

For $d=8$ there are just two complementary pairs of missing triples. By swapping a triple for its complement within either pair, the two selected triples meet in two letters. Thus the missing triples can be written $ABC,ABD,DEF,CEF$. A maximum triple cannot have two counts of three. By (L4) its counts must therefore be $2,4,4$, since three positive counts at most four have sum ten. Only $AB,EF$ have count two. A nonzero triple containing $AB$ has third letter $E$ or $F$, and its complement contains $CD$ and that remaining letter of $E,F$. The latter triple has two counts of three. The same applies with $AB,EF$ interchanged. Both complementary triples attain the maximum, a contradiction.

For $d=10$ all triples on the six axes are nonzero. No cell on these axes can form a grid. Indeed the indicator of a grid belongs to $\langle\mathbf1\rangle+E$ by [grid closure](../archive/grid_tests.md), so its pairing with every $f_a$ vanishes. At a third axis this pairing would be four times a nonzero triple weight. Thus each such cell has at most two edges flipping one label, by the [nine-vertex obstruction](triangle_columns.md#a-short-cycle-restriction). But for each of the twelve active labels $a$ there are ten sites in $K_a$ on active axes. In their matching at most two can be paired outside these ten. The remaining pairs must each flip the second label since a pair on distinct other axes would force a zero coefficient of $t$. This gives at least $12\cdot4=48$ distinct single flips, against at most $2\binom62=30$. This ends the proof for an omitted label. $\square$

**All seven axes.** The dimension of the kernel on all labels is at most **three**. Indeed projection to the link of any axis is injective by the omitted-label result. In addition every pair of axes lies in a triple of zero weight. Otherwise both signs of either axis would have to pair the two sites on the other axis in their local matching, since every other pairing would force a zero weight on this pair. This would give all four flips of a grid, already excluded when a weight on the pair is nonzero. Taking a member of the kernel outside the finitely many proper coordinate hyperplanes gives a support containing every triple which occurs in any member. Each link has at most twelve edges on this support, since each of its six vertices misses an edge.

In that link the nonzero coordinate functionals on the kernel pair up as $\phi,-\phi$ by the negative-value multiplicity proved above. Indeed one can evaluate on a vector separating every two linear functionals which are distinct up to sign, by the same finite hyperplane argument. Choose one coordinate for each such pair with repetitions, giving $r\le6$ coordinates. Every nonzero vector has at least three nonzero coordinates here since its link has at least six edges. Thus the image has dimension at most $r-2$ if it is nonzero. If the dimension were four then $r=6$, and the six coordinates would satisfy just two independent linear equations. The six vertex-sum equations give a matrix with entries $0,1,-1$ in the paired coordinates. Its rank is at most two. Each column is the difference of the incidence vectors of two distinct link edges.

To finish without assuming that all such relations lift, observe that if the incidence matrix of the differences has rank at most one, the twelve link edges could not be covered. If all differences are on the same line, they either use the same four vertices with two fixed disjoint edges, or they exchange the same two vertices, which allows at most four pairs of edges on six vertices. Hence the rank is two. The four-dimensional image must then exhaust the nullspace. Now any two columns are independent by the minimum support of three. Project the column span onto two independent rows. The nonzero vectors in $`\{0,1,-1\}^2`$ lie on only four lines, contradicting the six pairwise independent columns. This proves the claimed bound.

Consequently in the local theorem one may replace $\tau(b)$ by zero for $b<7$ and by three for $b=7$. In particular the last two estimates on all labels increase to 263 and 592.

### How the tests bear on the two bounds

Use $I_-$ and $n_+$ from [the one-sided test](restricted_periods.md#a-test-for-the-lower-bound-at-the-same-triangle). For this root and label set define
```math
\begin{aligned}
 \mathcal D(L)
 &=\{(U,f):U\in\mathop{\mathrm{Sym}}\nolimits^2 E,\quad
          f_a\in F_{N[x]\cup N[a]}\ (a\in L),\quad
          \Delta(U+V(f))=0\}/\langle(P_E,0)\rangle,\\
 \mathcal I(L)
 &=\{Y\in I_-:Y e_a\perp F_{N[x]\cup N[a]}\text{ for every }a\in L\}.
\end{aligned}
```
Here $U$ is now **arbitrary** in $\mathop{\mathrm{Sym}}\nolimits^2 E$, and the conditions use **all** the squares. Denote the dimensions by $d(L),\eta(L)$. Then
```math
 \boxed{m=595-19n+d(L)-\eta(L).} \tag{L3}
```

To see this, project the defining pairs of $\mathcal D(L)$ to $f$. The kernel has dimension $n_+$. To decide if $f$ occurs, test $\Delta V(f)$ against the annihilator of $\Delta(\mathop{\mathrm{Sym}}\nolimits^2 E)$. A functional on the square differences is represented by a signed square matrix $X\in D$, using the entrywise pairing. It belongs to this annihilator precisely when $P_E X P_E=0$, so $X\in\mathcal B$. Pairing with $V(f)$ gives $14\sum_a f_a^t Y(X)e_a$. The rank of these tests is $\dim I_- -\eta(L)=595+n_+-m-\eta(L)$. Subtract this rank from $19n$ and add $n_+$ to obtain (L3).

This gives the following implications at **every** root. The second column lists the interval required for the difference $d(L)-\eta(L)$. In the third column we count independent classes of positive forms $U$ modulo $P_E$ for which a correcting $f$ exists if $m\ge551$. The count subtracts the [sharpened bound](#why-the-negative-kernel-needs-all-seven-axes) on invisible $f$, at most three if every label is present, zero otherwise.

| $n$ | Target for $d(L)-\eta(L)$ | Positive classes required if $m\ge551$ |
|---:|---:|---:|
| 3 | $[-88,12]$ | 13 |
| 7 | $[-12,88]$ | 89 |
| 8 | $[7,107]$ | 108 |
| 12 | $[83,183]$ | 184 |
| 14 | $[121,221]$ | 219 |

With all labels chosen, at least **142** of the required classes remain independent even modulo the whole 406-dimensional family $U(u)$ and $P_E$. Indeed $d(L)\ge222$ and the kernel of projection to this quotient has dimension at most $11\cdot7+3=80$ by the sharpened joint bound. Here $P_E$ is independent of $U(u)$ since $U(u)$ vanishes on the principal block on $N[x]$.

With seven labels, $m\le449$ requires $\eta(L)\ge13+n_+$ for every choice. For every $Y\in\mathcal I(L)$ the column $Y e_a$ at a chosen label is uniquely determined by its eleven-dimensional restriction to $N[x]$. In fact it belongs to $F_{N[a]}$ of dimension 30 and is orthogonal to the kernel of this restriction, of dimension 19. These consequences are structural tests. The local independence just proved does not show how many tests survive against the full space of positive forms, or how many members of $I_-$ they detect.
