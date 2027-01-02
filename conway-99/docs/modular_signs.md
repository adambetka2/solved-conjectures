# Modular signs

The target is the [unrestricted existence question](../lean/Conway99/MathlibStatement.lean#L95).
The arguments here are on paper. They give a restriction on any
successful column space and sharpen the
[interpolation test](seidel_completion.md#one-scalar-test-in-place-of-the-degree-tests).
Neither gives a successful input.

## Binary words in the kernel

Let $A$ be a Conway adjacency matrix and $S=I+2A-J$.
A nonconstant binary vector $x$ satisfies $Sx=0$ over $\mathbb F_7$
if and only if its support and complement give an equitable partition.
Explicitly, writing $t=\mathbf1^tx$, one has one of the two integer
identities
```math
 Ax=3x+(t/9)\mathbf1,\qquad
 Ax=-4x+(2t/11)\mathbf1 .
```
In the first case $9\mid t$ and in the second $11\mid t$.

Indeed the two orthogonal projections of $x$ onto the nonconstant
eigenspaces are
```math
 y=(3x-Ax+(t/9)\mathbf1)/7,\qquad
 z=(4x+Ax-(2t/11)\mathbf1)/7 .
```
If $Sx=0$ in the field, $3x-Ax$ and $4x+Ax$ each have constant
residue modulo seven. Thus the entries of $y$ have a common
fractional part $f$ and those of $z$ a common fractional part $g$.
For any centered vector $u$ with a common fractional part $a$,
```math
 \|u\|^2\ge99a(1-a)
```
by summing $(u_i-a)(u_i-a+1)\ge0$. This bound is attained by
$y+z=x-(t/99)\mathbf1$ with $`a=\{f+g\}`$. Orthogonality gives
```math
 a(1-a)\ge f(1-f)+g(1-g).
```
The right side exceeds the left by $2fg$ if $f+g<1$ and by
$2(1-f)(1-g)$ otherwise. Consequently one fractional part is zero
and both norm bounds are equalities. The corresponding integral
projection therefore vanishes, as claimed. Conversely an equitable
partition makes the centered indicator an eigenvector, giving one
of the displayed identities by taking sums. Either implies $Sx=0$
modulo seven.

This tests a proposed basis $X$ directly. Every nontrivial subset
of its rows summing to zero modulo seven must have size divisible
by nine or eleven. In particular no construction on a sheet of
49 coordinates using only polynomials of total degree below twelve
on $\mathbb F_7^2$ for the column restrictions can succeed. Every
monomial of that degree has some exponent below six, so sums to
zero on the sheet.

## The gap in the number of positive pairs

Keep the hypotheses and notation of
[Seidel interpolation](seidel_completion.md#degree-and-common-neighbour-constraints).
In particular $T$ is symmetric, hollow, has signs off its diagonal,
satisfies $T^2=0$, $T\mathbf1=0$ modulo seven, and no two columns
differ in twelve positions. Then either $T$ gives a Conway graph
with 693 positive unordered pairs, or there are **at least 952**
positive unordered pairs.

Suppose otherwise. Let $K=\sum k_j$, so $e=693+7K/2$ and $K$ is
even. Assume $0<K\le72$. By the
[48-row result](seidel_completion.md#projection-at-48-rows)
we have $27\le m\le47$ and $s=99-m$. Write
```math
 c=ms/9+\delta,\qquad
 d=\sum_{j\in H}(k_j-1)=K-s\le m-27,
```
where $\delta\ge0$. Keep the real completion $R=I+2\widetilde A$
and write $P_-$ for the orthogonal projection onto its $-7$ eigenspace.
Since $\mathbf1_L^t\widetilde A\mathbf1_L=14m-c$, the spectral
decomposition gives
```math
 7\|P_-\mathbf1_L\|^2=\delta .
```

For a high vertex $j$ center $x_j=e_j+2A_j$ to obtain $w$. We have
$`\|w\|^2\le98`$ since $x_j-\mathbf1$ is a sign column. The centered
part of $v_j=(Rx_j-8\mathbf1)/7$ is $Rw/7$, so
```math
 |\langle \mathbf1_L,w-Rw/7\rangle|
 \le2\sqrt{14\delta}.
```
The respective sums of $x_j,v_j$ on $L$ are $2\ell_j,4q_j$, and
their full sums are $29+14k_j,7+58k_j$. Hence
```math
 \left|2q_j-\ell_j-(2k_j-1)m/9\right|\le\sqrt{14\delta}.
 \tag{1}
```

Let $`U=\{j:k_j\ge5\}`$, $h=|U|$, $D=\sum_{j\in U}\ell_j$.
Outside $U$ the only positive parameters are one and two, since
[inequality (2)](seidel_completion.md#excluding-intermediate-degrees)
excludes three and four for $m\ge29$ and $d\le1$ otherwise.
The [incidence bounds](seidel_completion.md#one-scalar-test-in-place-of-the-degree-tests)
give $q_j\le3$ for parameter one and $q_j\le7$ for parameter two.
For $j\in U$, (1) gives
```math
 q_j-3-(k_j-1)\ell_j
 \le (k_j-1)m/9 + m/18-3-7\ell_j/2 + \sqrt{14\delta}/2.
```
Add the bounds using $c=\sum_{j\in H}(q_j-(k_j-1)\ell_j)$.
Use $h\sqrt{14\delta}/2-\delta\le7h^2/8$ and $d\le m-27$ to get
```math
 \left(s/9-\max(4,m/9)\right)(m-27)
 \le h(m/18-3)+7h^2/8-7D/2 .
 \tag{2}
```

If $h>0$ then $4h\le m-27$ and $h\le5$. For $m\le42$ the left
side is at least $20h/3$ and the right at most $35h/8$. For $m\ge43$
the left side is at least $20h/9$. When $h=1$ the right side is
at most $7/8$. When $h\ge2$ the
[pair bound](seidel_completion.md#one-scalar-test-in-place-of-the-degree-tests)
$\ell_i+\ell_j\ge m-37$ on $U$ gives $D\ge3h$, again impossible.
Therefore $h=0$ and (2) forces $m=27$.

## The equality case on 27 positions

Now $s=72$, all high vertices have parameter one, and
$216\le c=\sum_{j\in H}q_j\le216$. Thus $q_j=3$ throughout $H$
and $\delta=0$. The centered indicator of $L$ lies in the
$3$-eigenspace of $\widetilde A$, so every low vertex has six
neighbours in $L$ and every high vertex has three.

For $t\in H$ write $`Q_t=\{i\in L:p_{it}=1\}`$. These are triples,
and each low position belongs to eight of them by the
[walk identity](seidel_completion.md#counting-the-remaining-discrepancies).
For $t\ne u$ in $H$ one has $`p_{tu}\in\{0,1\}`$ since a common
count plus adjacency is at most 21 and the value 16 gives distance
twelve. The same walk identity gives
```math
 \sum_{u\in H\setminus\{t\}}p_{tu}=14+18-3=29 .
```

Let $r_t$ be the restriction of $v_t$ to $H$ with its mean removed.
Since $v_t$ has sum 65, squared norm 109, and restriction
$4\mathbf1_{Q_t}$ on $L$, one has $`\|r_t\|^2=61-53^2/72<22`$.
For distinct $t,u$,
```math
 \langle r_t,r_u\rangle
 =32+28p_{tu}-16|Q_t\cap Q_u|-53^2/72 .
```
Indeed $R/7$ preserves the norm of the centered difference
$x_t-x_u$, of squared norm $154-56p_{tu}$. Thus squared distances
between distinct residuals are
```math
 58-56p_{tu}+32|Q_t\cap Q_u| .
```

Join $t,u$ when the squared distance is two. This requires
$p_{tu}=1$ and disjoint triples. Every other squared distance is
at least 34. Hence components are cliques by the triangle inequality.
A triple meets at most $3\cdot7=21$ other triples, so each vertex
has at least $29-21=8$ neighbours. Each component therefore has
at least nine members and the disjointness of triples allows at
most nine. The nine triples partition $L$.

Fix one component and take $a$ outside it. Among its nine triples
at least one meets $Q_a$ once. Indeed each triple $Q_t$ in the
component meets exactly 21 other triples, since all 29 positive
pairs at $t$ except the eight in its clique must meet it. Its
21 incidences therefore belong to distinct other triples. Every
outside triple meets three members of the partition once each.
Choose such a member $t$ and a disjoint member $u$ in the same
component. Then
```math
 |\langle r_t-r_u,r_a\rangle|
 =|28(p_{ta}-p_{ua})-16|\ge12,
```
contradicting Cauchy–Schwarz since $`\|r_t-r_u\|^2=2`$ and
$`\|r_a\|^2<22`$. This excludes $K=72$ and proves the gap.

The stronger scalar test still requires interpolation to give signs
and to avoid distance twelve. It does not imply completion from 42
arbitrary compatible lines.

## Six grids with complementing matchings

Another way to prescribe columns would use six disjoint $3\times3$
rook grids, since their indicators would each lie in the modular
kernel. The following rules out one choice of matchings even at the
stage of 54 columns.

Take 54 prescribed vertices in six such grids, with adjacency columns
of weight 14 and all common counts correct between prescribed vertices.
Each outside position meets every grid exactly once. Indeed each
pair in a grid has all its common neighbours in that grid already,
and there are $9(14-4)=90$ incidences with 90 outside positions.
Thus the matchings between grids are bijections. Suppose each bijection
interchanges adjacency and nonadjacency on distinct points.

For two vertices in different grids, there is at most one common
neighbour outside the two grids. Matched vertices are adjacent.
For unmatched vertices exactly one of their matched partners gives
a common neighbour by the complementing property. In particular no
cycle with vertices in four distinct grids is possible.

Identify the first grid with $\mathbb F_9=\mathbb F_3[i]$, $i^2=-1$,
using rows and columns as coordinate lines. Two points are adjacent
when their difference is a square in $\mathbb F_9^*$, since the four
squares are $\pm1,\pm i$. Label each remaining grid by the matching
from the first. These five grids now all use nonsquares for adjacency,
and a matching between them still interchanges the two relations.
Every such map has the form
```math
 x\longmapsto a x^{3^d}+b,\qquad d\in\{0,1\},\quad a\text{ a nonsquare}.
```
Indeed these are 72 distinct complementing maps and the rook graph
has exactly $2(3!)^2=72$ automorphisms, by its two families of
maximal cliques. Composition with one complementing map counts the
complementing maps as well.

Colour each edge of the complete graph on the five remaining grids
by $d$, unchanged by inversion. At a fixed grid two outgoing maps
of the same colour must have the same $a$. Otherwise they agree
at some input, since Frobenius is bijective. The two outputs with
the same label are then both adjacent to the first grid's vertex
of that label, giving the forbidden four-cycle.

Consequently, for each colour separately, each nonisolated grid
has an outgoing multiplier $a$ constant on its incident edges of
that colour. Across an edge it changes by the involution
$a\mapsto a^{-3^d}$, which has no fixed nonsquare because those
elements have order eight. Each colour class is therefore bipartite.
Two bipartitions give at most four distinct pairs of labels, whereas
all five vertices of a complete graph must receive different pairs.
This contradiction uses no restrictions on the 45 unspecified
columns. General matchings between grids remain outside this argument.

## Completion from 45 low degrees

Under the modular hypotheses above, **45 vertices of degree 14
suffice** to give a Conway graph. Here the number refers to the
degrees in the interpolated sign matrix. We only need to exclude
$45\le m\le47$ by the
[48-row argument](seidel_completion.md#projection-at-48-rows).
The positive parameters are then among $1,5,6,7$.

### Discrepancies on five or six positions

For parameter five put $w_j=x_j-\mathbf1$ and $z_j=Rw_j/7$.
Both vectors are centered with squared norm 98. On the low positions
$z_j$ equals one except on a set $B_j$ where it equals $-3$.
Fix a subset $L_0$ of 45 low positions, restricting the $B_j$ to
this subset throughout this subsection. Put $b_j=|B_j|$. Subtract
the mean on the complementary 54 positions. The squared norm there
becomes
```math
 f(b_j)=53-8b_j-(45-4b_j)^2/54
 =(837-72b_j-16b_j^2)/54 .
```
Thus $b_j\le5$. For two such vertices $j,k$, set
$d=|B_j\mathbin\triangle B_k|$, $a=|B_j\cap B_k|$. The squared
distance $`W=\|z_j-z_k\|^2`$ is at least 98 and congruent to 98
modulo 56, by the distance formula for the sign columns.
The parallelogram identity gives
```math
 W\le392-4\cdot45-32a-(90-4d-8a)^2/54 .
 \tag{3}
```
Indeed $z_j+z_k$ has entries of magnitude two on $L_0$ except for
$a$ entries of magnitude six, and one can bound its complementary
norm by its sum. The bound is below 210,
and below 154 if $d+2a\le8$ or $a\ge1$. Thus $W=98$ in those
cases and $W\le154$ always. In particular $16d\le154$.

Suppose first $W=98$, so $d\le6$.

Write $z_j-z_k=4u+r$, with $u$ supported on the $d$ differences
in $L_0$, taking values $\pm1$ there, and $r$ vanishing on $L_0$.
We allow $u,r$ to be noncentered. We have
```math
 Rr=7(w_j-w_k)-4Ru,\qquad
 \|Rr\|^2=49(98-16d)+8(\mathbf1^tr)^2 .
 \tag{4}
```
Here $R^2=49I+8J$, $\mathbf1^tr=-4\mathbf1^tu$, and the first
identity uses the centering of $w_j-w_k$.

Let $E$ count edges inside the support of $u$. Its $d$ vertices
have $14d$ incidences in all, and the sum of the binomial
coefficients of the contact counts is $2\binom d2-E$ by the
prescribed common counts. Thus at least $14d-4\binom d2+2E$
vertices have exactly one contact. At most $2E$ such vertices
are in the support. At every remaining singleton outside $j,k$,
$Ru$ equals $\pm2$ and $7(w_j-w_k)$ is a multiple of 14. Hence
$|(Rr)_i|\ge6$ there.

For $d=6$, at least 22 singleton positions are available outside
the support and $j,k$. Here $|\mathbf1^tu|=|b_j-b_k|\le2$ since
$`\|r\|^2=2`$, $r$ is supported on 54 positions, and
$|\mathbf1^tr|=4|\mathbf1^tu|\le\sqrt{108}$. The right side
of (4) is at most 610, below the required $22\cdot36=792$.
For $d=5$ at least 28 such singleton positions are available.
If $|b_j-b_k|=1$, the right side is 1010. Outside these positions
the $j,k$ entries of $Rr$ are odd and on each support position
$4Ru$ is four times an odd number. Its distance from
$`\{0,14,-14\}`$ is at least two. Thus at least another 22 is
required beyond the 1008 on the chosen positions, impossible.
Thus $d=6$ is impossible, as is $d=5$ with size difference one.

### At most five vertices of degree 49

For $d\le4$, (3) rules out $d\le2$, and rules out $d=3$ if
$a\ge1$ and $d=4$ if $a\ge2$. Indeed its right side increases
with $d$ and decreases with $a$ on this range. These restrictions
give the following bounds on the sizes $b_j$.

* At most one size is at most one, since two such sets would
  have $d\le2$.
* For equal sizes four or equal sizes five, a positive intersection
  gives $W=98$ and would require $d=6$ or $d\ge8$. Disjoint sets
  of size four give $W=98$ but $16d=128$, and disjoint sets of
  size five give $16d=160>154$. Thus at most one size four and
  at most one size five occur.
* Two sets of size two have $d=4$. So do two sets of size three,
  because $d=6$ was excluded. The two sizes cannot occur together,
  since their pair would require $d=5$ with size difference one,
  or $d\le3$ with $a\ge1$.

For $h$ sets of the same size $b=2$ or $3$, the residuals on the
other 54 positions after centering have pairwise squared distance
$98-16\cdot4=34$. Thus $34\binom h2\le h^2 f(b)$ by the variance
identity. Since $f(2)=629/54$ and $f(3)=477/54$, at most three twos
or two threes occur. In case there are three twos, a size one
would be at squared residual distance $98-16\cdot3-16/54$ from each
of them, and a size zero is excluded by $d\le2$. Taking the size
one with two of the twos contradicts
```math
 34+2(50-16/54)\le3(f(1)+2f(2)).
```
Thus at most three sizes in total are below four, proving the bound
five.

### The vertices of degree 56

Let $r$ be their number. Each such vertex has at least $57-s$
neighbours in $L$, and two have $\ell_i+\ell_j\ge m-30$ as in
the [earlier pair estimate](seidel_completion.md#counting-the-remaining-discrepancies).
For $2\le r\le11$ their average contribution $q_j-3-5\ell_j$ is thus at
most $m-3-5(m-30)/2\le4.5$. For $r=1$ the contribution is at most
$45-3-5\cdot3=27$.

For $r\ge12$ let $l$ be their mean value of $\ell_j$.
The symmetric difference of the binary neighbourhoods of a pair
has size at least $24+2A_{ij}$ by the forbidden distance and the pair
equation. Each of these vertices has $s-57+\ell_j$ nonneighbours in
$H$ other than itself. The sum of the pairwise symmetric differences
is therefore at least
```math
 13r(r-1)-r(s-57+l) .
```
On $L$ the mean size is $l$. On $H$ count the complements, of
mean size $s-56+l$. Counting pairs that differ in a coordinate
and applying Cauchy–Schwarz on each part gives
```math
 13-(s-44+l)/r\le F(l),\qquad
 F(x)=x-x^2/m+(s-56+x)-(s-56+x)^2/s .
```
Put $b=(m-3)/5$, $b'=s-56+b$. Then $F(b)<12.5$ and $F'(b)>1.35$.
For the first inequality $F(b)$ decreases as a function of $m$
from $m=45$, where its value is
$14.8-8.4^2/45-6.4^2/54$. Indeed its derivative is
```math
 (1-2b/m)/5+b^2/m^2-4(1-2b'/s)/5-(b'/s)^2<0
```
since $b\le8.8$, $b'\le6.4$, $m\ge45$ and $s\ge52$. The same
bounds give the second inequality directly. If $l<b$, the tangent
bound at $b$ yields
```math
 5r(b-l)\le 5(18.8-r/2)/1.35<50.
```
Thus in all cases the total of $q_j-3-5\ell_j$ over parameter six
is at most 50.

### Summing the contributions

Each vertex of parameter seven has $\ell_j\ge64-s\ge10$ and
contributes negatively to $c-3s$. Parameter one contributes at most
zero. For the $h\le5$ vertices of parameter five use (1). When $h\ge2$
their mean $\ell_j$ is at least $(m-37)/2$ by the
[pair bound](seidel_completion.md#one-scalar-test-in-place-of-the-degree-tests).
Thus each contributes on average at most
```math
 m/2-3-7(m-37)/4+\sqrt{14\delta}/2\le5.5+\sqrt{14\delta}/2.
```
For $h=1$ the bound $m/2-3+\sqrt{14\delta}/2$ suffices. Consequently
```math
 \frac{s(m-27)}9+\delta
 =c-3s\le 50+27.5+5\sqrt{14\delta}/2 .
```
But $s(m-27)/9\ge52\cdot18/9>50+27.5+175/8$, and
$5\sqrt{14\delta}/2-\delta\le175/8$. This proves the claimed threshold.

## Completion from 44 low degrees

The same modular test also suffices with **44** vertices of degree
14. It remains to exclude $m=44$, $s=55$. The possible positive
parameters are again $1,5,6,7$.

### At most six vertices of degree 49

Use the preceding discrepancy argument with all 44 low positions.
For $k_j=5$ write $b_j=|B_j|$ as before. The new squared residual
norm and pair bound are
```math
 f(b)=(1034-88b-16b^2)/55,\qquad
 W\le216-32a-(88-4d-8a)^2/55 .
```
Thus $b\le5$. We have $W=98$ or $154$, with 154 requiring
$a=0$ and $`d\in\{8,9\}`$, by $16d\le W$ and $d+2a\le10$.
The singleton argument following (4) still excludes $d=6$ and
$d=5$ with size difference one for $W=98$. Its estimate
$4|\mathbf1^tu|\le\sqrt{108}$ at $d=6$ becomes
$4|\mathbf1^tu|\le\sqrt{110}$, still giving $|\mathbf1^tu|\le2$.
The new pair bound excludes $d\le1$, $d=2$ with $a\ge1$, and
$d\le4$ with $a\ge2$.

Let $n_b$ count the sets of size $b$. For equal sizes 1 through 4,
the possible symmetric differences $d$ and the squared distances
between residuals are given below. They follow from the preceding
inequalities and the identity
```math
 \text{squared residual distance}=W-16d-16(b_j-b_k)^2/55 .
```

| Size | $d$ | Squared residual distance $D$ | Upper bound on $n_b$ |
| ---: | ---: | ---: | ---: |
| 1 | 2 | 66 | 2 |
| 2 | 4 | 34 | 6 |
| 3 | 4 | 34 | 3 |
| 4 | 8 | 26 | 2 |

The last column uses $D\binom{n_b}2\le n_b^2 f(b)$.
Two fives would require $d=10$ when disjoint and $d\ge8$ or
$d=6$ when meeting, all impossible. Thus $n_5\le1$.
At most two sets have size at most one, since a zero cannot occur
with another zero or a one.

If size three occurs, size four cannot. Indeed a three and a four
would have $d=7$, $d=5$ with size difference one, or $d\le3$
with $a\ge2$. A two and a three require $d=3$. Their squared
residual distance is $50-16/55$, so if both sizes occur there
cannot be a third set of either size, by
```math
 34+2(50-16/55)>3(2f(2)+f(3)).
```
Hence in the presence of a three there are at most six sets.
With neither a three nor more than one two, the same count holds.

Suppose $n_2\ge2$. The twos are disjoint. A zero or one requires
squared residual distance at least $50-16/55$ to every two,
by $d=2$ or $3$ respectively. Two ones cannot occur with a two,
and a single size below two cannot occur with three twos, by
the respective variance bounds
```math
 \begin{aligned}
 66+2(50-16/55)&>3(2f(1)+f(2)),\\
 3\cdot34+3(50-16/55)&>4(f(0)+3f(2)).
 \end{aligned}
```
This suffices when $n_2$ is two or three. Every four or five must
meet each two, since $d=6,7$ are impossible for those pairs.
Thus six twos stand alone, and five twos admit only an additional
five. If $n_2=4$, two fours are impossible. Each two and four
would have $d=4$ and therefore
```math
 6\cdot34+26+8(34-64/55)>6(4f(2)+2f(4))
```
contradicts the variance bound. This proves $h=\sum n_b\le6$.

### Averaging before projection

For $h\ge3$ let $B,l$ be the mean values of $b_j,\ell_j$ over
parameter five. Apply the projection argument for (1) to the
mean of the $h$ vectors $w_j$. The mean has squared norm at most
$49(h+1)/h$ since each pair has dot product at most 49 by
$W\ge98$. Consequently
```math
 \delta\ge h(44-2B-l)^2/(7(h+1)).
```
The total contribution of parameter five to $c-3s$, less $\delta$,
is at most
```math
 h(41-B-4l)-h(44-2B-l)^2/(7(h+1)).
```
For $3\le h\le6$, $0\le B\le5$ this is decreasing in $l\ge3.5$,
the latter inequality following from the pair bound. At $l=3.5$
the expression increases in $B$ and is therefore at most
$22h-30.5^2 h/(7(h+1))<20$, by convexity and the endpoints.
When $h=0,1,2$ inequality (1) gives the same upper bound. For
$h=1$ it gives $19+7/8$, and for $h=2$ it gives
$2(19-3.5^2)+14/4$ using again $l\ge3.5$.

For parameter six apply the preceding symmetric difference argument
with $m=44$, $s=55$ and $b=8.2$. Here
```math
 F(b)=15.4-8.2^2/44-7.2^2/55<13,\qquad F'(b)>1.35 .
```
For any positive count $r$ the tangent bound, when the mean contact
count is below $b$, gives total contribution at most
$5\cdot19.2/1.35<72$. When the mean is at least $b$ the contribution
is nonpositive. Parameters one and seven contribute at most zero,
since $\ell_j\ge9$ for parameter seven. This contradicts
```math
 c-3s-\delta=55\cdot17/9>20+72 .
```
This proves the 44-position claim under the modular hypotheses.
