# Normalization from 76 columns

This paper argument is outside the Lean verification record. It concerns
the [unrestricted sign families](outer_triangles.md#equiangular-sign-vectors).

**Claim.** Given at least 76 columns, orient all inner products to
be 49 and change row signs to give positive row sums. Every column
then has exactly 14 negative signs. Their indicators are symmetric
on the prescribed positions. In particular any such family admits
a [rational completion](outer_triangles.md#a-rational-completion)
with at most 23 rows left to check for integrality.

## General bounds

First take exactly 76. The [orientation argument](outer_triangles.md#recovering-a-graph-at-equality)
allows positive inner products and orders the distinct zero positions
first. Write $X_i=\mathbf1-e_i-2A_i$ for the columns, where $A_i$
is the binary column of negative entries, and $b_i=\mathbf1^tA_i$.
Let $y=X\mathbf1\ge0$, $T=\mathbf1^ty$. The orthogonal projection
onto the column space is
```math
 P=(XX^t-yy^t/77)/49 .
```
Its diagonal gives $y_i^2\ge77(75-49)$ on the first 76 rows and
$y_i^2\ge77(76-49)$ elsewhere. Thus the respective lower bounds
are 45 and 46 by parity. Every row has at most 15 negative entries.
Since $X^ty=49\cdot77\mathbf1$,
```math
 45(1+2b_i)\le T-49\cdot77,\qquad
 T\le 7\sqrt{99\cdot76\cdot77}<5330 .
```
Hence $b_i\le16$. On the 97 common signs of two columns there are
24 disagreements, so
```math
 b_i+b_j-24=A_{ij}+A_{ji}+2A_i^t A_j \quad(i\ne j).
 \tag{1}
```
Opposite parities would require one directed contact on every
cross pair. Each index can have at most $15+16=31$ such contacts.
Both parity classes cannot have size at most 31. Thus the weights
have common parity and the first 76 rows of $A$ form a symmetric
matrix $B$. Write $D^t$ for the remaining 23 rows.

Put $e_i'=14-b_i$ and $e=\sum_i e_i'$. From
$\mathbf1^tP\mathbf1\le99$, using the column sums $70+2e_i'$,
```math
 4\left(77\sum_i(e_i')^2-e^2\right)+280e\le1127 .
 \tag{2}
```

## Even weights

Put $c_i=(b_i-14)/2$ and $C=\sum_i c_i$. If some $b_i=16$ then
$T=5320-4C\ge3773+45\cdot33$, so $C\le15$.
Otherwise $C\le0$. Since $\sum_i c_i^2\ge |C|$, (2) excludes
$2\le C\le15$ by $672C-16C^2>1127$ there. For $C\le0$ a nonzero
integer vector would give
```math
 77\sum_i c_i^2-C^2=\sum_i c_i^2+\sum_{i<j}(c_i-c_j)^2
 \ge k+k(76-k)\ge76
```
for support size $k$, contradicting (2). At $C=1$, (2) forces
$\sum_i c_i^2=1$.

It remains to exclude one column $j$ of weight 16 and 75 columns
of weight 14. Call their index set $L$. By (1) the latter have
the [rational completion](outer_triangles.md#a-rational-completion)
on 99 positions. Every row therefore has at most 14 contacts in
$L$, by the [diagonal inequality](seidel_completion.md#excluding-intermediate-degrees).
For each $i\in L$ we have $A_i^t A_j+B_{ij}=3$. Summing gives
225. Yet each of the 16 positions of $A_j$ contributes at most 14
in total. A position in $L$ already uses one of its 14 contacts
on $j$, accounting for the addition of $B_{ij}$. Thus the sum is
at most 224, impossible.

## Odd weights

Put $u_i=(15-b_i)/2\ge0$ and $t=\sum u_i$. Now $T=5168+4t$
gives $t\le40$. As $e=2t-76$ and $\sum(e_i')^2\ge76$, (2) gives
$1776t-16t^2\le22103$, hence $t\le14$.
Call a prescribed position ordinary if $u_i=0$ and exceptional
otherwise. By (1)
```math
 B_{ij}+A_i^t A_j=3-u_i-u_j\quad(i\ne j).
 \tag{3}
```
In particular $u_i\le3$.

Write $\ell_j$ for the number of contacts in row $j$ of $A$,
$w_j=15-\ell_j$, and $a_i$ for the number of contacts in the
last 23 rows of column $i$. Thus $w_i=2u_i+a_i$ on the prescribed
positions. Summing (3) at $i$ gives
```math
 w_i+\sum_{j:A_{ji}=1} w_j=t+46u_i .
 \tag{4}
```
Indeed the left side is $15-\ell_i+15b_i-(A^tA\mathbf1)_i$.
Call a prescribed position saturated if $w_i=0$. There is at least
one. Otherwise at an ordinary $i$ the first term in (4) is $a_i$
and the $15-a_i$ prescribed contacts contribute at least $15-a_i$,
contrary to $t\le14$.

### Projection on the rows

Use the positive semidefinite matrix
```math
 R=49\cdot77(I-P)=3773I-77XX^t+yy^t .
```
For a saturated $s$ and any prescribed $i$, we have
```math
 R_{ii}=23+180w_i+4w_i^2,\qquad
 R_{si}=23-64w_i+308u_i .
 \tag{5}
```
In fact the diagonal follows from $y_i=45+2w_i$. For $s\ne i$,
row $s$ has no contacts in the last 23 positions of the symmetric
completion problem, so the two rows of $X$ have inner product
$26+2w_i-4u_i$ by (3). The formula also holds for $s=i$.
All saturated positions therefore represent the same vector in a
Gram representation of $R$, of squared norm 23.

For ordinary $i$, Cauchy applied to (5) gives
$4004w_i^2\le7084w_i$, hence $w_i\le1$.
For exceptional $i$, $w_i\ge4$. Otherwise $u_i=1$ and
$`w_i\in\{2,3\}`$, for which $R_{si}\ge139$ and
$23R_{ii}\le23\cdot599<139^2$.
Two ordinary positions with $w_i=w_j=1$ cannot use different
tail rows. Otherwise their rows of $X$ have inner product 30 by
(3), giving $R_{ij}=-101$. Both have diagonal 207 and inner
product $-41$ with the common saturated vector. Their sum would
give $82^2\le23(414-202)$, which is false.

Thus at most one tail row $h_0$ touches ordinary positions.
If there is none, designate an arbitrary tail row as $h_0$.
There are $k\le15$ ordinary positions with $w_i=1$, all touching
$h_0$. The set $S$ of saturated positions has size at least
$76-14-15=47$.

### The other tail rows

For a tail row $h\ne h_0$ let $E_h$ consist of the exceptional
positions touching $h$ that have at least one neighbour in $S$.
For $s\in S$ let $c_{sh}$ count its neighbours in $E_h$. Then
```math
 R_{sh}=-45+64\ell_h-308c_{sh}.
```
This follows by expanding the row inner product
$45-2\ell_h+4c_{sh}$. Thus $c_{sh}$ is constant over $s$.

Suppose $E_h$ is nonempty. Two of its members already have the
common contact $h$, so by (3) they have no common neighbour in
$S$. The sets of neighbours in $S$ therefore partition $S$, and
$c_{sh}=1$. Each member has at most eleven prescribed neighbours
by (5), so $|E_h|\ge5$. Both members of every pair have $u_i=1$
by (3). Moreover $|E_h|\le\ell_h\le8$, since
```math
 (64\ell_h-353)^2\le23\big((76-2\ell_h)^2-27\cdot77\big)
```
fails at nine and the left side increases and the right decreases
up to fifteen. Each member has $a_i=w_i-2\ge2$ tail contacts.

Two distinct sets $E_h,E_g$ with $h,g\ne h_0$ can share at most
one member by (3). Likewise at most one member of $E_h$ can touch
$h_0$. Consequently every nonempty $E_h$ meets some other nonempty
$E_g$. If $|E_h|=5$, its common member with $E_g$ covers at most
eleven vertices of $S$. Each of its four other members covers at
most seven. Indeed its neighbours miss the common member's part of
the partition for $E_g$ and meet every other part at most once by
(3). This gives $|S|\le11+4\cdot7<47$. Hence every nonempty set
has size at least six.

Let $b$ count these nonempty sets. Counting pairs of exceptional
positions gives $15b\le\binom{14}2$, hence $b\le6$. Each nonempty
set meets at least five others, since all but at most one member
need another contact away from $h_0$ and all the intersections have
size at most one. Thus if $b>0$ then $b=6$. The union would have
at least $6\cdot6-\binom62=21$ members, exceeding 14. It follows
that all the sets are empty.

### The last odd case

Every exceptional position has at least two tail contacts. This
was shown for $u_i=1$. If $u_i\ge2$ and $w_i\le2u_i+1\le7$,
then (5) gives $R_{si}\ge319$ and $23R_{ii}\le23\cdot1479<319^2$.
Thus no exceptional position has a neighbour in $S$, since it
would belong to a nonempty $E_h$.

By (4) every $s\in S$ has exactly $t$ neighbours among the $k$
ordinary positions with $w_i=1$. Thus
$t|S|\le14k\le210$ and $47\le |S|$, giving $t\le4$.
Now these $k$ positions also have no exceptional neighbour, since
in (4) this would give $t\ge1+4$. For an exceptional $i$ and
$s\in S$ there is consequently no adjacency or common contact.
By (3) $u_i=3$, so if there is any exceptional position it is
unique and $t=3$.

If there is none, (4) gives $w_i=0$ at every prescribed position.
The matrix $B$ then gives a graph with parameters $(76,15,2,3)$.
If there is one, take the 75 ordinary positions together with
$h_0$, joining $h_0$ to the $k$ positions with $w_i=1$. Each of
the latter has $2-w_{h_0}$ neighbours among the $k$ by (4), and
each saturated position has three. Thus
$3(75-k)=(12+w_{h_0})k$. Since $\ell_{h_0}\ge k$,
```math
 225=(15+w_{h_0})k\le(30-k)k=225-(15-k)^2 .
```
Hence $k=15$ and $w_{h_0}=0$.
The 75 ordinary columns have all their contacts in these 76
positions, and (3) and these counts again give parameters
$(76,15,2,3)$. This is impossible in both cases. Away from the
constant vector the eigenvalues would be 3 and $-4$, so zero trace
would require the multiplicity of $-4$ to be $(15+75\cdot3)/7$.

## Larger families

Take any 76 columns. Their normalized row sums are at least 45.
There are at most 23 further columns, so their inclusion preserves
all row signs. This applies to every 76-subset and proves the
claim for larger families as well. The argument forces the ordinary
degree and pair equations on the prescribed columns. Integrality
of a completion remains a separate condition.

## An equivalent construction on 76 columns

The following additional test uses just the prescribed columns.
Take 76 sign columns as above and normalize them. Form $D$ of
size $76$ by $23$ as above. Require
```math
 \#\{j:e_j^t\in\mathop{\mathrm{row}}\nolimits_{\mathbb Z}(D)\}\ \ge11.
 \tag{6}
```
Here membership means an integer linear combination of rows.

**Criterion.** A Conway graph exists if and only if there are 76
compatible columns passing (6). Every family passing (6) has a full
extension.

Indeed write the rational completion with blocks $B,D,D^t,F$.
The equation $DF=2J-(B+I)D$ makes each indicated row of $F$
integral. Such a row of the full matrix is hollow and binary by
the [diagonal identity](outer_triangles.md#a-rational-completion).
Thus at least 87 columns are binary adjacency columns, and the two
graph equations give their required sign Gram matrix. The
[87-column proof](extension_87.md) supplies a full extension.

### Finding a suitable set in every graph

For the converse it is essential that one can choose the prescribed
positions. In a graph choose a vertex $o$. Its fourteen neighbours
are paired, by the one common neighbour on every edge. Every other
vertex apart from $o$ has precisely two neighbours among the fourteen.
Each nonpaired pair occurs once in this way, as it has one common
neighbour besides $o$, necessarily outside the fourteen.

Choose six vertices in three whole pairs as the first six distinguished
rows. The set $U$ consisting of the eight remaining neighbours and
the exterior vertices indexed by nonpaired pairs among these eight
has size $8+\binom82-4=32$. It is disjoint from the six rows
and has no contact with them.

We will choose five further distinguished rows, each outside the
current $U$ with at least one neighbour in it. Reserve one such
neighbour as the pivot of that row. Remove all its neighbours from
$U$ and, if necessary, discard further positions to reach the next
size in the table. At all steps exclude previously reserved pivots
from the choice of row.

| Current size $n$ | $L$ | Maximum number of contacts | Next size |
|---:|---:|---:|---:|
| 32 | 6 | 5 | 27 |
| 27 | 6 | 5 | 22 |
| 22 | 5 | 4 | 18 |
| 18 | 4 | 3 | 15 |
| 15 | 4 | 3 | 12 |

For the justification put $z_x=|N(x)\cap U|$. The graph equations
give $\sum_x z_x=14n$ and
$\sum_x z_x^2=12n+2n^2-\sum_{x\in U}z_x$. Thus
```math
 \sum_{x\notin U} z_x(z_x-L)
 \le n\left(12+2n-14L+(L-1)^2/4\right)
```
by bounding $(L-1)z_x-z_x^2$ on $U$. The five upper bounds are
$-56,-1269/4,-220,-207/2,-705/4$, all strictly below $-36$.
At most four earlier pivots are excluded, each contributing at
least $-9$. Hence some available $x$ has $1\le z_x<L$.
Previous distinguished rows all have zero contacts at this step.

Finally give each of the first six distinguished rows its own
pivot. Its eight options are the exterior vertices indexed by it
and one of the eight originally unselected neighbours of $o$.
These pools are disjoint, lie outside the initial $U$, and lose
at most five options apiece to the five later distinguished rows.

Omit the eleven pivots and the final twelve positions of $U$.
In the remaining 76 positions the distinguished rows have a unit
lower triangular matrix on the pivots in selection order, and
vanish on the final $U$. Thus they generate the eleven required
coordinate rows over the integers. The graph sign columns are
already in the normalization above because at most 23 columns have
been omitted from full row sums 70. This proves necessity.

The test can equivalently require this triangular pattern after
reordering positions. It does not show that arbitrary sets of 76
compatible lines complete.

## If only ten coordinate rows are available

When (6) supplies ten rows, recover those rows by the same argument.
The result is 86 columns. Let $D'$ be their incidence block on the
other thirteen positions and put $E=\binom{D'}{\mathbf1^t}$.
The [fractional row argument](fractional_rows.md#the-centered-incidence-kernel)
gives the following further sufficient tests for completion.

* If the quotient of $\mathbb Z^{13}$ by the integral row span of
  $E$ is finite of order at most six, the family completes.
* If the rational kernel of $E$ is a line and its primitive integral
  generator has a zero entry or squared norm less than 72, the family
  completes.

Indeed, failure would require all thirteen rows of the rational
completion to be fractional. Their labels vanish on the rows of
$E$ in the sense that the indicated linear combinations are zero
modulo integers. They therefore generate a quotient of the displayed
abelian group. Their order as a group is at least seven. In the
singular case the [two possible choices of eigenvalue](fractional_rows.md#consequence-for-real-null-vectors)
give the stated support and norm tests. These are sufficient tests
on the recovered 86 columns. It remains open here whether arbitrary
76 columns must supply ten coordinate rows.
