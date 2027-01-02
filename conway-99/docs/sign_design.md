# The extension maximum of the triangle construction

The [order 99 problem](../lean/Conway99/MathlibStatement.lean) is marked
open in [Brouwer's table](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html).
For the [unrestricted sign vectors](outer_triangles.md#equiangular-sign-vectors)
let $M(X)$ denote the largest size of a family of lines containing
the specified lines $X$. All dot products below are over the integers.
These are paper arguments outside Lean.

**Claim.** For the first 27 columns of the
[triangle construction](outer_triangles.md#a-partial-family-of-33-words),
$M(X)=33$. This is a maximum over all extensions of the 27, including
ones that change or omit the displayed six additional columns. The
[previous obstruction](outer_triangles.md#why-changing-the-signs-cannot-work)
ruled out a full graph. Here an exterior position cannot be used even
for a single additional column.

We retain the labelling and table there. The three triangle vertices
are $t_A,t_B,t_C$. A wing has two signed labels on each of the six
axes $`\{\infty\}\cup\mathbb F_5`$. The prescribed columns are those
of the triangle and the wings $A,B$. The remaining positions are the
wing $C$ and the 60 exterior positions.

## The sign vectors force ordinary contacts

Use the overall sign convention $x_i=\mathbf1-e_i-2v_i$ where $v_i$
is the binary vector of contacts, zero at $i$. The 27 prescribed
vectors have 14 contacts each. Orient all further vectors to have
inner product 49 with these and one another, as in the
[orientation argument](outer_triangles.md#recovering-a-graph-at-equality).
Their holes are distinct.

For one new hole $y$ put $b=|v_y|$ and $N_{iy}=v_i^tv_y$. Counting
24 disagreements on the 97 common signs gives
```math
 b-10=(v_i)_y+(v_y)_i+2N_{iy}.
 \tag{1}
```
If $b$ is even the two contacts agree. An exterior $y$ then selects
no triangle vertex and two vertices in $A$. A $y$ in $C$ selects
$t_C$ and one vertex in $A$. Thus $N_{t_A,y}=2$ in either case, and
(1) gives $b=14$.

If $b$ is odd the two contacts disagree. An exterior $y$ selects all
three triangle vertices and ten vertices in each of $A,B$. A $y$ in
$C$ selects $t_A,t_B$ and eleven vertices in each of $A,B$. Thus
$N_{t_A,y}=12$, giving $b=35$ and $N_{iy}=12$ at every prescribed
position. In particular $N_{t_C,y}=12$ forces ten contacts in $C$.
At most two exterior contacts remain. A prescribed vertex in $A$
has just four contacts outside the exterior, so cannot share twelve
contacts with $y$.

It follows that all columns have 14 contacts and the contacts are
symmetric on prescribed positions, including any new columns. Each
pair shares two contacts minus its adjacency indicator.

## A signed relation on the six axes

Let $Q$ have zero diagonal, ones at $(\infty,j),(j,\infty)$ for
finite $j$, and $Q_{ij}=\chi(i-j)$ for finite axes, where $\chi$
is the quadratic character modulo five. Then $Q^2=5I$ by the
[displayed actions on the three pairs](outer_triangles.md#the-matching-is-forced).
For an exterior position $z$ let $a_z,b_z$ be the signed incidence
vectors of its two contacts in $A,B$ respectively. Write $t_z=+1$
on lines $P,S,T$ of the table and $-1$ on $Q,R,U$, on both copies.
Substituting the displayed actions gives
```math
 Qa_z=t_z(a_z+2b_z),\qquad Qb_z=t_z(2a_z-b_z).
 \tag{2}
```

Every signed pair on distinct axes occurs exactly once as $a_z$.
On its support the first equation determines $t_z$, and then
determines $b_z$. This permits a useful relabelling. The signed
permutation matrices $D$ such that $QD=\delta DQ$ for
$\delta=\pm1$ act on the exterior positions by sending
$(a,b,t)$ to $(Da,Db,\delta t)$. They act transitively on the
signed pairs. To see this, translations of the finite axes commute
with $Q$. Inversion interchanging zero and infinity, with multiplier
$\chi(i)$ at each nonzero finite axis and multiplier one at zero
and infinity, also commutes with $Q$. These operations send any
two axes to $\infty,0$. Multiplication of finite axes by two, with
a sign change at infinity, anticommutes with $Q$ and fixes the two
axes as a set. An overall sign change is also available. Thus the
two signs can be prescribed independently. These relabellings,
applied to the three wings simultaneously, preserve the 27 columns
as a labelled incidence system up to permutation.

## No exterior position extends the 27

Suppose $y$ is exterior. Its contacts in the three wings have sizes
$2,2,2$ by the triangle equations. Write $c_y$ for the signed
incidence vector in $C$, allowing two opposite signs on one axis
at this stage. Let $Z$ be the eight exterior contacts. Subtract the
common-neighbour equations at the two signs of each axis in $A$,
then in $B$. The mate term cancels the adjacency indicator, giving
```math
 \sum_{z\in Z}a_z=-b_y-c_y,\qquad
 \sum_{z\in Z}b_z=-a_y-c_y .
```
Consequently
```math
 5\sum_{z\in Z}t_z b_z
 =Q\sum_{z\in Z}(2a_z-b_z)
 =t_y(-3a_y+4b_y)-Qc_y .
```
Reduction modulo five and (2) give $Qc_y\equiv Qb_y$. Each entry
on either side has absolute value at most two, so this is equality
over the integers. Hence $c_y=b_y$.

Relabel to take $y$ to the first copy of $P_0$. Write
$a=e_\infty+e_0$, $b=e_1+e_{-1}$, so $a_y=a$, $b_y=b$ and
$t_y=1$. The last identity gives $\sum_Z t_z b_z=-a+b$.
Similarly $Q\sum_Z(a_z+2b_z)=5\sum_Zt_z a_z=-10a$.
For $`Z_\pm=\{z\in Z:t_z=\pm1\}`$ we obtain
```math
 \sum_{Z_+}a_z=-a-b,\qquad \sum_{Z_-}a_z=a-b,
 \qquad
 \sum_{Z_+}b_z=-a,\qquad \sum_{Z_-}b_z=-b .
 \tag{3}
```

Adding the two common-neighbour equations at an axis in $A$ shows
that the total unsigned counts of $A$ contacts in $Z$ are
$4\mathbf1-2a-2b$. In $B$ they are $4\mathbf1-a-3b$.
Thus each of $1,-1$ occurs just once in $B$, negatively in $Z_-$.
In $A$ each of $\infty,0,1,-1$ occurs once in each of $Z_+,Z_-$
by (3).

* In $Z_+$ the contact on $\infty$ in $A$ comes from $P_x$. Its
  $B$ pair $x\pm1$ must avoid $1,-1$, so $x=\pm1$. The contact on
  zero in $A$ cannot come from $P_x$ or $T_x$, since a $T_x$
  containing zero in $A$ has $x=\pm1$ and meets $1$ or $-1$ in $B$.
  It therefore comes from $S_{\pm2}$ and also uses one of $1,-1$
  in $A$. Both of these available $A$ occurrences in $Z_+$ have
  now been used. Any $T_x$ avoiding $1,-1$ in $B$ has $x=\pm2$
  and uses one of $1,-1$ in $A$. Hence no $T_x$ occurs.
* At infinity there are two $A$ occurrences and three $B$ occurrences
  across $Z$. Exactly three of the eight positions leave infinity
  unused. These would all have to be $U_x$. But $U_0$ has opposite
  signs in $B$ at $1,-1$, and both are required to be negative.
  Every other $U_x$ uses at least one of $1,-1$ in $A$. There are
  only two such occurrences in $Z_-$.

This contradiction excludes all exterior columns.

## At most three axes in the remaining wing

For any new column at $j^\epsilon$ in $C$ the triangle equations
give one mate in $C$, one contact each at $j^\epsilon$ in $A,B$
and ten exterior contacts. The
[forced mate argument](outer_triangles.md#the-matching-is-forced)
uses only these data and the 27 columns. Thus the mate is
$j^{-\epsilon}$. The ten exterior contacts must all have $j$
unused, and each signed label on every other axis in either of
$A,B$ occurs twice among them.

Choose a single representative column from every occupied axis in
$C$. On the 20 exterior positions leaving $j$ unused, attach signs
$f_j=+1$ to its ten contacts and $-1$ to the rest. We determine
the necessary forms of this function.

First let $j=\infty$. The positions are both copies of $T_x,U_x$.
Write $h_x,k_x$ for the means of $f_\infty$ on these two pairs of
copies respectively. For a function on $\mathbb F_5$ put
$L_r f(i)=f(i-r)+f(i+r)$. The unsigned axis counts in $A,B$ give
```math
 L_1h+L_2k=L_2h+L_1k=0 .
```
Since $L_1+L_2=J-I$ is invertible and
$(L_1-L_2)^2=5I-J$, we have $h=-k$ constant.
If this constant is nonzero, the signs agree on every pair of
copies. Otherwise the signs reverse on every pair. In the reversing
case let $p_x,q_x$ be the first-copy signs on $T_x,U_x$.
With $\Delta_r f(i)=f(i-r)-f(i+r)$, the signed axis counts give
```math
 \Delta_1p+\Delta_2q=\Delta_2p-\Delta_1q=0 .
```
The operators commute and $\Delta_1^2+\Delta_2^2=J-5I$. Thus $p,q$
are constant. Assign this reversing axis the parameter $pq$.

The signed relabellings above show that at any finite axis $j$
the same dichotomy holds, with at most four reversing functions.
All four reversing functions are given by the
[finite-axis sign table](outer_triangles.md#a-partial-family-of-33-words)
with independent $`\alpha_j,\beta_j\in\{\pm1\}`$. Indeed its two
coefficient sums vanish separately in $A$ and $B$, as checked
there, and the two signs on $U_j,T_j$ distinguish the four functions.
Assign the parameter $\alpha_j\beta_j$.

Two occupied axes $j,k$ are simultaneously unused on exactly four
positions. Each representative selects two of the four, since the
other eight of its ten contacts have $k$ in $A$ or $B$ when the
representative is at $j$, and conversely. Exactly one selection is
common by the pair equation in $C$, the other common neighbour
being $t_C$. Thus all four sign pairs of the two functions occur
once.

Two axes constant on copies cannot meet this condition. For two
reversing axes the products of first-copy signs on the two lines
must be opposite. For two finite axes these products are
$-\alpha_j\alpha_k$ and $-\beta_j\beta_k$ in some order, from the
$P,R$ or $Q,S$ rows of the table. For infinity and a finite $j$
the products are $p\beta_j$ and $q\alpha_j$. In both cases the
parameters must be opposite. There can therefore be at most two
reversing axes and at most one axis constant on copies.

Each axis supplies at most two columns. This gives
$M(X)\le27+2\cdot3=33$. The displayed 33 columns attain equality.

## All extensions of the 27 columns

The conditions also suffice. Choose one axis constant on copies
and two reversing axes with opposite parameters. On each axis
assign complementary ten-sets to its two labels in either order.
The constant-on-copies function at infinity takes opposite values
on the $T$ and $U$ rows. Its unsigned counts are balanced because
each other axis occurs equally often in the two rows in either
wing, and the two copies cancel in the signed counts. The
relabellings give the same conclusion at every other axis. The
reversing functions have the required counts by construction.

Each label selects its ten exterior contacts, $t_C$, its mate and
the identical signed labels in $A,B$. This gives the pair equations
against the original 27. The two labels on an axis have only
$t_C$ in common. For two reversing axes, opposite parameters give
all four sign pairs once. For a constant-on-copies axis paired with
a reversing axis, the former selects one whole pair of copies and
the latter one of each pair. The two corresponding columns thus
have exactly one common exterior contact besides $t_C$.

Conversely, if both labels on an axis are prescribed, their
ten-sets must be complementary since they already share $t_C$.
Every family extending the 27 can therefore be enlarged to 33
by filling in any missing types, parameters and mates. There are
exactly
```math
 6\binom52\cdot2\cdot2^3=960
```
such families of size 33 on the fixed labels. The factors choose
the constant-on-copies axis, the two reversing axes, the assignment
of opposite parameters and the three orders of the complementary
ten-sets. This count does not quotient by relabellings.

## A different design on 35 positions

Here the proposed 35 prescribed positions are the triples of a
seven-element set. Take their adjacency matrix $K$ to be that of
the Kneser graph, so two triples are adjacent when disjoint.
Require degree 14 in each column. The binary incidence $D$ of the
other 64 positions against these 35 triples must satisfy
```math
 DD^t=12I+2J-K-K^2=9I+J+L ,
```
where $L$ joins triples meeting in one element. Indeed each triple
has four disjoint triples, and distinct triples have one common
disjoint triple if they meet in two elements and none otherwise.
The equation is sufficient as well for the 35 prescribed columns,
because its diagonal gives the ten remaining contacts per triple.

Consider including the 30 labelled Fano planes as columns of $D$,
using their seven triples each. There are $7!/168=30$ distinct
relabellings of the lines of the binary projective plane on seven
points. Its automorphisms are the invertible linear maps on
$\mathbb F_2^3$, since the line through two nonzero distinct
vectors contains their sum. Permutation symmetry and counting
incidences give six planes on each triple. Every pair meeting in
one element is contained in two planes, since each triple has 18
such partners and $6\cdot6/18=2$. All other pairs lie in no
common plane. These 30 columns contribute $6I+2L$.

**Obstruction.** This choice cannot be completed even to the 35
prescribed columns. The remaining Gram matrix would be $3I+J-L$.
Adjoin an eighth point to each triple and regard its four-set and
complement as an unordered partition of the eight points. Call two
partitions skew if a part of one meets a part of the other in one
or three elements. The residual incidence must cover each skew
pair once, cover no other pair, and use each partition four times.

Fix a partition $U\mid V$. Its 16 skew neighbours correspond to
swapping one $u\in U$ with one $v\in V$. Two such neighbours are
skew to each other precisely when they agree in one of $u,v$.
Consequently a set of mutually skew partitions through $U\mid V$
has at most five members. Each of the four sets through a partition
must have size five to cover its 16 skew neighbours. Each such set
is determined by a fixed three-subset $H$, consisting of the five
partitions with $H$ contained in a part. This follows by fixing
one of $u,v$ in the swap description.

Two skew partitions belong to exactly two such five-sets, indexed
by the two disjoint three-subsets where their parts intersect in
three points. Conversely any disjoint three-subsets $H,H'$ arise
this way, by distributing the two remaining points between them
in the two possible ways. Exactly one of $H,H'$ must therefore
index a chosen five-set. This would give a two-colouring of the
Kneser graph on triples of eight points. On seven of the points,
labelled modulo seven, the triples $`\{i,i+1,i+2\}`$ in steps
$i\mapsto i+3$ form an odd cycle. This is impossible.

The obstruction assumes all 30 Fano columns. It leaves the general
binary factorization of $9I+J+L$ open.

## Fifteen Fano planes already suffice for the obstruction

Take just the even relabellings of a single Fano plane in the
35-position design. Its linear automorphisms are even permutations
of the seven points, since the elementary coordinate swaps and
shears each exchange two pairs of points. Hence there are 15 such
planes. The alternating group remains transitive on pairs of
triples meeting in one element, since the two unused points admit
a transposition. The 15 columns thus contribute $3I+L$ and the
remaining 49 would have to contribute $6I+J$.

**Claim.** There do not exist 35 seven-element subsets of 49
points meeting pairwise in exactly one point.

The argument below gives a structural exclusion. For comparison,
[Gao, Definition 2 and main theorem](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v25i4p10/pdf)
gives the stronger maximum 25 on at most 43 points with a
computer-assisted proof. We do not use that bound.

Call the sets lines. No point lies on more than seven lines, since
a line avoiding it would have to meet all these lines in distinct
points, and a common point of all 35 lines would require 211 points.
If some point lies on seven lines, their union of 43 points contains
every line. Otherwise the valencies on each line sum to $34+7=41$,
so there are six points of valency six and one of valency five on
each line. The total number of used points is then
$35\cdot6/6+35/5=42$.

Pad to 43 points. When a point has valency six, the point and the
six points not joined to it by a line form a further line. Indeed
any line avoiding the point meets the six lines through it in six
distinct places. Keep adding such lines. If $N$ is the resulting
line-by-point incidence matrix, $r=N^t\mathbf1$, $d=7\mathbf1-r$,
and $`s=43-\#\{\text{lines}\}`$, counting gives
```math
 NN^t=6I+J,\qquad
 \sum_i d_i=7s,\qquad
 \sum_i d_i(d_i-1)=s(s-1).
```
Here $0\le s\le8$ by rank and the original size. No $d_i$ equals
one, so $s=0$ or $s=8$ with every nonzero $d_i$ equal to two.

### A rational completion in rank eight

In the second case put $E=6I+J-N^tN$. Its diagonal is $d$, and
its off-diagonal entries are zero or one. Direct multiplication
gives
```math
 E\mathbf1=7d,\qquad E^2=6E+dd^t.
```
Thus $Ed=14d$, and on $d^\perp$ the eigenvalues are zero or six.
The trace is 56, so $E$ is positive semidefinite of rank eight.
Its nonzero columns have diagonal entry two, and their graph of
nonzero mutual entries is connected by the displayed identity for
$E^2$.

We show that $E=R^tR$ for a rational matrix $R$ with eight rows.
Take real vectors with Gram matrix $E$, ignoring the zero vectors.
Their integral span is an even lattice. Indeed the scalar products
are integral and a basis chosen among the vectors gives coordinates
with a common bounded denominator. Its vectors of squared norm two
are the roots. Choose a linear functional nonzero on every root
and call a root positive if the functional is positive. Take the
positive roots that cannot be expressed as a sum of two positive
roots. Every positive root is an integral sum of these simple roots
by descent through the finite set of positive values.

Two distinct simple roots have inner product zero or $-1$, since
inner product one makes their difference a root. They are linearly
independent. In a nontrivial dependence, separating positive and
negative coefficients would give equal vectors with nonpositive
mutual inner product and positive functional value. Thus there are
eight simple roots. Their graph, joining pairs of inner product
$-1$, is connected. Each original vector is supported in just one
component, since two nonzero orthogonal integral parts would have
total squared norm at least four. The connectivity for $E$ and
spanning property then give connectivity for the simple roots.

Positive definiteness excludes cycles, degree at least four and two
vertices of degree three. For a cycle use coefficient one around it.
For four neighbours use coefficient two at the centre and one on
the neighbours. For two branch points put two along their joining
path and one on two off-path neighbours at each end. In each case
the proposed squared norm is at most zero. Hence the graph is a
path or has three arms of lengths $a\le b\le c$ with $a+b+c=7$.
The Schur complement at the centre requires
```math
 (a+1)^{-1}+(b+1)^{-1}+(c+1)^{-1}>1 ,
```
since the tridiagonal path Gram matrix of order $a$ has determinant
$a+1$ by the two-term recursion. This forces $a=1$ and $b\le2$.

Each of these Gram matrices has a rational realization in dimension
eight. The path uses $e_i-e_{i+1}$ in dimension nine. Reflection
with normal $\mathbf1-3e_9$ sends its span to the first eight
coordinates. For the branched graphs start with $e_i-e_{i+1}$ for
$1\le i\le7$ in dimension eight. Add $e_7+e_8$ for arms $1,1,5$,
or $(-1,-1,-1,1,1,1,1,1)/2$ for arms $1,2,4$. The original roots
are integral combinations of the simple roots, proving the
assertion about $R$.

### The rational obstruction at three

In either case there is now a rational square matrix $W$ of order
43 with $W^tW=6I+J$, obtained by appending $R$ to $N$ if needed.
A rational orthogonal reflection can send $W\mathbf1$ to
$7\mathbf1$, since they have the same squared norm. Use the
identity if they agree already. We may therefore suppose
$W\mathbf1=W^t\mathbf1=7\mathbf1$. Restriction to $\mathbf1^\perp$
gives a rational matrix $T$ satisfying
```math
 T^tGT=6G,\qquad G=I_{42}+J_{42}
```
in the basis $e_i-e_{43}$. The determinant of $G$ is 43.

Work over the rationals with denominators prime to three, so $G$ is
unimodular. Write $T=U\mathop{\mathrm{diag}}(3^{s_i})V$ with $U,V$
unimodular there and the 42 integer exponents in increasing order.
This is Smith form after clearing denominators. Since
$G^{-1}T^tG=6T^{-1}$, the exponents satisfy
$s_i=1-s_{43-i}$. Exactly 21 are positive. For those indices the
vectors $V^{-1}e_i$ reduce to 21 independent vectors modulo three
and their images under $T$ vanish modulo three. Their pairings under
$G$ are divisible by three, by dividing the pairings of their
images by six. This gives a totally isotropic half-dimensional
space over $\mathbb F_3$. In a basis beginning with that space the
Gram matrix has determinant $(-1)^{21}$ times a nonzero square, by
the zero upper left block. This contradicts $43\equiv1\bmod3$.

Thus even one parity class of Fano columns prevents completion.
The general binary factorization on 35 positions remains undecided
by these tests.
