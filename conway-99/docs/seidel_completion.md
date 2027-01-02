# Seidel interpolation and completion

These are paper arguments for the [locked question](../lean/Conway99/MathlibStatement.lean#L95).
The unrestricted existence question is open here. There are two
different notions of input size.

* With [87 one-zero sign vectors](extension_87.md)
  and absolute dot products 49 the completion argument constructs the
  remaining lines with no additional tests.
* In the criterion below one prescribes at most 42 columns. The
  remaining entries are determined over $\mathbb F_7$. Conditions on
  those entries are essential to the argument. There is no assertion
  that arbitrary families of 42 lines extend.

## Interpolation

Write $S=I+2A-J$ for the Seidel matrix of a graph. For a solution
its reduction has rank $r\le42$ by [residue_seidel_bound](../lean/Conway99/ResidueLattice.lean#L84).
Then $S^2=49(I+J)$ and the row sums are $-70$ before reduction.
By the [distance estimate](outer_triangles.md#the-row-code-has-minimum-distance-at-least-fourteen)
the row span over $\mathbb F_7$ has minimum distance at least 14.

Consequently any 86 positions contain a set $K$ indexing a column
basis. Indeed a smaller rank on those positions would give a nonzero
row combination supported on the other 13 positions. Put $X=S_{*,K}$
and $B=S_{K,K}$. Over $\mathbb F_7$,
```math
 B\text{ is invertible},\qquad S=XB^{-1}X^t .
```
If $Ba=0$, then $Xa$ vanishes on $K$ and is a row combination by
symmetry. The basis property forces $Xa=0$ and hence $a=0$. Each
column of $S$ is recovered by matching its entries on $K$.

Conversely, take $1\le r\le42$, $|K|=r$, and a $99$ by $r$ matrix
$X$ over $\mathbb F_7$ satisfying
```math
 B=X_{K,*}=B^t,\quad \det B\ne0,\qquad
 X^tX=0,\qquad X^t\mathbf1=0 .
```
Form $T=XB^{-1}X^t$. It is symmetric, $T^2=0$, $T\mathbf1=0$,
$T_{*,K}=X$ and its image is the column span of $X$. Require the
diagonal of $T$ to vanish and all other entries to be $\pm1$.
Use the ordinary integer signs for the rest of the argument. Put
$T=I+2A-J$ on lifting, so $A$ is hollow, symmetric and binary.

The additional distance condition needed for the converse is only
that **no two columns of $`T`$ differ in exactly twelve positions**.
This follows in the forward direction from distance at least 14.
It is a condition on the interpolated columns, with no minimization
over linear combinations.

## Degree and common-neighbour constraints

Let $b_i$ be the degree in $A$, $n_{ij}$ the number of common
neighbours for $i\ne j$. The equations in the field give
```math
 b_i\equiv0,\qquad n_{ij}+A_{ij}\equiv2\pmod7 .
```
Indeed $2b_i-98$ vanishes modulo seven, and expansion of $T^2$ then
gives the second congruence. Degree zero would contradict it. At a
vertex of degree seven, every neighbour would have exactly one
neighbour among these seven, since the common count is at most six.
A matching cannot cover seven vertices. Write
```math
 b_i=14+7k_i,\qquad n_{ij}+A_{ij}=2+7p_{ij},
 \qquad k_i,p_{ij}\in\mathbb Z_{\ge0}.
```
Put $p_{ii}=0$. The distance between two different sign columns is
```math
 2+b_i+b_j-2A_{ij}-2n_{ij}
 =26+7(k_i+k_j)-14p_{ij}.
 \tag{1}
```
In particular whenever $k_i=k_j=0$ the forbidden distance twelve
forces $p_{ij}=0$. Thus the set $`L=\{i:k_i=0\}`$ already satisfies
all pair equations internally, regardless of how its vertices were
obtained. Put $m=|L|$, $H=L^c$ and $s=|H|=99-m$. Here $m$ counts
vertices, independently of the square-space dimension in other notes.

**Claim.** Each of the following hypotheses suffices for $A$ to
solve Conway's problem.

1. At least 48 degrees are 14.
2. At least 35 degrees are 14 and all degrees are less than 49.
3. There are at most 944 edges.

In particular any one test on $T$ gives a necessary and sufficient
existence criterion with the interpolation hypotheses above.

## Excluding intermediate degrees

Assume $s>0$. The columns $r_i=e_i+2A_i$ at $i\in L$ have coordinate
sum 29 and Gram matrix $49I+8J$. As in the
[rational completion](outer_triangles.md#a-rational-completion),
there is a symmetric real $R$ with these columns, row sums 29 and
$R^2=49I+8J$. This uses the symmetry of the prescribed entries.
Write $\widetilde A=(R-I)/2$, agreeing with $A$ on all pairs meeting
$L$. On the perpendicular space to the constants its eigenvalues
belong to $`\{3,-4\}`$.

For $j\in H$ write $k=k_j$, $x=e_j+2A_j$ and
```math
 v=(Rx-8\mathbf1)/7 .
```
Since $x^tx=57+28k$ and $\mathbf1^tx=29+14k$, we get
```math
 \mathbf1^tv=7+58k,\qquad v^tv=49+28k+32k^2 .
```
On $L$, $v_i=4p_{ij}$ by the pair equation. Hence
$v_i(v_i-4)\ge0$ on $L$, while $v_i(v_i-4)\ge-4$ everywhere.
Summing gives the necessary inequality
```math
 32k^2-204k+417\ \ge\ 4m .
 \tag{2}
```
For $k=2,3,4$ the left side is respectively $137,93,113$.
All are excluded for $m\ge35$. For $k=5$ it is 197, excluded
for $m\ge50$.

Let $\ell_j$ be the number of neighbours of $j\in H$ in $L$, and
put $c=\sum_{j\in H}\ell_j$. The following bounds use only the real
completion,
```math
 \ell_j\le14,\qquad c\ge ms/9 .
 \tag{3}
```
In fact the diagonal equation for $\widetilde A^2+\widetilde A$
gives $14-\ell_j=\sum_{h\in H}\widetilde A_{jh}^2+\widetilde A_{jj}
\ge-1/4$. The quantity on the left is integral. For the other bound,
$14m-c=\mathbf1_L^t\widetilde A\mathbf1_L\le3m+m^2/9$ by separating
the constants. In particular $7k_j\le s-1$. Thus if $m\ge50$, so
$s\le49$, only $k=1,6$ can remain. Under the second hypothesis only
$k=1$ remains.

## Counting the remaining discrepancies

Put $q_j=\sum_{i\in L}p_{ij}$. Summing the pair equations at $i$
and counting all length-two walks gives
```math
 \sum_{j\ne i}p_{ij}=14k_i+\sum_{j\sim i} k_j .
```
Summing on $L$ yields the exact identity
```math
 \sum_{j\in H}q_j=\sum_{j\in H}k_j\ell_j .
 \tag{4}
```
For each $i\in L$ and $j\in H$, the number of neighbours of $i$
in the closed neighbourhood of $j$ is $2+7p_{ij}\le14$. Thus
$p_{ij}$ is zero or one and $q_j\le m$.

When $k_j=1$ we have $q_j\le3$. Otherwise four vertices of $L$
would each select nine neighbours in a set of size 22, and any
two selected sets would meet in at most two vertices by (1).
Their union would have size at least $36-6\cdot2=24$.

If every $k_j=1$ on $H$, equations (3) and (4) yield
$ms/9\le3s$, impossible for $m\ge35$. This proves the second claim.

First suppose $m\ge50$. Put $`U=\{j:k_j=6\}`$ and $h=|U|>0$.
Every vertex in $U$ has degree 56, so $s\ge43$ and
$\ell_j\ge57-s$. If $j,j'\in U$ are distinct then (1) shows
their distance is at least 26, since it is congruent to 12 modulo
14 and cannot be 12. Compare both columns with the vector equal to
$+1$ on $H$ and $-1$ on $L$. The distance to this reference vector
for column $j$ is $s-56+2\ell_j$, counting the hole as one.
The triangle inequality gives
```math
 \ell_j+\ell_{j'}\ge69-s .
```
When $h\ge2$ the average of $\ell_j$ on $U$ is at least $(69-s)/2$.
Hence by (4)
```math
 c\le3(s-h)+h\big(m-5(69-s)/2\big)\le3s
```
because $m=99-s$ and $s\le49$. When $h=1$ the same argument gives
```math
 c\le3(s-1)+m-5(57-s)\le3s+7 .
```
Both contradict $c\ge ms/9$ since $s\ge43$ and $m\ge50$.

## Projection at 48 rows

Let $m=48$ or 49. Now $k$ can be $1,5,6,7$. We show that at most
two indices have $k=5$. Fix any 48 positions in $L$. For $k_j=5$
put
```math
 z_j=R(x_j-\mathbf1)/7=v_j-3\mathbf1,\qquad x_j=e_j+2A_j .
```
Here $v_j$ is the whole vector $v$ defined for column $j$ above.
Since $x_j-\mathbf1$ is centered and has squared norm 98, so is
$z_j$, with the same norm. Two different such vectors have squared
distance at least 98. Indeed their integer sign columns differ in
at least 26 positions by (1), including two holes, and $R/7$ is
isometric on centered vectors.

On the 48 positions the entries of $z_j$ are 1 or $-3$. If $b$ are
$-3$, subtract the mean on the remaining 51 positions to obtain
a residual vector of squared norm
```math
 f(b)=50-8b-(48-4b)^2/51=(246-24b-16b^2)/51 .
```
Thus $b\le3$. If both columns have $b\le1$, their squared distance
is at most $16\cdot2+16/51+4f(0)<52$. Otherwise, if at least
one has $b\le2$, their squared distance is at most
```math
 16\cdot5+144/51+
 \big(\sqrt{246/51}+\sqrt{134/51}\big)^2 <98 .
```
The three terms account for the selected positions, difference
of means, and residuals. Hence for a pair both values of $b$ are
three. Their negative supports on the selected positions must be
disjoint since otherwise the squared distance is at most
$64+4f(3)<98$. Their residuals have squared distance at least
$98-96=2$ and squared norms $10/17$. Three such residuals would
have sum of squared pairwise distances at least six and at most
$9\cdot10/17$ by the variance identity. This proves the bound two.

For $`U=\{j:k_j\ge6\}`$ the bound $\ell_j+\ell_{j'}\ge69-s=m-30$
still holds for distinct members. The pair with both parameters six
was handled above. A member of parameter seven has $\ell_j\ge64-s$
and every other member has $\ell_{j'}\ge57-s$, which suffice for
$s\le51$. Thus if $|U|\ge2$ its average contribution to
$c=\sum_H(q_j-(k_j-1)\ell_j)$ is at most $m-5(m-30)/2\le3$.
A singleton contributes at most $m-5(m-42)\le18$. Including the
possible two indices of parameter five gives
```math
 c\le3s+2(m-3)+15<ms/9
```
for $m=48,49$. This contradicts (3) and proves the first claim.
With $H$ empty, (1) gives all common counts, and $A$ solves the
full unrestricted problem.

## One scalar test in place of the degree tests

Keep the interpolation, the lifted signs and the forbidden distance
twelve. There is a gap in the number $e$ of positive unordered pairs.
Either $e=693$ and the lift gives the graph, or
```math
 e\ge945 .
```
Thus the complete test after interpolation needs only the zero diagonal,
signs off the diagonal, exclusion of distance twelve, and $e\le944$.
There are no prescribed integer degrees or prescribed ordinary inner
products in this version.

Indeed let $K_0=\sum_i k_i$, so $e=693+7K_0/2$ and $K_0$ is even.
Suppose $K_0\le70$ and $H$ is nonempty. Then $s\le70$, $m\ge29$
and the first claim gives $m\le47$. Write $`U=\{j:k_j\ge5\}`$ and
$h=|U|$. We have
```math
 4h\le K_0-s\le m-29,\qquad
 \frac{s(m-27)}9\le
 \sum_{j\in H}\big(q_j-3-(k_j-1)\ell_j\big)
 \tag{5}
```
by (3) and (4).

If $m\le34$, (2) excludes $k=3,4$. For $k_j=2$ we have $q_j\le7$.
Otherwise eight sets of nine neighbours of low-degree vertices
in the closed neighbourhood of $j$ would occupy 29 positions.
Their 72 incidences give at least $15+3\cdot14=57$ pair intersections
by convexity, against at most $2\binom82=56$.
When $h=0$ the right side of (5) is at most $4(m-29)$, which is less
than $s(m-27)/9$ since $s\ge65$. When $h>0$, we have $m\ge33$,
$h=1$ and at most one vertex of parameter two. The right side
is at most $m-3+4\le35$, again too small.

Now $35\le m\le47$, so only $k=1$ and $k\ge5$ remain on $H$.
If $h\le1$, the right side of (5) is at most $m-3$, less than
$s(m-27)/9$ throughout this interval. For two distinct members
$i,j$ of $U$ we have
```math
 \ell_i+\ell_j\ge62-s=m-37 .
```
To see this use the same reference sign vector as above. The sum
of the two distances to it is $2s-b_i-b_j+2(\ell_i+\ell_j)$.
For $b_i+b_j=98$ the pair distance is at least 26 by (1).
For sum 105 it is at least 19, since $n_{ij}+A_{ij}\le49$
and this number is congruent to two, hence at most 44.
For sums at least 112, an even sum gives distance at least 26
and an odd sum is at least 119 with distance at least seven
by the difference of the weights. This proves the bound.

Averaging over the pairs in $U$ gives
```math
 s(m-27)/9\le (m-3)h-4\sum_{j\in U}\ell_j
 \le (71-m)h\le(71-m)(m-29)/4 .
```
Equivalently $(m-39)(5m-201)\le0$, leaving only 39 and 40.
For both, $h\le2$ by integrality and the two leftmost and rightmost
bounds involving $h$ give $s(m-27)/9\le2(71-m)$, false in both
cases. This proves the gap.

## Exact scope

For a successful graph the matrix $X$ can be taken from any 86
coordinates. Conversely, producing one $X$ with the stated modular
equations and whose interpolant passes the four tests above would
give the graph by the displayed formula. Neither the existence nor
the exclusion of this $X$ follows from the interpolation argument.

## A determinant criterion on 44 columns

An independent construction criterion trades the sign tests on the
remaining columns for a lattice determinant. Let $K$ be a set of
44 prescribed positions and choose binary columns $a_i$, $i\in K$,
of length 99, weight 14 and zero at $i$. Require
```math
 r_i=e_i+2a_i,\qquad
 r_i^t r_j=49[i=j]+8 .
```
Symmetry on $K$ follows by dividing the off-diagonal identity by
two and reducing modulo two. The sign columns $r_i-\mathbf1$ then
have mutual dot product 49. Set
```math
 f_i=3e_i-a_i+\mathbf1/9,\quad
 U=\mathop{\mathrm{span}}\nolimits_{\mathbb Q}\{f_i:i\in K\},\quad
 \Lambda=U\cap\mathbb Z^{99} .
```
Require $\dim U=44$. Let $\Delta$ be the Gram determinant of an
integral basis of $\Lambda$, and $r$ the rank of the columns $f_i$
modulo seven. This reduction is well defined since 9 is a unit.

**Criterion.** Existence of such a system with $\Delta=9\cdot7^r$
is equivalent to Conway existence. In fact $9\cdot7^r$ always divides
$\Delta$ under the column hypotheses. Thus the strict inequality
$\Delta<18\cdot7^r$ suffices.

Let $P$ be the orthogonal projection onto $U$. The column equations
give $\mathbf1^tf_i=0$ and $f_j^tf_i=7(f_i)_j$. Thus $7Pe_i=f_i$ on
$K$. By primitivity, $`P\mathbb Z^{99}=\Lambda^*`$, the dual lattice.
Indeed an integral linear functional on $\Lambda$ extends to the
ambient free abelian group by the direct summand property. It is
given there by an ordinary dot product. Projection therefore gives
all elements of the dual. Write $`D=\Lambda^*/\Lambda`$, of order
$\Delta$. Membership of a vector of $U$ in $\Lambda$ is exactly
integrality of all its ambient coordinates. We use this observation
also over the local integers at each prime.

At seven, the classes of $Pe_i=f_i/7$ for $i\in K$ have order
dividing seven locally and span a subgroup of size $7^r$. Indeed
a combination is locally integral exactly when the corresponding
combination of $f_i$ vanishes modulo seven. At three, any one column
$f_i$ has order nine modulo the local lattice. This proves divisibility.

Suppose equality holds. At seven the full local group is then killed
by seven, so $7P$ is integral there. At three the class of a single
$f_i$ generates the group. For every $j$ write
$7Pe_j\equiv t_j f_i$ modulo the local lattice at three. Taking
the coordinate $i$ and using symmetry gives $1/9\equiv t_j/9$
modulo the local integers, so $t_j\equiv1\bmod9$. Thus
$7P-J/9$ is integral at three. At every other prime $P$ is integral
because the local discriminant group vanishes. It follows that
```math
 A=3I+J/9-7P
```
is integral. This symmetric matrix acts by 14 on constants, by
$-4$ on $U$ and by 3 on the remaining space. Hence $A^2+A=12I+2J$
and the [diagonal argument](outer_triangles.md#a-rational-completion)
gives the graph, agreeing with the prescribed columns.

Conversely, for a graph take $P$ to be the negative eigenspace
projection. The columns of $7P=3I-A+J/9$ reduce to a nonzero scalar
multiple of the Seidel columns modulo seven. Choose a basis after
reduction, then extend the corresponding columns to a rational basis
of size 44. This is possible since independence after reduction implies
rational independence. At seven the full dual quotient is generated
by all $Pe_i$, so the same reduction argument gives order $7^r$.
At three the columns $7Pe_i$ all have the same class of order nine
and generate the local quotient. All other local groups vanish.
Thus $\Delta=9\cdot7^r$ as claimed.

The equality is an additional condition on 44 columns. In particular
the proof does not imply it for every partial sign family.

## Exactly one test column at 86

There is a direct consequence of combining the distance and
[87-line completion](extension_87.md) arguments. For **any** family
of 86 compatible lines, existence of a full extension can be tested
using just one designated missing position. A full extension, if it
exists, is unique.

Order the holes first, orient all dot products to be positive and
choose coordinate signs so the row sums are negative. Write $X$
for this $99$ by 86 sign matrix, $I_0$ for the 86 prescribed positions,
and $B=X_{I_0,*}$. The normalization is forced in a full extension
with row sums $-70$ because only 13 columns are missing.

First, the given columns all have exactly 14 positive signs. Apply
the [projection argument](extension_87.md#normalization) to $-X$,
with 86 in place of 87. The lower bounds for the row sums of $-X$
are 57 and 58 by parity, and
```math
 \sqrt{99\cdot49\cdot86\cdot87}-49\cdot87<57\cdot31 .
```
Thus the numbers of positive signs in $X$ are $14-e_i$ with
$e_i\ge0$. The projection onto the column space gives
```math
 4(87\sum e_i^2-e^2)+280e\le637,\qquad e=\sum e_i .
```
Hence $e\le2$, and $e=2$ violates the inequality. A single column
with 13 positives would have a unilateral contact with each of the
other 85 columns by the parity of the 24 disagreements on their
shared sign coordinates. This is impossible since that column and
the corresponding row together contain at most 27 positives.
Consequently $B$ is symmetric by the same parity test.

Work now modulo seven. The first test is
$\mathop{\mathrm{rank}} B=\mathop{\mathrm{rank}} X$. If it fails there
is a nonzero vector in the column span vanishing on $I_0$, violating
the distance bound in any extension. If it holds, choose **any**
$j\notin I_0$. Solve
```math
 Bc=X_{j,*}^{\,t},\qquad w=Xc .
```
This is consistent because the row spaces of $B$ and $X$ coincide
and $B$ is symmetric. The answer $w$ is independent of the solution
since the two kernels coincide. Require just the following.

* $w_j=0$ and all other entries of $w$ are signs.
* The distance of $w$ to each of the 86 columns differs from twelve.

Both are necessary. In a full extension these 86 columns span the
Seidel code by distance 14, and symmetry gives the prescribed
restriction of its $j$th column. Thus every missing column is forced.

For sufficiency lift $w$ to ordinary signs and set
$x=w+\mathbf1=e_j+2a_j$. The new binary column $a_j$ agrees with
the given rows by the equation for $c$. The first 86 columns give
a real completion $R$ as above. The number of prescribed neighbours
of $j$ is at most 14 by (3), so $b_j=\sum a_j\le26$. Since
$X^t\mathbf1=0$ modulo seven, $b_j$ is a multiple of seven.
Write $b_j=14+7k$, where $-2\le k\le1$. The congruence $X^tw=0$
gives $n_{ij}+A_{ij}=2+7p_{ij}$ for $i\in I_0$, with $p_{ij}\ge0$.
This uses only the known columns and the new one. Degree zero is
therefore impossible.

For $v=(Rx-8\mathbf1)/7$, the derivation of (2) uses only these
86 prescribed positions and gives $32k^2-204k+417\ge344$.
It excludes $k=1$. At $k=-1$ we have $\sum v_i=-51$,
$`\|v\|^2=53`$ and $v_i=4p_{ij}\ge0$ at the 86 known positions.
The other 13 positions would contribute at least $51^2/13>53$
to the squared norm. Hence $k=0$. Now (1) and the forbidden
distance twelve force $p_{ij}=0$ at every prescribed position.
The lifted $w$ has dot product 49 with every given column, so
the 87-line theorem completes the graph. Necessity already proved
uniqueness. This is an exact decision for specified input lines.
It does not guarantee that the two tests pass on arbitrary input.
