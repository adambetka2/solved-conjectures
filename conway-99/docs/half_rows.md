# Fourteen equal fractional labels

Consider the [automatic completion question](automatic_completion.md)
for 85 prescribed columns. Use the normalization and rational
completion with
```math
 A=\begin{pmatrix} C&D\\ D^t&F\end{pmatrix},\qquad
 A^2+A=12I+2J,\qquad A\mathbf1=14\mathbf1.
```
Assume $F$ is nonintegral and the size-two supports of $D$ form
a connected graph on the fourteen positions. Equivalently in
this setting, all fourteen rows of $F$ have the same nonzero
label modulo integral rows up to sign. By the
[argument below](#connected-supports-of-size-two) the label
group then has order two.
This paper argument is outside Lean.

Under this hypothesis the omitted degrees are either all four or
twelve threes and two fives. Integral completion is equivalent to
a balanced two-colouring of the fourteen positions that bisects
every row support of $D$. The test below uses connectivity, with
no search over colourings. Whether the test must succeed is open.

## The degrees

All fourteen rows have the same nonzero class. By symmetry every
entry of $F$ is a half-integer with odd numerator. Write
```math
 R=J/2-F,\qquad d=F\mathbf1,\qquad N=D^tD .
```
The matrix $R$ is integral and symmetric. Each support $T$ of a
row of $D$ has even size because $DF=2J-(C+I)D$ is integral.
The diagonal of $F^2+F$ gives
```math
 \sum_{j\ne i}R_{ij}^2=3+R_{ii}-R_{ii}^2 .
```
Thus the diagonal possibilities are $-1,0,1,2$. The middle two
have three signed unit entries off the diagonal and the outer two
have just one. In particular $d_i=7-\sum_j R_{ij}$ is between
three and nine. For $i\ne j$,
```math
 N_{ij}=5-(d_i+d_j)/2+R_{ij}-(R^2)_{ij}.
```
Hence all $d_i$ have the same parity.

We have $N_{ij}\le2$ for distinct $i,j$. Indeed for $G=F+I/2$
the entries of $G_i+G_j$ are integral except for two half-integers.
Its squared norm is at least its sum minus $1/2$.
The identity $G^2=(49/4)I+2J-N$ gives
$d_i+d_j+9/2-2N_{ij}\ge d_i+d_j+1/2$.

The value $R_{ii}=-1$ is impossible. On any row $x$ with support
$T$ containing $i$ we have
```math
 0\le(CD)_{xi}=1-|T|/2+\sum_{j\in T}R_{ji}\le1-|T|/2 .
```
Every such row must therefore be the same pair consisting of $i$
and its unique off-diagonal neighbour. There are $14-d_i\ge5$
such rows, contrary to $N_{ij}\le2$.

## Odd degrees

Odd degrees force $R=I+E$, where $E$ is a signed adjacency
matrix on a cubic graph. Let $t$ count negative edges and $n_i$
count those meeting $i$. Then $d_i=3+2n_i$ and $\sum d_i=42+4t$.
Since every nonzero row of $D$ has at least two entries,
```math
 14-d_i\le\sum_{j\ne i}N_{ij}=26-(Fd)_i.
```
Expanding $Fd$ gives
```math
 9+2t+4n_i-2(En)_i\le12+2n_i,\qquad
 (En)_i\ge t+n_i-3 .
```
Take a largest $n_i=m$. For $m\ge2$ the left hand side of the
last inequality is at most $(3-m)m-m\le0$, whereas the right
hand side is at least one. Thus the negative edges form a matching.
With $a=D\mathbf1$ the row count becomes
```math
 \sum_x a_x(a_x-2)=168-\sum_i d_i(d_i-1)=84-28t .
```
Every summand is a nonnegative multiple of eight, so $t$ is one or
three.

For $t=3$ each negative endpoint must have $`(En)_i\ge1`$. Its two
positive neighbours are therefore both negative endpoints. The six
endpoints carry a positive 2-regular graph and three negative pairs.
For a positive edge $ij$ there, $`N_{ij}=-1-(E^2)_{ij}\ge0`$.
Hence it belongs to a triangle with one negative edge. For a
negative edge $ij$ we have $`N_{ij}=1-(E^2)_{ij}\ge0`$, so at most
one positive common neighbour. To cover the six positive edges
requires exactly three such triangles without shared positive edges.
Each vertex must use one positive edge in the triangle on its own
negative pair. It cannot then supply two more positive edges as
the third vertex of any triangle. This excludes $t=3$.

Thus $t=1$. Both endpoints have $(En)_i=-1$, so equality in the
first inequality forces every row meeting either endpoint to have
size two. At any other vertex $i$, let $k_i$ count its neighbours
among the two endpoints. Then
```math
 \sum_{x:\,i\in T_x}(|T_x|-2)=4+2k_i ,
```
where $T_x$ is the support of row $x$. This follows by subtracting
$14-d_i$ from $26-(Fd)_i$. All supports have size at most six,
since $`0\le(CD\mathbf1)_x=28-a_x-\sum_{i\in T_x}d_i\le28-4a_x`$
and $a_x$ is even. Writing $m_j$ for the
number of supports of size $j$ gives $m_4+3m_6=7$. Thus at most
seven supports have size greater than two.

## Even degrees

Here $d_i\ge4$. Since $\sum_i d_i(d_i-1)\le168$, all fourteen
degrees equal four, and all nonzero supports have size two.
There are seventy such rows and fifteen empty ones.

The empty rows form an independent set in $C$. Indeed
$CD=2J-D(I+F)$ gives $CD\mathbf1=28\mathbf1-5D\mathbf1$.
At an empty row all fourteen neighbours must have size two.
At a nonempty row nine of the twelve neighbours in $C$ have size
two, so three are empty. Two empty rows have two common neighbours
in $C$ by the prescribed Gram equation. Thus the seventy triples
on the fifteen empty positions form a $2$-$`(15,3,2)`$ design,
allowing repeated blocks.

## Completion by a sign vector

Form the multigraph on the fourteen positions whose edges are the
size-two supports of $D$. This graph is connected in both cases.
In the odd case a degree-three position of the omitted block has
eleven contacts in $D$ and at most $2+k_i\le4$ of their supports
have size greater than two. The other positions have nine size-two
contacts. In the even case all have ten. Thus no vertex is isolated.

If a smallest component $U$ has size $2\le k\le7$, a row meeting
it exactly once must have size at least four. But for
$z=D\mathbf1_U$ the singleton count satisfies
```math
 \sigma_U\ge\sum_x(2z_x-z_x^2)
 =(67/4-2k)k-14+\|G\mathbf1_U-\mathbf1\|^2.
```
This follows by expanding $D^tD=(49/4)I+2J-G^2$.
For $2\le k\le6$ this exceeds seven. At $k=7$ both $U$ and its
complement require at least six singleton contacts each. No support
of size greater than two contributes to both counts. In either
case there are too few large supports.

Consider $K=\ker D\cap\mathbf1^\perp$ over the reals. The edge
equations $y_i+y_j=0$ and connectivity imply $\dim K\le1$.
A nonzero vector in it can be scaled to signs $y_i=\pm1$,
equally many of each, bisecting every support. These signs can
be propagated along a spanning tree and checked on the remaining
supports. In the even case bipartiteness alone suffices because the
multigraph is regular.

If $K=0$, the identities $DF=2J-(C+I)D$ and
$\mathbf1^tF=d^t$ force the omitted block uniquely, excluding
an integral completion. Otherwise $FK\subseteq K$ by those
identities and $d=14\mathbf1-D^t\mathbf1$. For the sign vector $y$
one has $Fy=\lambda y$ with $\lambda=3$ or $-4$, by the quadratic
equation. Replacing $F$ by
```math
 F'=F-\frac{2\lambda+1}{14}yy^t
```
interchanges the two roots on this line and preserves all the
matrix equations. All entries of $F'$ are integral. The resulting
symmetric matrix $A'$ has row sums 14 and
$`\sum_j A'_{ij}(A'_{ij}-1)=-A'_{ii}`$ by its diagonal equation.
Separating the diagonal term gives
$`(A'_{ii})^2+\sum_{j\ne i}A'_{ij}(A'_{ij}-1)=0`$, so $A'$ is
hollow and binary. This gives the claimed equivalence.

## Connected supports of size two

The order-two hypothesis can itself be deduced whenever the
multigraph of size-two supports is connected and $F$ has a
nonintegral entry. Indeed let the labels be the rows of $F$
modulo integers. On every edge the labels are opposite by the
integrality of $DF$. Connectivity therefore puts all fourteen
labels in a single nonzero class up to sign. The following
argument needs only this last property.

Choose signs $w_i$ so that row $i$ has label $w_i v$ for a fixed
$v$. By symmetry of $F$, the $j$th entry of $v$ is $\beta w_j$
modulo one for some rational $\beta$. Write
```math
 F=K+\beta ww^t,\qquad K\text{ integral},\qquad
 q=\mathop{\mathrm{den}}(\beta)>1.
```
Since $DF$ and $F\mathbf1$ are integral, $Dw$ and $\mathbf1^tw$
are divisible by $q$. The diagonal of $F^2+F$ gives
```math
 \beta(2w_i(Kw)_i+1+14\beta)\in\mathbb Z .
```
Multiplying by $q^2$ shows $q\mid14$. With $G=F+I/2$ and
$t_i=2w_i(Gw)_i$ it follows that all $t_i$ are odd integers and
```math
 t_i\equiv14\beta\pmod q .
```

Suppose $q=7$ or $14$. The sum of the signs is even, so it is
zero or $\pm14$. In the latter case $Dw$ forces all nonzero
rows to have size at least seven. But $\sum a_x(a_x-2)\le168$ and
$\sum a_x=196-\sum d_i$. Cauchy applied to
$\sum d_i(d_i-1)\le168$ gives $\sum d_i\le56$, so the former
sum would be at least $5\cdot140$.

Thus there are two sets $U,V$ of seven equal signs each.
The only rows with nonzero sum against $w$ have support exactly
$U$ or $V$. Neither support can repeat, since distinct rows of
$D$ have inner product at most two. Let $l\le2$ count these
rows. Then
```math
 \sum_i t_i^2=4\|Gw\|^2=14\cdot49-196l .
```
All $t_i$ are congruent modulo fourteen, with common residue
nonzero modulo seven.

If $l=0$ we have $DGw=0$ by the block equations. At least
seven entries of $t$ coincide. Otherwise, taking $a=1,3$ or
$5$ to be the absolute least representative of the common
residue, their squared norm is at least
```math
 6(a^2+(14-a)^2)+2(14+a)^2\ge6\cdot98+2\cdot225>686.
```
For such a repeated value $c$, the vector $2Gw-cw$ belongs to
$\ker D$ and has support of size at most seven. The singleton
bound in the preceding section is strictly positive for every
nonempty set of at most seven positions. A nonzero kernel
vector of such support is impossible. Thus $t$ is constant,
forcing $c=\pm7$, a contradiction.

If $l=1$, choose $w$ positive on the exceptional support $U$.
The corresponding entry of $CDw=-D(F+I)w$ gives
$\mathbf1_U^t Gw=-7/2$. Also
$\mathbf1^tGw=d^tw=-\mathbf1^tDw=-7$. Hence $\sum_i t_i=0$.
Writing $t_i=c+14b_i$ for their common residue $c$ gives
$\sum b_i=-c$ and
```math
 490=\sum_i t_i^2=-14c^2+196\sum_i b_i^2 .
```
This forces $7\mid c$, again impossible.

Finally let $l=2$. Let $\epsilon$ be the adjacency entry of $C$
between the two exceptional rows. Applying the same identity
on both rows gives
```math
 \mathbf1_U^t Gw=7(\epsilon-1/2),\qquad
 \mathbf1_V^t Gw=-7(\epsilon-1/2).
```
Thus the mean of the $t_i$ is $2\epsilon-1$ and their variance
is $294/14-1=20$. If the mean lies strictly between consecutive
values $b,b+14$ of the common odd residue class, the variance
is at least $(\bar t-b)(b+14-\bar t)\ge2\cdot12$.
This follows by averaging $(t_i-b)(t_i-b-14)\ge0$.
If the mean itself belongs to that residue class, a nonconstant
vector requires at least two deviations of size fourteen, giving
variance at least 28. Both conclusions contradict variance 20.

This proves $q=2$ and hence the claimed equivalence of hypotheses.
In particular, for a connected graph of size-two supports an
integral completion is automatic unless the omitted degrees are
all four or twelve threes and two fives. Within those patterns, if
the initial block is nonintegral, the balanced two-colouring
criterion is exact.

## The seven-point plane

In the nonintegral connected case the colouring test can be made
more explicit. **In the even degree case completion is equivalent
to $`R`$ being the incidence graph adjacency matrix of a projective
plane of order two.**

Indeed $R$ has row sums three and is nonnegative, since each
row attaining sum three in the two allowed diagonal types must
have all positive off-diagonal signs. Suppose a balanced sign
vector $y$ as above exists. Since $Fy$ is $3y$ or $-4y$ and
$Ry=-Fy$, the row sums force $Ry=-3y$. Thus the diagonal of
$R$ is zero and every edge joins opposite signs. This gives
seven points and seven lines with three incidences at each.
For distinct points $i,j$ we have $`0\le N_{ij}=1-(R^2)_{ij}`$.
Every pair lies on at most one line and the seven lines account
for $7\binom32=\binom72$ pairs. The dual count holds as well.
This is the plane of order two. Conversely for such an incidence
matrix the same formula gives $`N_{ij}=0`$ on each side. Thus the
two-point supports all join opposite sides and the colouring
test succeeds.

## Two triangles on each side

Suppose a balanced sign vector $y$ as above exists. In the odd case
$F=J/2-I-E$, so $Ey$ is $-4y$ or $3y$. The former is impossible
by the absolute row sums of $E$. Equality at $3y$ requires that
positive edges join equal signs and the unique negative edge
join opposite signs. Write $x$ for the endpoint of the negative
edge on one side and $s,t$ for its two positive neighbours.
Since every support through $x$ has size two, $N_{xi}=0$ for
every other vertex $i$ on the same side. The formula for $N$
gives $`0=1-E_{xi}-(E^2)_{xi}`$. Thus $s,t$ are nonadjacent in
$E$ and each of the four other vertices is adjacent to exactly
one of them. These four vertices have internal degree two, so
they form a four-cycle. The two neighbours of $s$ on this cycle
must be consecutive. If opposite, they would have three common
positive neighbours, contradicting $`N_{ij}=2-(E^2)_{ij}\ge0`$.
The same holds for $t$.

Consequently each side consists of two triangles, two disjoint
edges between them and a length-two path through $x$ joining
their unused vertices. The same-sign positions $s,t$ have
$N_{st}=1$ and therefore occur together in a support of size at
least four. The size-two argument for the even degrees does
not apply to this pair.

Conversely, suppose $E$ consists of two such seven-vertex
graphs with positive edges and the single negative edge
joining the two intermediate vertices of their length-two paths.
Take $y$ constant on each of the two sides with opposite signs.
Then $Ey=3y$, so $Fy=-4y$. The identity
$D^tD=12I+2J-F^2-F$ gives $Dy=0$. Hence this form is sufficient
as well. Both characterizations assume the original 85 compatible
columns. Neither constructs those columns from the fourteen
positions alone.
