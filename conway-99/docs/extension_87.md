# Completion from 87 vectors

This is a paper argument outside the Lean verification record. It uses
the [88-vector argument](outer_triangles.md#completion-from-88-vectors)
for smaller fractional blocks. The target remains the
[unrestricted existence question](../lean/Conway99/MathlibStatement.lean).

**Claim.** Every family of 87 lines represented by vectors in
$`\{-1,0,1\}^{99}`$ with one zero each and pairwise absolute dot products
49 extends uniquely to 99 such lines. In particular the maximum $M$
is at most 86 or is 99. The second alternative is equivalent to a
Conway graph. No initial graph or automorphism hypothesis is required.

## Normalization

As in [recovery at equality](outer_triangles.md#recovering-a-graph-at-equality),
order the holes first, orient all dot products to be positive and
normalize row signs to give a matrix $X$ with $y=X\mathbf1\ge0$. Put
$m=87$. The diagonal of the orthogonal projection
$(XX^t-yy^t/(m+1))/49$ gives $y_i^2\ge88(86-49)$ in the first
$m$ rows, and $y_i^2\ge88(87-49)$ in the remaining rows. By parity
the lower bounds on $y_i$ are 58 and 59 respectively. If $b_j$ is
the number of negative signs in column $j$, then
```math
 58(1+2b_j)\le\mathbf1^ty-49\cdot88
 \le\sqrt{99\cdot49\cdot87\cdot88}-49\cdot88 < 58\cdot31 .
```
Here $X^ty=49\cdot88\mathbf1$. Thus $e_j=14-b_j\ge0$. Put
$e=\sum e_j$. The column sums are $70+2e_j$, so projecting $\mathbf1$
onto the column space gives
```math
 4\big((m+1)\sum e_j^2-e^2\big)+280e\le49(99-m)=588 .
```
The quadratic term is nonnegative, so $e\le2$. If $e\ge1$ then
$\sum e_j^2\ge e$ makes the left side at least $4\cdot87+280>588$.
All columns therefore have weight 14 in negative signs. Their
disagreement counts force symmetry on the prescribed indices, as
in [the earlier proof](outer_triangles.md#symmetry-on-the-prescribed-columns).

The [rational completion](outer_triangles.md#a-rational-completion)
uses only these weights and symmetry. It gives a rational symmetric $A$
whose first 87 columns are the negative sign indicators and
```math
 A\mathbf1=14\mathbf1,\qquad A^2+A=12I+2J .
```
Every integral row is binary and hollow. If at most 11 rows are
nonintegral, the [integrality argument](outer_triangles.md#integrality-of-the-original-rational-completion)
applies. Suppose therefore that all twelve remaining rows have
nonintegral entries.

## Block identities

Write
```math
 A=\begin{pmatrix} C&D\\ D^t&F\end{pmatrix},\qquad G=F+I/2,\qquad
 d=F\mathbf1,\quad b=\sum_i d_i,\quad a=D\mathbf1 .
```
Here $F$ has order 12. The matrices $C,D$ are binary and $C$ is
hollow. In particular two distinct rows of $D$ have at most two
common ones. The block equations give
```math
 D^t\mathbf1=14\mathbf1-d,\qquad
 D^tD=(49/4)I+2J-G^2,\qquad
 DF=2J-(C+I)D .
 \tag{1}
```
In particular $`\|G_i\|^2=d_i+1/4`$, so each $d_i$ is a nonnegative
integer. The integer $b$ is even by summing degrees on $C$, and
$7\mid\mathop{\mathrm{tr}}F$ by the spectrum of $A$.
The rows of $F$ modulo $\mathbb Z^{12}$ give nonzero labels $v_i$
in $(\mathbb Q/\mathbb Z)^{12}$. Their sum is zero, and every row
of $D$ selects labels summing to zero. Thus no $a_j$ is one.
Summing (1) gives
```math
 L=\sum_j a_j(a_j-2)=96-\sum_i d_i(d_i-1).
 \tag{2}
```

For a set $U$ of $k$ indices put $b_U=\sum_{i\in U}d_i$, and let
$\sigma_U$ count the rows of $D$ meeting $U$ exactly once. Applying
$[z=1]\ge2z-z^2$ to the entries of $D\mathbf1_U$ gives
```math
 \sigma_U\ge (63/4-2k)k-2b_U+\|G\mathbf1_U\|^2
 \ge (63/4-2k)k-2b_U+(b_U+k/2)^2/12
 \ge (67/4-2k)k-12 .
 \tag{3}
```
The rightmost bound is positive for $1\le k\le7$. In particular
every nonzero null vector of $D$ over any field has support at
least eight. The same support bound applies to labels in any
abelian group whose sum on each row of $D$ vanishes.

## A class of at least eight

The following argument also applies to labels in a real vector
space. Allow zero labels in that case. Partition the indices by
equality of labels up to sign. A row of size two joins members of
the same class. Thus for a union $U$ of classes and its complement
$V$ we have $3(\sigma_U+\sigma_V)\le L$. A row contributing to
either count has size at least three, and cannot contribute to both.

No cut into two sets of six is possible by (3), since
$3(\sigma_U+\sigma_V)\ge99$. For a cut into five and seven, add
(3) before estimating the squared norms and use
$`\|G\mathbf1_U\|^2+\|G\mathbf1_V\|^2\ge\|G\mathbf1\|^2/2`$. This gives
```math
 96\ge 3(\sigma_U+\sigma_V)+\sum_i d_i(d_i-1)
 \ge \tfrac{255}2+\sum_i(5d_i^2-11d_i)/2 .
```
The last expression is $91.5$ when all $d_i=1$. Changing one
entry to 0 costs 3, changing it to 2 costs 2, and all other changes
cost at least 9. A row of size at least four would add at least
five to $L-3(\sigma_U+\sigma_V)$, exceeding the slack. Thus
every nonempty row is a pair or a triple and $3\mid L$.
These facts and parity of $b$
force every $d_i=1$. Formula (3) then gives $\sigma_U\ge24$ and
$\sigma_V\ge8$, with equality because $L=96$. In particular each
triple meets both sides. But the number of
contacts with $U$ is $5\cdot13$, of the same parity as $\sigma_U$,
a contradiction.

If no class has size at least eight, we must therefore have three
classes of size four. Indeed a class of size five, six or seven
is excluded. A four together with a one or a two is excluded, as
are two threes. With only ones and twos one could reach five or
six by adding classes, and a single three with ones and twos
allows the same. We next exclude the three classes of size four.

### Three equal classes

Write $U_1,U_2,U_3$ for the classes and $S_0=\sum \sigma_{U_i}$.
Every row contributes nonnegatively to $\Delta=L-S_0$.
In particular $S_0\ge69$ by (3). Put
$V_d=\sum_i(d_i-b/12)^2$. Adding (3) gives
```math
 \Delta\le3+3b-\sum_i d_i^2-(b+6)^2/36
 =18-(b-12)^2/9-V_d .
 \tag{4}
```
Thus $b\le24$ and $V_d\le18$. Also $d_i^2\ge3d_i-2$ gives
$\Delta\le27-(b+6)^2/36$. There is a row meeting each class once.
Otherwise $L\ge3S_0$ since a triple could contribute at most one
and larger rows at most two. Choose representatives $v_1,v_2,v_3$
so $v_1+v_2+v_3=0$. They are distinct up to sign, so none is zero.

Suppose first that no $2v_i$ is zero. Every triple using the three
classes has its signs all equal relative to these representatives.
Indeed another choice would give $2v_i=0$ by subtracting the two
relations, after an overall sign change if needed. Let $u_i$ be
the signed indicator of class $U_i$ with these relative signs.
Let $H$ project orthogonally onto the plane of combinations
$\sum t_i u_i$ with $\sum t_i=0$. Then
```math
 \mathop{\mathrm{tr}}(H D^tD)\le(7/12)\Delta .
 \tag{5}
```
To verify this, for one row take the three signed sums $w_i$ on
the classes. The contribution on the left is
$(\sum w_i^2-(\sum w_i)^2/3)/4$, since $`\|u_i\|=2`$.
Pairs and triples using all three classes give zero. A triple in
two classes has contribution at most $(5-1/3)/4=7/6$ and costs two
in $\Delta$. A row of size $a$ always contributes at most $a^2/6$
by the triangle inequality applied to the projected unit vectors.
This suffices for a triple in one class, which costs three, and for
$a\ge4$, which costs at least $a(a-2)-2$.

Put $g=G\mathbf1=d+\mathbf1/2$, $\beta=(b+6)/12$. We have
```math
 2\|H\mathbf1\|^2+\|(I-H)g\|^2/12\ge (b+6)^2/162 .
```
Indeed expand $\langle\mathbf1,g\rangle$ along $H$ and its
complement. By weighted Cauchy–Schwarz its square is bounded by the
left side times
```math
 12\|(I-H)\mathbf1\|^2+\|Hg\|^2/2
 \le144-12\|H\mathbf1\|^2+\beta^2\|H\mathbf1\|^2+V_d\le162 .
```
Now (1) and (5), together with
$`\mathop{\mathrm{tr}}((I-H)G^2)\ge\|(I-H)g\|^2/12`$, give
```math
 b+3=\mathop{\mathrm{tr}}G^2
 \ge49/2-(7/12)\Delta+(b+6)^2/162 .
```
Inserting the second bound on $\Delta$ after (4) yields
$0\ge23/4-b+(29/1296)(b+6)^2$, impossible since the minimum
is $47/4-324/29>0$.

This already proves
```math
 \dim_{\mathbb R}\ker D\le1 .
 \tag{6}
```
Indeed in dimension at least two take as real labels the evaluation
functionals on $\ker D$. The preceding argument forces a class of
size at least eight. Some nonzero null vector then vanishes on that
class, contradicting (3).

### Classes of order two

Return to the fractional labels and suppose $2v_1=0$. Write the
fractional part of $F$ as $U T U^t$ modulo one with $U$ having
columns $u_i$ and $T$ symmetric of order three. This follows from
symmetry by reading one representative row and column of each class.
Each row of $T$ sums to zero modulo one. Its first row therefore
has two half entries and one zero. The first diagonal entry must be
zero. Otherwise rows of $G$ on $U_1$ have integral diagonal and
seven other half entries, contradicting squared norm $d_i+1/4$
modulo one. Thus, modulo one,
```math
 T=\begin{pmatrix}
 0&1/2&1/2\\1/2&t&-t-1/2\\1/2&-t-1/2&t
 \end{pmatrix}.
```
If all classes have order two, the diagonal argument applies to
each class, so $t=0$ and all $d_i\ge2$ by the eight half entries.
Then $L\le72$, while $3\sigma_{U_i}\ge69$ for every class.
A degree at least three would decrease the upper bound by four,
so all degrees are two. As the slack in $3\sigma_{U_i}\le L$
is at most three, every triple meets each class once and no
larger row occurs. In fact $\sigma_{U_i}=24$ because all triples
must meet all three classes. To justify this directly, a triple
using fewer classes cannot sum to zero for three distinct nonzero
labels of order two. Thus
$`\sum_j (D\mathbf1_{U_i})_j^2=2\cdot48-24=72`$ and (1) yields
$`\|G\mathbf1_{U_i}\|^2=9`$. Its entries have sum ten, are half
integers on $U_i$ and integers elsewhere. This minimum is achieved
only with $1/2$ on $U_i$ and one elsewhere, by minimizing squared
distance from the constant one vector. Each row has only the
eight half entries of magnitude $1/2$ and the diagonal of magnitude
$1/2$, since its squared norm is $9/4$. Thus $F$ is zero on each
diagonal block and has one negative half per row in each off-diagonal
block. For indices in different classes their row dot product in
$G$ is then a half integer with fractional part $1/2$. The diagonal
terms contribute $\pm1/2$ and the four products in the third class
sum to an integer. This contradicts (1).

Otherwise $t$ has order greater than two. The diagonal of $F^2+F$
on $U_2$ shows that $8t^2+ct$ is integral for some odd integer $c$.
Indeed the four half entries contribute an integer, the two other
blocks give $4t^2+4(t+1/2)^2$ modulo integers and even multiples
of $t$, and the diagonal adds $t$. The reduced denominator of $t$
therefore divides eight, and must be eight since $8t+c$ must be
divisible by that denominator. Put $u=u_2-u_3$. Reading the entries
of $DF$ on $U_2$ shows $Du\equiv0\bmod4$. On the union $B=U_2\cup U_3$
the total $\sum_j z_j(z_j-2)$ for $z=D\mathbf1_B$ is at most six
by the calculation in (3) for $k=8$. In fact $z_j$ cannot be one
by $Du\equiv0\bmod4$, so every term is nonnegative. Hence $z_j<4$
and $Du=0$. The even sum $\mathbf1^tu$ vanishes because
$14|\mathbf1^tu|=|d^tu|\le b\le24$. Equations (1) and (6) imply
$2Gu=\pm7u$. On $B$ each row of $G$ has squared contribution at least
one from $U_1$ and at least $49/32$ from its projection onto $u$.
Thus $d_i\ge3$ there. On $U_1$ we have $d_i\ge2$. This gives $L\le40$,
contrary to $3\sigma_{U_1}\ge69$.

Consequently there is a class of size at least eight.

## The remaining fractional labels

Let $v$ represent the large class and let $U$ be the other $k\le4$
indices. Call an index of $U$ exceptional if its label is neither
$2v$ nor $-2v$, and write $B$ for these exceptional indices.
If $k\ge2$ then $B$ is empty, as follows.

A row meeting $B$ once costs at least three in (2), and if it
also meets $U$ only once it costs at least eight, because a single
exceptional label cannot cancel two labels from the large class.
Thus
```math
 96\ge3\sigma_U+3\sigma_B+\sum_{i\in U}d_i(d_i-1).
 \tag{7}
```
From (3), writing $t=b_U$, the contribution without $3\sigma_B$
is at least
```math
 f_k(t)=3(63/4-2k)k-7t+(t+k/2)^2/4+t^2/k .
```
For $k=2,3,4$ the minima in $t$ are respectively $170/3,501/7,76$
by completing the square. For $2\le |B|\le4$, (3) gives
$\sigma_B\ge 27/2$, already impossible.

If $`B=\{i\}`$, then $\sigma_B=14-d_i$. Use
$\sum_{j\in U}d_j^2-3d_i\ge t^2/k-3t/k-(9/4)(1-1/k)$ in (7).
For $k=3,4$ the lower bound
$f_k(t)+42-3t/k-(9/4)(1-1/k)$ has minimum $744/7$ and $3569/32$
respectively, both greater than 96.
For $k=2$ let $j$ be the other index. At least
```math
 14-d_i-(D^tD)_{ij}\ge12-d_i-(t+1/2)/2
```
rows meet both $B$ and $U$ exactly once, by (1) and Cauchy–Schwarz.
These cost at least two extra each in (7), giving
```math
 96\ge136-8t-5d_i+(t+1)^2/4+d_i^2+d_j^2
 \ge 1065/8-10t+3t^2/4>96 .
```

For $k=1$ with an exceptional index $i$, every row containing $i$
costs at least eight. The bound
$8(14-d_i)+d_i(d_i-1)\le96$ leaves slack at most four. Each such row
therefore has size four, with the three other labels of one sign.
Thus $v_i=\pm3v$. In all cases we can now write
```math
 v_i=x_i v,\qquad F=K+\alpha xx^t,\qquad
 n=x^tx,\quad S=\mathbf1^tx ,
```
where $x_i=\pm1$ in the large class, the other entries have magnitude
two or, for the single exception, three, and $K$ is integral.
Here $\alpha$ has reduced denominator $q>1$, the order of $v$.
This representation and the following congruences follow by the
[diagonal argument](outer_triangles.md#the-fractional-parts)
from symmetry, $DF$ and $F^2+F$ integral, and $d$ integral.
```math
 q\mid S,\qquad q\mid n,\qquad Dx\equiv0\pmod q,\qquad
 2x_i(Gx)_i\equiv n\alpha\pmod q\quad (|x_i|=1).
 \tag{8}
```
In particular $Fx$ is integral, so if $q$ is even then $n\alpha$
is odd.

### Vanishing exterior image

Whenever $S=0$ and $Dx=0$, equations (1) and (6) give
$2Gx=\varepsilon7x$ for $\varepsilon=\pm1$. Replacing $F$ by
```math
 F'=F-\varepsilon7xx^t/n
```
preserves the graph equations and every given column, by reversing
the sign of $G$ on the line of $x$. If $q=n$, (8) gives integrality
of $F'$. If $x$ has at least one entry of magnitude two and $q=n/2$,
then the fractional entries of $F'$ are confined to the unit positions,
so at most eleven rows are nonintegral. Again the
[88-column conclusion](outer_triangles.md#integrality-of-the-original-rational-completion)
applies.

For one exceptional index of magnitude three we have $n=20$.
Its label is neither zero nor $\pm v$ nor $\pm2v$, so $q\ge6$.
The parity in (8) forces $q=20$. Then $|S|\le14$ gives $S=0$
and $Dx=0$ by (8). This finishes that possibility.

### Balance and cancellation

Now $n=12+3k$. An entry of $Dx$ has absolute value at most
$`(\|x\|_1+|S|)/2`$. For quantitative control write $r$ for the
number of nonzero entries of $Dx$. From (1),
```math
 \|Dx\|^2+\|Gx\|^2=49n/4+2S^2=:E,\qquad
 \mathbf1^tDx+\mathbf1^t Gx=29S/2 .
```
Consequently for any $0\le h\le q$,
```math
 (29S/2)^2\le(r+12)E,\qquad E\ge 29h|S|/2-3h^2 .
 \tag{9}
```
For the second inequality use $z^2\ge h|z|$ on the entries of $Dx$
and $z^2\ge h|z|-h^2/4$ on the twelve entries of $Gx$.
For $n\le18$ and $q\ge5$, take $h=5$. The inequality fails throughout
$5\le|S|\le14$ by convexity of $49n/4+2S^2-29h|S|/2+3h^2$ in $|S|$
and the two endpoints. For $n\le24$ and $q\ge7$ use $h=7$ to exclude
$7\le |S|\le16$. Thus $S=0$ whenever $q\ge5$ in those ranges.

For $k>0$ the label of magnitude two forces $q\ge4$. For odd $k$,
$n$ is 15 or 21. Thus $q\ge5$ or $q\ge7$ respectively and $S=0$,
contrary to parity. For $k=2$, $n=18$ and $q=6,9,18$.
For $k=4$, $n=24$ and $q=8,24$ since (8) requires $n/q$ odd
when $q$ is even. All these cases have $S=0$. If $q=9,18,24$
then $Dx=0$ since each entry has magnitude at most $6+k/2$.
The sign reversal above supplies the integral completion.

Call a row $j$ of $D$ active if $(Dx)_j\ne0$, and empty if $a_j=0$.
For any row, let $z_j$ be its number of empty neighbours in $C$.
The identity $Ca=24\mathbf1-a-Dd$ from (1) gives
```math
 z_j\ge 2+\big((Dd)_j-a_j\big)/2 .
 \tag{10}
```
Indeed $j$ has $14-a_j$ neighbours in $C$ and every nonempty
neighbour has size at least two. At every empty row the sum of
$Dx$ over its neighbours equals $2S$ by (1).

### Two or four positions of magnitude two

In the two remaining cases $(k,q)=(2,6),(4,8)$ we have $S=0$.
The entries of $Dx$ are $0,\pm q$. There is at most one row of
each active sign. Indeed the full mass of either sign of $x$ is
seven or eight respectively. To get six in the first case, two
rows would share positive mass at least five, requiring at least
three common ones. In the second case they would share mass eight.

All $d_i\ge1$. For $q=6$, the off-diagonal squared norms at unit
positions are at least $9/36+2/9$, and at double positions at least
$11/9$. For $q=8$, use $7/64+4/16$ and $8/16+3/4$, respectively.
Thus if there is an active row, (10) forces at least two empty
neighbours. Each must also see an opposite active row. Consequently
there are two active rows, sharing exactly two empty neighbours,
with no edge between them. Equality in (10) shows that each selected
index has $d_i=1$ and every nonempty neighbour of an active row
has size two. In particular $D_i Fx=-(Dx)_i$ for either active row,
by (1).

For $q=6$ put $\alpha=\delta/6$ with $\delta=\pm1$ and denote
the two double signs by $\eta_j=x_j/2$ and their sum by $T$.
Both double positions are selected by active rows, since a row
of mass six can miss at most one unit of the seven on its side.
Thus $d_j=1$ there. The lower bound $11/9$ above, together with
$G_{jj}^2\ge1/36$, forces every magnitude on such a row to be
minimal. This gives
```math
 F_{j\ell}=\delta\eta_j x_\ell/3\quad(|x_\ell|=1),\qquad
 F_{jh}=-\delta\eta_j\eta_h/3\quad(h\ne j,\ |x_h|=2),
 \qquad F_{jj}=\delta/6-1/2 .
```
Summing yields $1=-\delta\eta_j T+(\delta-1)/2$.
Hence $\delta=-1$ and both doubles have the same sign, which we can
take to be positive. The positive active row selects both doubles
and two positive units. No neighbouring row selects a double,
since a nonempty one is a cancelling pair. At a double position
the left side of $DF=2J-(C+I)D$ is $-1$ and the right side is one.

For $q=8$ the two active rows select exactly the two sign sets,
so all $d_i=1$. Let $u=\mathop{\mathrm{sgn}}x$ be their difference
as a column vector. Then $u^t Fx=-16$. In each double row the
eight unit entries of $F$ must have magnitude $1/4$, its other
three off-diagonal entries magnitude $1/2$, and $G_{ii}=0$.
There are two possible magnitudes of $\alpha$ modulo integers.

* For $\alpha=3\delta/8$, $\delta=\pm1$, a unit row of $G$ is
  forced to the minimum squared norm
  $(7\cdot9+4\cdot4+1)/64=5/4$.
  In $F$ the unit by unit block therefore equals
  $(3\delta/8)x_U x_U^t+hI$ for the unit positions $U$, where
  $h=-(1+\delta)/2$. Its entries against double positions $j$ are
  $-\delta x_i x_j/8$. The degree equation on each unit position is
  $1=h+\delta x_i(\sum_{\ell\in U}x_\ell)/2$ by $S=0$. This
  is impossible for mixed unit signs, and also when all eight agree.
* For $\alpha=\delta/8$ the minimum squared norm in a unit row
  of $G$ is $(7+16+9)/64=1/2$. Exactly $3/4$ must be added.
  The double entries are already fixed. A change to the nearest
  alternate diagonal costs $1/4$, and any further diagonal change
  costs more than $3/4$ relative to the minimum. Thus exactly one
  unit off-diagonal entry changes, at cost $3/4$. In
  $F=K+\delta xx^t/8$ the unit row of $K$ has diagonal
  $h=-(1+\delta)/2$ and just one off-diagonal entry $-\delta x_i x_j$
  at a unit position. Its sum must be one, so $\delta=-1$ and this
  entry joins indices of equal sign. The double block of $K$ has
  diagonal zero and off-diagonal entries zero or $u_i u_j$.
  But $u^t Fx=-16$ now requires $u^t Kx=32$, of which eight comes
  from the unit block. The double block can give 24 only with all
  twelve off-diagonal entries nonzero. Its row sums would then be
  $u_i\sum_{\ell\notin U}u_\ell-1$, which cannot be one on all
  four indices.

Thus $Dx=0$ in both remaining cases with doubles. Since $q=n/3$,
the sign reversal in the vanishing exterior image argument, namely
$F'=F-\varepsilon7xx^t/n$, gives a block of denominator dividing
three by (8). If the denominator is three, every entry is still
nonintegral, but all labels agree up to sign, since both units and
doubles are signs modulo three. It suffices to exclude this case
below.

## A single class of twelve

Here take $|x_i|=1$ throughout, so $n=12$. By (8) the denominator
is 3, 4 or 12. For $q=12$ we have $S=0$ by (9) and then $Dx=0$,
so the sign reversal gives integrality. Write $\alpha=\delta/q$
with $\delta=\pm1$ for the two remaining denominators.

For $q=3$, a nonzero $S$ would have magnitude at least six by
parity. But (9) with $h=3$ fails at six and twelve and hence
throughout this interval. For $q=4$ the same argument leaves only
$|S|=4$ or zero. Suppose $S=4$ after a possible sign change.
All $d_i\ge1$ by the eleven off-diagonal squares of magnitude
at least $1/16$ each. A nonzero entry of $Dx$ requires at least
four selected indices, so $L\ge2\mathbf1^tDx$. The four negative
positions have total $d$ at least four. Thus
```math
 96\ge 2(56-d^tx)+2\sum_{x_i=1}(d_i-1)\ge104 ,
```
impossible. Hence $S=0$.

### Integral correction

Put $p_i=K_{ii}$ and
```math
 P_i=p_i^2+\sum_{\ell\ne i}K_{i\ell}(K_{i\ell}-1)\ \ge p_i^2,\qquad
 \lambda_i=x_i(Kx)_i,\qquad z_i=2x_i(Gx)_i .
```
Here $P_i\equiv p_i\bmod2$. Expanding the norm of row $i$ and
using $K\mathbf1=d$ yields
```math
 2\delta\lambda_i=-qP_i-\delta-12/q,\qquad
 z_i=\delta(12/q-qP_i).
 \tag{11}
```
Projection of the row of $G$ onto $\mathbf1,x$ gives
```math
 z_i^2\le4\big(12(d_i+1/4)-(d_i+1/2)^2\big)\le132,
 \qquad
 \sum_i z_i^2=588-4\|Dx\|^2 .
 \tag{12}
```
The integer $d_i$ has the same parity as $\lambda_i$. The sum
of the negative magnitudes of the off-diagonal entries in row $i$
of $K$ is at most $(P_i-p_i^2)/2$. Using separately the positions
with the same sign as $x_i$ and with the opposite sign gives
```math
 d_i\ge -\lambda_i+2p_i-P_i+p_i^2,\qquad
 d_i\ge \lambda_i-P_i+p_i^2 .
 \tag{13}
```

### Denominator three

Here $P_i$ and $p_i$ are odd by (11). Since the trace of $F$ is
$\sum p_i+4\delta$, it is divisible by fourteen.

If $\delta=1$, then (13) gives
$d_i\ge(P_i+5)/2+p_i^2+2p_i\ge p_i^2+2p_i+3$.
For $p_i=-1$ this gives $d_i\ge2$ and for $p_i=1,-3$ it gives
$d_i\ge6$. Other odd values would force $d_i(d_i-1)>96$.
Consequently at most two indices have $p_i\ne-1$, by (2). The
trace lies between $-12$ and $-4$, impossible.

For $\delta=-1$ the second bound in (13) gives
$d_i\ge(P_i+3)/2+p_i^2\ge(P_i+5)/2$.
All $d_i\ge3$, so $L\le24$. Since a nonzero $(Dx)_j$ has magnitude
at least three, $(Dx)_j^2\le3a_j(a_j-2)$ also holds, giving
$\sum z_i^2\ge588-12L\ge300$. But (11) and (12) allow only
$P_i=1,3,5$. For these values, respectively, $z_i^2=1,25,121$
and $d_i\ge3,4,5$, so
```math
 \sum z_i^2\le12+9\sum_i(d_i(d_i-1)-6)\le228 .
```
This excludes denominator three, including blocks obtained by
the earlier sign reversal.

### Denominator four

If $Dx=0$ then the same sign reversal with $q=n/3$ gives
integrality or the excluded denominator three. Assume $Dx\ne0$.
Here $d_i\ge1$ throughout by the off-diagonal entries. Both
active signs occur because (10) gives every active row at least
two empty neighbours and $S=0$ forces cancellation at each of them.
Each nonzero entry of $Dx$ is $\pm4$ because there are six indices
per sign. An active row of positive sign selects either four
positives alone, five positives and one negative, or all six
positives and two negatives. The same holds with signs reversed.
In a given sign, if two or more active rows occur they each select
four indices, since two rows can overlap in at most two. Their
omitted pairs in the six indices are disjoint, so there are at most
three rows of that sign. Thus $r\le6$. Equations (2), (11) and
(12) give
```math
 P_i\in\{0,1,2,3\},\qquad
 z_i^2\in\{9,1,25,81\}\ \text{respectively},\qquad
 \sum z_i^2=588-64r,\qquad
 \sum d_i(d_i-1)\le96-8r .
 \tag{14}
```

For $\delta=1$, (11) and (13) give $d_i$ even with
$d_i\ge P_i+1+(p_i+1)^2$. Thus each $d_i\ge2$, and each active
row has at least four empty neighbours. Each opposite active row
can share at most two, so each sign has at least two active rows.
In particular $r\ge4$ and all active rows have size four.

If $P_i=3$, equality $d_i=4$ would give $\lambda_i=-8$ and
$p_i=-1$. The sum of the six opposite entries of $K$ is then
$(d_i-\lambda_i)/2=6$. All six must be ones, since the same-sign
sum is $-2$, using up the entire cost $P_i-p_i^2=2$ on a negative
off-diagonal entry. In $F$ those six entries are $3/4$. An active
row of the opposite sign gives an entry three in $DF$, contrary
to (1). Thus $P_i=3$ requires $d_i\ge6$.

After the baseline $d_i\ge2$, at most $96-8r-24\le40$ remains in
(14) for the excess in $\sum d_i(d_i-1)$. A value $P_i=2$ costs at
least ten extra since $d_i\ge4$, and $P_i=3$ costs at least 28 extra.
Thus there are at most four twos, or one three and at most one two.
It follows that
$\sum z_i^2\le108+\max(4\cdot16,72+16)=196$, whereas (14)
requires at least 204.

For $\delta=-1$, (11) and (13) give $d_i$ odd with
$d_i\ge P_i+1+p_i^2$. If $P_i=3$ and $d_i=5$ then $\lambda_i=7$.
The opposite sum is $-1$ and the same-sign sum is six.
Since $p_i=\pm1$ and the entire off-diagonal cost two is used to
make the opposite sum negative, the same-sign entries must all be
one, including the diagonal, with only one $-1$ in the opposite
positions. Any active row of the same sign therefore gives an
entry at least three in $DF$. Indeed its sum on that column of $K$
is at least four, and subtracting $xx^t/4$ decreases it by one.
This contradicts (1). Hence $P_i=3$ requires $d_i\ge7$.

Write $n_j$ for the count of $P_i=j$ for $j=1,2,3$. By (14),
```math
 -n_1+2n_2+9n_3=60-8r,\qquad
 6n_1+6n_2+42n_3\le96-8r .
```
The first left side is at most one third of the second, so
$r\ge21/4$. Thus $r=6$, and the two relations give $n_3=0$
and $n_1=0$. In detail, substituting
$2n_2=12+n_1-9n_3$ gives $9n_1+15n_3\le12$ and $n_1$ even
once $n_3=0$. Every $p_i$ is now even with $p_i^2\le2$, so
$\mathop{\mathrm{tr}}F=-3$, a contradiction.

## Recovery and uniqueness

Every possibility either gives an integral completion or has been
excluded. The integral symmetric matrix has zero diagonal and binary
entries, so the two graph equations give the required parameters.
Its matrix $J-I-2A$ contains the 87 original normalized columns.
Undo the sign changes and permutations to obtain the prescribed lines.

In any full extension, the normalized row sums of the first 87
columns are at least 58. Thus all full row sums are positive, and
the [recovery argument](outer_triangles.md#recovering-a-graph-at-equality)
forces the graph normalization just used. Any two completions give
the same 87 labelled adjacency columns, so coincide by
[labelled row rigidity](archive/adjacency_rigidity.md#the-threshold).
This proves uniqueness of the completing lines. The argument does
not decide whether a family of 87 lines exists.

## Classification of the fractional solutions

The proof also characterizes the exception to integrality. Suppose
a rational symmetric solution $A$ of the two graph equations has
exactly twelve nonintegral rows. Then
```math
 A=A_0-\frac7{12}xx^t ,
```
where $A_0$ is a Conway graph adjacency matrix and $x$ is the
difference of the indicators of two disjoint triangular prisms
with no edge between them. Conversely every such difference in a
graph gives a solution with exactly twelve nonintegral rows.

Indeed the block argument gives an integral solution $A_0$ with
the same $C,D$. Write $F_0$ for its last block. The image of
$F-F_0$ lies in $H=\ker D\cap\mathbf1^\perp$ by (1), so $H$
has dimension one by (6). Again by (1), $H$ is invariant under
both $F$ and $F_0$. Choose a primitive integral vector spanning
the rational line $H$ and extend it by zeros to all 99 coordinates.
It is a $3$ or $-4$ eigenvector of $A_0$, so its reduction modulo
seven is nonzero and belongs to the centered Seidel kernel of
$A_0$. The [weight-twelve classification](outer_triangles.md#centered-words-of-weight-twelve)
therefore forces the twelve positions to be exactly two such prisms.
Their indicator difference $x$ is a genuine $3$-eigenvector of
$A_0$, hence spans $H$ on these positions. Symmetry gives agreement
of $F,F_0$ on $H^\perp$, so the eigenvalue on $x$ must change
from $3$ to $-4$. Since $x^tx=12$, this is precisely the displayed
formula. The same eigenvalue change verifies the converse, since
$x$ is centered and all modified entries change by $\pm7/12$.
