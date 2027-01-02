# Automatic completion

This paper argument concerns the [unrestricted sign families](outer_triangles.md#equiangular-sign-vectors)
for the [Conway problem](../lean/Conway99/MathlibStatement.lean).
It has not been verified in Lean. The question is whether every
family of 85 compatible columns extends. The
[normalization](column_weights.md) and
[rational completion](outer_triangles.md#a-rational-completion)
leave at most fourteen nonintegral rows.
The [87-column argument](extension_87.md) settles the case of at
most twelve. For exactly thirteen the [earlier restrictions](fractional_rows.md)
give a cyclic group of fractional labels with denominator $q\ge7$.
Here we reduce any obstruction with thirteen fractional rows to
a finite cyclic quotient and a denominator $q\ge10$ prime to
three. At least four sign classes are necessary, with largest size
four or five. The known rows have at least 35 triples and at most
three larger supports on the missing positions. For fourteen
nonintegral rows with noncyclic fractional group of exponent two
only the weights $8,10,10$ remain, with the block form and support
counts derived below. The remaining cases are specified at the end.
Automatic completion at 85 and at 86
remains open in this argument.

## A strengthened singleton bound

Use the notation $F,G,D,d$ and the
[cut identities](fractional_rows.md#cuts-and-pairs), with thirteen
fractional rows. For $U$ of size $k$ write $b_U=\sum_{i\in U}d_i$,
$z=D\mathbf1_U$, $h_U=G\mathbf1_U-\mathbf1$ and
$`\sigma_U=\#\{j:z_j=1\}`$. In particular
```math
 \sigma_U\ge(67/4-2k)k-13+\|h_U\|^2,\qquad
 \mathbf1^th_U=b_U+k/2-13 .
 \tag{1}
```
Every set of five positions satisfies $\sigma_U\ge22$. Indeed (1)
gives $`\sigma_U\ge20.75+\|h_U\|^2`$. If $\sigma_U\le21$, the
integer-valued left side of the earlier cut identity forces
$`\|h_U\|^2=1/4`$. The vector $v=2h_U$ has squared norm one and odd
integral sum $s$ with $|s|\le3$. Also $Dv=2DF\mathbf1_U+z-2D\mathbf1$
is integral with at least 21 odd entries. Thus
```math
 49/4+2s^2=\|Dv\|^2+\|Gv\|^2\ge21 .
```
This excludes $|s|=1$. At $|s|=3$ use $t^2\ge|t|$ on $Dv$ and
$t^2\ge|t|-1/4$ on $Gv$. Since their entry sums add to $29s/2$,
we obtain $49/4+18\ge87/2-13/4$, also impossible.

## Denominator seven

Write $F=K+\delta xx^t/7$ for integral $K$ with
$\delta=\pm1,\pm2,\pm3$, where $x$ is a lift of a generator of the
label code modulo seven. All entries of $x$ are nonzero modulo seven,
its sum and squared norm are divisible by seven, and $Dx$ is
divisible by seven. The same holds for any nonzero multiple modulo
seven. Choose centered lifts with absolute values one, two, three,
and write $a,b,c$ for their multiplicities. Powers of two permute
the three classes cyclically. For every such lift $x$ of sum $s$,
```math
 (49/4)x^t x+2s^2=\|Dx\|^2+\|Gx\|^2
 \ge(203/2)|s|-637/4 .
 \tag{2}
```
Use $t^2\ge7|t|$ on $Dx$ and $t^2\ge7|t|-49/4$ on $Gx$.

We have $a+b+c=13$ and $3b+c\equiv1\bmod7$. If $c$ is the
smallest multiplicity then $c\le4$. At $c=0$ the possibilities
are $(8,5,0)$ and $(1,12,0)$. At $c=1$ the only possibility is
$(5,7,1)$. At $c=2$ one gets $(9,2,2)$ up to cyclic permutation.
At $c=3$ one gets $(6,4,3)$, while $c=4$ would require $b\ge6$.
The case $(1,12,0)$ rotates to $(12,0,1)$, giving squared norm 21.
For $(9,2,2)$ it is 35. Both are impossible since the sum must be
an odd multiple of seven and (2) fails at $|s|=7$ and throughout
the available interval up to $|s|=17$ by convexity.

### Two classes

For $(8,5,0)$ the squared norm is 28. Equation (2) forces sum zero,
since any nonzero sum has magnitude at least fourteen and at most
eighteen. Call a row of $D$ active if its sum against $x$ is nonzero.
The mass of either sign is nine. Thus each active row has sum
$\pm7$ and there is at most one row of each sign. Indeed two rows
of the same sign would share mass at least five, hence at least
three positions.

Each unit position has $d_i\ge2$ and every double has $d_i\ge1$.
To verify this, multiply the squared row norms of $G$ by 49.
At a unit the minimum for $|\delta|=1,2,3$ is respectively
$33.25,75.25,68.25$. In the first case the next possible increases
are 14 on the diagonal, 21 at doubles and 35 at other units.
Only one diagonal is available, so $61.25$ cannot be attained.
At a double the minimum is at least $26.25$. All these estimates
use just the distance of each prescribed entry to the integers.

At an active row with support $T$, the number of neighbours in $C$
whose $D$ row is empty is at least
```math
 1+\tfrac12\sum_{i\in T}(d_i-1).
```
Indeed $C D\mathbf1=26\mathbf1-D\mathbf1-Dd$, and every nonempty
neighbour has size at least two. At each empty neighbour, the
sums of $Dx$ over its own neighbours cancel since
$DF=2J-(C+I)D$ and $s=0$. Hence if there is an active row, both
signs occur and their rows share every empty neighbour. They share
at most two, so each active row uses at most two unit positions.
It therefore needs at least three doubles of its sign, impossible
with only five doubles.

Thus $Dx=0$. The [centered kernel](fractional_rows.md#the-centered-incidence-kernel)
is a line, so $2Gx=\pm7x$. Expanding $F^2+F$ at a unit diagonal
gives $2x_i(Gx)_i\equiv28\delta/7\bmod7$, a contradiction.

### Five units, seven doubles and a singleton

Let $U,B$ be the sets of units and doubles and $e$ the remaining
position. Choose $x_e=3$. Write $u,w$ for the signs on $U,B$.
The lifts $(u,2w,3)$ and $(3u,-w,2)$ have squared norms 42 and
56. Both have sum zero by (2), since a nonzero sum has magnitude
fourteen, and even for norm 56 the left side is $1078$ against
$1261.75$. Hence both $u$ and $w$ have sum $-1$.

Every row meeting $U$ exactly once and avoiding $e$ has size at
least four by reduction modulo seven. All other rows meeting $U$
once have size at least three. As only $14-d_e$ rows can use $e$,
the [total contact identity](fractional_rows.md#cuts-and-pairs)
gives
```math
 130\ge8\sigma_U-70+5d_e+\sum_i d_i(d_i-1).
 \tag{3}
```

For $|\delta|=1$ the minimum of $`49\|G_i\|^2`$ is $47.25$ on $U$,
$75.25$ on $B$ and $54.25$ at $e$. On a unit, attaining $61.25$
would require changing the nearest lift of the diagonal alone.
The nearest lifts in this row have sum $-\delta/2$, since $x$
has sum zero. Changing the diagonal adds $\delta$, which does not
give $3/2$. Thus all twelve nonsingleton degrees are at least two
and $d_e\ge1$. With $\sigma_U\ge22$ this violates (3).

For $|\delta|=2$ the minima are $82.25,61.25,33.25$, respectively.
At $e$ the required increase of 28 for degree one cannot be
obtained from the available increases of $35,21,42$. So $d_e\ge2$,
and all units have degree at least two. Also $`\|h_U\|^2\ge75.25/49`$
by the fractional entries alone. Indeed they have magnitude at
least $3/14$ on $U$, $3/7$ on $B$ and $1/7$ at $e$. Thus
$\sigma_U\ge23$, contradicting (3).

For $|\delta|=3$ we have $d_e\ge2$ from the minimum $89.25$ there.
Write $\delta=3\eta$ with $\eta=\pm1$ and let $j$ count doubles of
degree one. The minimum $40.25$ on a double row already requires
degree at least one. To attain $61.25$ no unit entry in this row
can change from its nearest lift since such a change costs 35.
Thus on those $j$ rows the entries against units are
$-\eta w_i u_\ell/7$, giving $(h_U)_i=\eta w_i/7-1$. The baseline
lower bounds on absolute values of entries of $h_U$ are $1/14$ on
units, $1/7$ on doubles and $2/7$ at $e$. Consequently
```math
 \|h_U\|^2\ge1/4+5j/7,\qquad
 \sigma_U\ge\max(22,21+5j/7).
```
Using the second bound in (3) gives $130\ge124+26j/7$, hence
$j\le1$. Using $\sigma_U\ge22$ then requires equality, with $j=1$
and all unit degrees at most one. But $b_U\le5$ gives
$`\|h_U\|^2\ge(11/2)^2/13`$ and $\sigma_U\ge24$ by (1).

### Six units, four doubles and three triples

Here call the three sets $U,B,T$. Denote their sign sums by
$u,w,t$. The lifts $x$ and $y$ with coefficients $(1,2,3)$ and
$(3,-1,2)$ against those signs have squared norms 49 and 70.
The sum of $x$ is $\pm7$ by (2), since 21 is too large.
Take it to be seven. The sum of $y$ is zero, since (2) fails
at fourteen even for squared norm seventy. Hence
```math
 u=1-t,\qquad w=3-t,\qquad t\in\{-1,1,3\}.
```
Write $m_j$ for the number of rows of size $j$ and
$`V=\|d-\mathbf1\|^2`$. A pair row joins opposite labels, each
such pair occurring at most twice. Thus
```math
 39+V+\sum_{j\ge4}j(j-3)m_j
 =2m_2\le61-u^2-w^2-t^2.
 \tag{4}
```
Call $r=\mathbf1^tDx/7$. Since $d^tx=98-7r$, we have
```math
 (d-\mathbf1)^t x=7(13-r),\qquad V\ge(13-r)^2 .
 \tag{5}
```
Each size-three row with positive sum is of type $BBT$ or $TTU$
and uses positive signs. All other positive rows cost at least
four per unit of sum divided by seven in (4), since
$j(j-3)\ge4\lfloor3j/7\rfloor$ for $j\ge4$.

If $t=-1$, (4) gives $V\le1$ and no row larger than three.
Then $r\ge12$ by (5), requiring at least twelve positive triples.
The only positive position in $T$ would be in every such triple.
Each of the four positive doubles can occur with it at most three
times, leaving room for only six triples since two doubles are
needed.

For $t=1,3$, let $m$ count the positive triples. We claim $m\le9$.
In these triples a repeated class has two or three positive
positions available. When two are available the common pair
occurs at most three times. When three are available, the other
class offers exactly two positions. If there are $l$ triples of
this type, sum the bound six on the three pair counts in each
[zero-sum triple](fractional_rows.md#a-three-part-cut).
The repeated class gives three possible pairs and the cross
pairs number six. Cauchy–Schwarz gives
```math
 6l\ge l^2/3+(2l)^2/6=l^2 .
```
Thus the two types together supply at most nine.

For $t=3$ inequality (4) gives $V+4\max(0,r-9)\le9$.
Equation (5) makes this impossible, since the minimum of
$(13-r)^2+4\max(0,r-9)$ is twelve.

For $t=1$ equality $m=9$ would saturate all three positive
double pairs and all six positive double to triple pairs at
multiplicity two by equality in the last Cauchy bound. No such
pair can occur in an additional row, since each corresponding
triple already has sum six of its three pair counts. The two
positive positions in $T$ occur together three times and cannot
recur either. Any further positive row could then use at most
one positive position from $B\cup T$, plus at most three positive
units, for a sum at most six. Hence for $r\ge10$ we must have
$m\le8$ and
```math
 V+4(r-8)\le17.
```
This fails for $r\ge13$. At $r=12$ we would have $V\le1$, which
cannot yield the scalar product seven in (5). At $r=11$ we
would need scalar product fourteen with $V\le5$. Five unit
entries give at most $3+3+3+2+2=13$. An entry of magnitude two
leaves room for only one other unit and gives at most nine.
At $r=10$ equality in (5) would require the integer vector
$d-\mathbf1$ to be $3x/7$.

Finally $r\le9$ would imply
$`\|d-\mathbf1-4x/7\|^2\le17-32+16=1`$, while the squared
distance of $4x/7$ to the nearest integer vector is
$(6\cdot9+4+3\cdot4)/49>1$. This excludes denominator seven.

## At most two classes

Suppose now that $q\ge8$ and that the fractional labels form at most
two classes up to sign. A single class gives $q\mid13$ and all
thirteen signs equal by the sum condition, contrary to a pair row.

Suppose first neither class is twice the other up to sign. Let $U$
be the smaller, $k=|U|$. Each row hitting $U$ exactly once has size
at least four. Thus
```math
 130\ge8\sigma_U+\sum_{i\in U}d_i(d_i-1).
```
For $k=2$ use $\sigma_U\ge22-b_U$, giving at least
$176-2\cdot20=136$. For $3\le k\le5$ use (1), giving
$\sigma_U\ge20$. For $k=6$ it gives $\sigma_U\ge16$, so the sum of
the degree costs is at most two and $b_U\le7$. But then
$\sigma_U\ge22.5-2b_U+(b_U+3)^2/13>16$.
At $k=1$ the exceptional position $i$ must occur in a four-set,
since $15(14-d_i)+d_i(d_i-1)\ge146$. Its label therefore equals
three times the other up to sign. With representatives having twelve
unit entries and one of magnitude three the squared norm is 21.
Thus $q\mid21$ forces $q=21$, incompatible with an odd sum of
absolute value at most fifteen.

In the remaining case use representatives $x$ consisting of units
and $k$ doubles, with $1\le k\le12$. Then $q\mid n=13+3k$.
In fact $n/q\le2$. If this quotient exceeds two, it is at most six
and prime to three, so four or five. It must also be prime to $q$
at two. For quotient four, $q$ is odd, $8\le q\le12$ and
$q\equiv1\bmod3$, impossible. For quotient five, $8\le q\le9$
and $q\equiv2\bmod3$, forcing $q=8,k=9$ and a binary word of
weight four, impossible.

Since $`\|x\|_1<n`$, divisibility of the sum by $q$ and its parity
force sum zero. Indeed at quotient two, $q$ is odd and the sum even.
Each sign has mass strictly less than $q$, so $Dx=0$. By the
[centered kernel argument](fractional_rows.md#consequence-for-real-null-vectors)
we can reverse the eigenvalue on $x$ to obtain denominator dividing
$n/q$. This gives an integral row since denominator two with thirteen
fractional rows has already been excluded. The 87-column completion
now applies.

In particular any obstruction on thirteen positions has at least
three distinct sign classes and denominator at least eight.

## Denominator eight

Write $F=K+\delta xx^t/8$ with $\delta=\pm1,\pm3$ and
$`|x_i|\in\{1,2,3,4\}`$. As in the
[cyclic representation](fractional_rows.md#the-small-denominators),
$x^t x$ is eight times an odd integer and $Dx$ and $\mathbf1^t x$
are divisible by eight. This holds for every lift of every generator.
For a lift of squared norm $n$ and sum $s$ the analogue of (2) is
```math
 (49/4)n+2s^2\ge116|s|-208 .
 \tag{6}
```
In particular at $n\le40$ the sum is zero for our lifts, and at
$n\le88$ its magnitude is at most eight. Indeed the inequality fails
at eight for $n=40$ and at sixteen for $n=88$, and continues to
fail up to the maximum possible $\sqrt{13n}$ in either range.
The number of odd positions is eight or twelve by the binary weight
bound and reduction of $x^tx$ modulo four.

### Eight odd positions

Write $O$ for the odd positions. Each row of $D$ selects zero or
two of them by the [binary cut](fractional_rows.md#binary-rank).
The number of positions with magnitude two is even by reduction of
$x^tx$ modulo eight. It cannot be zero since there cannot be four
order-two labels. It cannot be two by the
[three-part cut](fractional_rows.md#a-three-part-cut) on the five
remaining positions. Thus there are four doubles in a set $B$ and
one position $e$ of magnitude four.

Let $b$ count positions of magnitude three among the odd positions,
choosing the generator so $b\le4$ by multiplication by three.
Since $x^t x=40+8b$, we have $b=0,2,4$. The two choices of sign
at $e$ give sums differing by eight, excluding $b=0$ by (6).
Let $u,w,t$ be the sign sums at positions of magnitude one,
three and two, respectively. Both $x$ and the centered lift
of $3x$ have squared norm at most 88, for either sign at $e$.
Thus after an overall sign choice
```math
 u+3w+2t=4,\qquad 3u+w-2t=\pm4 .
```
The positive sign would imply $u+w=2$ and $t=u-1$, contrary
to even parity of $u,t$. Hence $w=-u$ and $t=2+u$.

Let $v$ be the signed lift on $O$ of the residues of $x$ modulo
four, zero elsewhere. Its sum is $2u$. The entries of $Dv$ are
zero or $\pm2$, the latter exactly when the number of contacts
with $B$ is odd. If $|u|=4$, every row with two odd positions
therefore contains at least one further position. There are at
least 47 such rows by the
[weight-eight estimate](fractional_rows.md#the-centered-incidence-kernel),
exceeding the cost 130. The bound $|u|\le b\le4$ excludes larger
values. If $u=0$ then $t=2$ and $h_B$ has twelve half entries,
on $O$ and $B$. Thus $\sigma_B\ge25$ by (1), impossible since
```math
 98=\|Dv\|^2+\|Gv\|^2\ge4\sigma_B.
```

We are left with $|u|=2$. Counting opposite pairs as in (4) gives
```math
 39+V+\sum_{j\ge4}j(j-3)m_j
 \le (8-b)^2+b^2+16-2u^2-t^2 .
 \tag{7}
```
This excludes $u=2,t=4$ and leaves $u=-2,t=0$. At $b=4$ we have
$V\le1$. The row at $e$ has eight half entries off its diagonal,
so $d_e\ge2$ and all other degrees are one. On $B$ a row of $G$
has eight odd quarters against $O$ and three further half entries.
Degree one requires all magnitudes minimal and all other entries
zero. Writing $\eta=\pm1$ for $\delta\bmod4$, the sum against $O$
is therefore $\eta(x_i/2)(u-w)/4$ on row $i\in B$. For one of
the two signs on $B$ this equals $-1$, precluding total row sum
$3/2$.

At $b=2$ the positive unit positions number two and both positions
of magnitude three are positive. A triple through $e$ uses either
one of each of these two types, or two doubles of equal sign.
In the first case, if there are $l$ triples, the upper bound six
on their pair counts gives
$6l\ge l^2/2+l^2/2+l^2/4$, so $l\le4$.
In the second case there are two possible triples, each of which
occurs at most twice by the same upper bound. Thus $e$ uses at
least $6-d_e$ rows of size at least four, since it is in no pair.
But (7) would then require
```math
 (d_e-1)^2+4(6-d_e)\le9 ,
```
whose left side is at least sixteen.

### Twelve odd positions

Here the even position $e$ has magnitude two by reduction of
$x^t x$ modulo eight. Choose $x_e=2$. Let $B$ be the set of
positions of magnitude three, with $b=|B|\le6$ after a possible
change of generator. The squared norm $16+8b$ requires $b$ odd.
Write $u,w$ for the sign sums at the units and on $B$.

All odd rows of $D$ must use $e$, so $m_3\le14-d_e$. Thus
```math
 \begin{aligned}
  (12-b)^2+b^2-u^2-w^2
  &\ge2m_2=39+V+\sum_{j\ge4}j(j-3)m_j\\
  &\ge39+V+\tfrac12\left(130-\sum d_i(d_i-1)-3(14-d_e)\right)\\
  &=83+\tfrac32d_e+\tfrac12\sum_i(d_i-1)(d_i-2).
 \end{aligned}
```
This excludes $b=5$. For $b=3$ we have $u+3w+2=0$ by (6).
The displayed bound forces $w=-1,u=1$, and $2m_2\le88$.

At most four pair rows lie in $B$. Each triple meeting $B$
must use a negative position in $B$ together with $e$. Indeed
two doubles of the label three would have to be positive, and
there is only one positive position in $B$. Thus triples account
for at most six contacts with $B$ by (3) of the
[pair bounds](fractional_rows.md#cuts-and-pairs).
For the larger rows, charge a first contact to the row and
all further contacts to distinct pairs in $B$ on that row.
The total of the three pair counts in $B$ is at most seven
by (3), since two of them are opposite pairs. If $P\le4$ counts
pair rows in $B$, then
```math
 42-b_B\le2P+6+(49-V)/4+7-P\le 29.25-V/4.
```
This requires $b_B-V/4\ge12.75$, whereas each of the three
positions contributes at most two.

For $b=1$ the sum of $x$ is zero by (6) and each sign has mass
eight. A nonzero entry of $Dx$ therefore requires one entire
sign set with no position of the other sign, so there is at most
one such row per sign. The quarter entries at $e$ imply $d_e\ge1$.
For $|\delta|=1$ the minimum of $`64\|G_i\|^2`$ on units is 32,
and on the triple position it is 112. For $|\delta|=3$ these
minima are 96 and 16. Thus each active row has an empty neighbour
by the bound in the two-class argument, since each sign has at
least three unit positions. So if there is any active row there
are two, with the same empty neighbours numbering at most two.
The same bound forces the degree at the triple position to be
at most three. But any other row meeting that position and
omitting $e$ would need at least three units of the opposite
sign to balance. Such a row would intersect the opposite active
row in three positions. Consequently the triple position occurs
at most four times, once on its sign set and at most three times
with $e$. This contradicts its degree bound.

When $Dx=0$ the centered kernel argument gives an eigenvalue
reversal with denominator dividing $24/8=3$, and hence an integral
row. Thus denominator eight always gives completion.

## Denominator nine

Use centered representatives of the unit classes of absolute values
one, two and four modulo nine, with respective multiplicities $a,b,c$.
There are twelve positions in these classes and one exceptional
position $e$ of magnitude three by the
[ternary weight restriction](fractional_rows.md#the-label-group-is-cyclic).
Choose $x_e=3$ and write $u,v,w$ for the three sign sums.
Multiplication by two cyclically permutes the classes.
Reduction modulo three gives the lift $y$ with signs of the first
and third classes, reversed signs on the second and zero at $e$.
As in the [denominator-six argument](fractional_rows.md#denominator-six),
the sum is zero, so $u-v+w=0$. We have $`\|Dy\|^2\le147`$.
Every triple avoiding $e$ contributes nine to this squared norm,
since all three signs in it must agree. Also $d_e\ge2$ by twelve
thirds and the half-integral diagonal in $G$. Thus
$m_3\le16+14-d_e$. The same pair bound as for twelve odd positions
gives
```math
 a^2+b^2+c^2-u^2-v^2-w^2\ge2m_2
 \ge 59+\tfrac32d_e+\tfrac12\sum_i(d_i-1)(d_i-2)\ge62 .
```

Choose $c$ minimal. We have
$n=x^tx=21+3b+15c\equiv0\bmod9$, giving $b+2c\equiv2\bmod3$.
For $c\ge3$ the sum of squares is at most 54. At $c=2$ the
congruence requires $b=4$ or seven, neither reaching 62.
At $c=1$ the minimum and congruence give $b=3,6,9$, with $b=6$
excluded by the same bound. At $c=0$ we have $b=2,5,8,11$.
As in (6) the sum $s$ satisfies
```math
 (49/4)n+2s^2\ge(261/2)|s|-1053/4 .
```
For $n\le54$ this excludes any nonzero multiple of nine between
$-\sqrt{13n}$ and $\sqrt{13n}$ by checking magnitudes nine and
twenty-seven. In particular odd $n\le54$ is impossible. This leaves
$(a,b,c)=(2,9,1),(7,5,0),(1,11,0)$.

### Two small classes

In the first distribution let $A$ be the two unit positions and
$f$ the unique position of magnitude four. Any triple meeting $A$
exactly once must use $e$, by reduction modulo nine.
We charge eight to each singleton contact with $A$ and three to
each row containing $f$. An $A$ singleton costs at least eight in
$L$ unless it also uses $e$, when it costs at least three. A row
containing $f$ always costs at least three. We can therefore subtract
five per $A,e$ pair and three per $A,f$ pair to allow for overlap.
Additionally each row with $e$ but neither $A$ nor $f$ costs
at least three. By the pair bound of three, at least $5-d_e$ such
rows occur. Thus
```math
 L\ge8\sigma_A+3(14-d_f)-48+3(5-d_e).
```
Adding the degree costs gives
$130\ge136+38-48+11=137$. Here $\sigma_A\ge22-b_A$ and
$8\sigma_A+\sum_{i\in A}d_i(d_i-1)\ge136$ as before.

### Two balanced lifts

For $(7,5,0)$ take $x$ itself, with squared norm 36 and sum zero.
The sign sums satisfy $u=v=-1$. Thus each sign has mass ten, so
an active row needs at least nine of its own sign. There is at
most one per sign by the overlap bound of two. A positive row
needs $e$ and at least two positive units.

Write $F=K+\delta xx^t/9$ with $|\delta|=1,2,4$.
Every unit degree is at least two. The minimum of $`81\|G_i\|^2`$
on a unit is respectively $47.25,119.25,110.25$. In the first
case the increase to $101.25$ would have to be 54. The available
increases are 63 at the other units, 45 at doubles, 27 at $e$
and 18 at the diagonal, with only one of each of the last two.
Thus degree one is impossible. The double degrees are at least
one since their minimum scaled norm over the three choices is
at least $38.25$. Hence an active row would have an empty neighbour
and both active rows would have to occur. The positive row would
have at least three empty neighbours from the two unit degrees
and $d_e\ge2$. This contradicts the shared-neighbour bound of two.

For $(1,11,0)$ use the centered lift of $4x$. There are eleven
units and single positions of magnitudes three and four. The
squared norm is again 36 and the sum zero. An active row selects
an entire sign set of mass nine. Every unit degree is at least
one since the minimum scaled norm over the three possible
coefficients is $47.25$. The triple degree is at least two.
Hence the empty-neighbour bound is positive even if the degree
at the position of magnitude four is zero. Any active row thus
requires both sign sets as rows, with at most two empty neighbours.
The degree at the position of magnitude four would be at most
three. Yet every other row selecting it would have to select
the triple too, since otherwise four units of the opposite sign
would be necessary. Such a row would meet the opposite active
row in at least four positions. So the magnitude-four position
has at most four contacts, impossible.

In both distributions the balanced lift is in the centered kernel.
Eigenvalue reversal gives denominator dividing $36/9=4$ and hence
an integral row. This gives completion for denominator nine.

## A class of seven or more

Suppose at least seven positions have equal labels up to sign.
By the previous arguments we may assume $q\ge10$ and at least
three classes. The large class generates the label group. Indeed
any proper subgroup of a cyclic group is killed by some nonzero
character to a prime field. Its word would have support at most
six. Write its labels as units $\pm1$, and let $B$ be the other
$k\le6$ positions.

The bound $8\sigma_B+\sum_{i\in B}d_i(d_i-1)>130$ from the
two-class argument applies for $2\le k\le6$. Thus a triple
meets $B$ once, so some label has magnitude two. Let $T\subset B$
be the $t$ remaining positions whose labels are not doubles.
Put $b=k-t\ge1$. A row with a singleton contact in $B$ or $T$
has size at least three. A row counted for both requires at least
four positions, since its one label in $B$ cannot cancel two units.
If $r$ counts those rows, then
```math
 L\ge3\sigma_B+3\sigma_T+2r,\qquad
 \sigma_B+\sigma_T\le14b+2r .
 \tag{8}
```
The second bound holds since any row counted once must use a double.

In particular $t\le3$. If $t=5$ then $b=1$ and
$L\ge4(16+22)-14>130$. If $t=4$ then $b\le2$. Put
$z=\sum_{i\in T}d_i$. By (1),
```math
 4\sigma_T+\sum_{i\in T}d_i(d_i-1)
 \ge124-9z+4(z+2)^2/13+z^2/4>97 .
```
This contradicts $4\sigma_B-14b\ge36$ and (8).
Moreover if $k\le5$ and $t=3$ then $k\ge4$ and
$\sigma_B\ge22$. The three-position bound
$3\sigma_T+\sum_{i\in T}d_i(d_i-1)\ge72$
from the [three-part cut](fractional_rows.md#a-three-part-cut)
again contradicts (8).

Suppose a label at $i\in T$ has magnitude at least five in a
centered lift. No triple can meet $T$ in $i$ alone, since two units
or doubles have total mass at most four. The position $i$ has at
least $14-d_i-3(t-1)$ contacts with no other position from $T$.
Each costs at least five extra over $3\sigma_B+3\sigma_T$.
Indeed a row meeting both sets exactly once contains at least
five units in this case.

For $t=1$ the lower bound on $L+\sum d_i(d_i-1)$ is at least
$3\cdot16+8(14-d_i)+d_i(d_i-1)\ge140$.
For $t=2$, writing $j$ for the other position, use
$\sigma_T\ge22-d_i-d_j$. This gives at least
```math
 3\cdot16+66-3(d_i+d_j)+5(11-d_i)+
 d_i(d_i-1)+d_j(d_j-1)>130.
```
For $t=3$ the bound $\sigma_T\ge20$ gives at least
$3(16+20)+5(8-d_i)+d_i(d_i-1)\ge139$.
Thus every label in $T$ has magnitude three or four.

Write $c$ for the number of threes and $f$ for the number of fours.
For this lift of squared norm $n$ and mass $`m=\|x\|_1`$,
```math
 n=13+3k+5c+12f\le67,\qquad m=13+k+c+2f\le25 .
```
The standard sum inequality forces $\mathbf1^t x=0$. Otherwise
$z=|\mathbf1^t x|/q$ satisfies $1\le z\le3$ and
```math
 (49/4)n\ge q^2(29z/2-13/4-2z^2)\ge925 ,
```
which is impossible. In particular $n$ and $m$ are even.

In fact $m<2q$. A violation requires $10\le q\le12$.
At $q=10$ the binary support has size ten, giving $b+f=3$.
Then $m=16+2(c+f)$, so $c+f\ge2$. Equality to three would
require $k=6$ by the preceding bounds and hence $c=3,f=0$.
This would give $n=46$, impossible. If $c+f=2$ then
$38\le n=22+8c+12f\le46$, containing no odd multiple of ten.

At $q=11$ we would have $m=22$ or 24, and
$n=3m-26+2c+6f$ is a multiple of 22. Since $c+3f\le9$ the only
possibility is $m=22,n=44$ and $c+3f=2$. This gives $k=7$.
At $q=12$ we would have $m=24$, so $k+c+2f=11$.
As $c+f\le3$ with equality only at $k=6$, this requires
$k=6,c=1,f=2$. But the binary support has size eight and the
remaining positions have three doubles and two fours, violating
the three-part cut.

Thus each sign has mass less than $q$, giving $Dx=0$.
Reversing the eigenvalue gives denominator dividing $n/q\le6$,
and therefore an integral row.

Consequently any obstruction on thirteen positions has at least
three sign classes, each of size at most six, and denominator at
least ten.

## Exactly three classes

Assume $q\ge10$ and that there are precisely three classes, each
of size at most six. For a class of size $k$ write $s$ for its
signed imbalance. Let $M$ be four times the number of unordered
pairs of positions with opposite labels, so its contribution from
this class is $k^2-s^2$ unless the label has order two, when the
contribution is $2k(k-1)$. Then
```math
 2m_2\le M,\qquad 3m_3+2M\ge208 .
 \tag{9}
```
Indeed $3m_3=182-\mathbf1^td-2m_2-\sum_{j\ge4}jm_j$ and
$\sum_{j\ge4}jm_j\le2m_2-39-V$ by (4) of the
[pair bounds](fractional_rows.md#cuts-and-pairs).
Use $V-\mathbf1^td\ge-13$.

Some triple uses all three classes. Otherwise
$L\ge3\sum\sigma_U$ over the three classes as each triple supplies
at most one singleton and every larger row at most two.
For sizes one through six the lower bounds on
$3\sigma_U+\sum_{i\in U}d_i(d_i-1)$ are respectively
$38,58,72,66,66,48$ by (1) and the preceding estimates. Since the
sizes sum to thirteen, at most one class has size one, giving
at least $38+48+48>130$.

There cannot be a class of order three with more than one position.
Indeed $3\mid q$, so one of the classes consists of the unique
position mapping to zero modulo three. If the class of order
three were a different class, then $9\nmid q$ and its size would
be six. An odd prime factor of $q$ other than three would contradict
the odd weight bound on that class. A factor two would require the
binary word to vanish there, again impossible. Thus no triple can
lie inside a single class.

Nor can a class have order two. Suppose its size is $c\le3$,
using the [binary rank argument](fractional_rows.md#binary-rank).
The other classes have sizes at least four. If $q\equiv2\bmod4$,
the binary word has weight ten, but the order-two class is odd
and the three even positions cannot be a union of the other classes.
If $4\mid q$ then the other classes must both be odd by the
three-class triple. Thus the binary weight is $13-c$, a multiple
of four, giving $c=1$. Both other sizes are six. The order-two
label is their sum up to signs, so modulo $q/2$ they agree up to
sign and generate that cyclic group. The condition $q\mid x^tx$
then gives $q/2\mid12$, hence $q=12$ or $24$. Neither permits
a doubling relation between the two classes since they coincide
up to sign with a generator modulo $q/2$. Doubling either one
cannot give the order-two class by reduction modulo $q/2$ either.
Thus every triple must use the singleton, giving $m_3\le14$,
inconsistent with (9) since $M\le72$.

### Triple counts

Choose representatives of the classes summing to zero.
Every triple using all three has all signs equal relative to these
representatives, since another choice would force an order-two
label. Let $m_*$ count those triples. For either sign with counts
$a,b,c$ in the classes, let $l$ count the corresponding triples.
When the counts are positive, sum the bound six on their pair
counts and use Cauchy–Schwarz to obtain
```math
 6l\ge l^2\left(\frac1{ab}+\frac1{bc}+\frac1{ca}\right),
 \qquad 3l\le\frac{18abc}{a+b+c}\le\frac23(a+b+c)^2.
```
The last inequality also holds for a zero count. Summing both
signs gives
```math
 3m_*\le(169+(s_1+s_2+s_3)^2)/3
 \le169/3+\sum s_i^2 .
 \tag{10}
```
If no class were twice another up to sign, all triples would be
of this form. But then
```math
 3m_3+2M\le169/3+2\sum k_i^2\le169/3+146<208,
```
contradicting (9).

### The resulting lift

A doubling relation together with the three-class triple gives
a generator and its multiples two and three, up to sign. Write
$a,b,c$ for the class sizes in this order. The lift has
$n=13+3b+8c\le79$ and $m=13+b+2c\le31$.
Its sum must vanish. Indeed at $q\ge11$ use the same sum inequality
as before since $49n/4<9.25q^2$. At $q=10$, divisibility gives
$n\le70$ and again the same inequality applies. Thus $b$ is odd.
If $m<2q$ the two sign masses are below $q$, so $Dx=0$ and
reversal gives denominator at most seven. This suffices by the
preceding exclusions.

Suppose $m\ge2q$, so $q\le15$ and $n>m\ge2q$. For $b=1,3,5$
the residue of $n$ modulo eight is respectively zero, six, four.
If $q$ is odd then $n=4q$ or $6q$ since $n$ is even and at most
79. In the first case $b=5$, $q=7+2c$ and $m=18+2c\ge2q$,
giving $c\le2$, so $c=2$ and $q=11$. In the second case $q=11$
would give residue two, and $q=13$ would give $b=3,c=7$.
If $q$ is even, $q=12$ is impossible since the ternary weight
would require $c=1$, hence $b=6$. Thus $q=10$ or 14 and $n/q$
is odd. Since $13=b+a+c$ with all sizes at most six, $n\ge39$.
The only odd multiples in range above $2q$ are 50 and 70 for ten,
42 and 70 for fourteen. The values 42 and 50 have residue two,
leaving $n=70$.

At $q=11$, $(a,b,c)=(6,5,2)$, each sign has mass eleven.
Here every $d_i$ is positive. In a row of $G$ the three magnitudes
of the residues of $11F$ reduced into $[-5,5]$ are distinct and
nonzero. The off-diagonal entries alone have scaled squared norm
at least $6+5\cdot4+2\cdot9-9=35$ by taking the smallest magnitudes
with largest multiplicities first and allowing deletion of one
entry. This exceeds $121/4$.
An active row would have to be a whole sign set and both signs
would have to occur by the empty-neighbour argument. These two rows
alone would cost at least $6\cdot3+7\cdot4=46$ in
$\sum_{j\ge4}j(j-3)m_j$, contradicting $M\le65$.
Thus reversal applies.

At $n=70$ the sizes are $(4,3,6)$. Only triples of the three-class
type or those using two units and a double are possible, since
$q\ge10$. Let $l$ count the latter. The number of same-sign pairs of
units is $P=2+s_1^2/4$, so $l\le3P$. Also
$6l\ge l^2/P+4l^2/12$ by the same triple pair bounds. These give
$3l-s_1^2\le23$ for $|s_1|=0,2,4$ respectively by using $l\le6,9,12$.
Hence by (10),
```math
 3m_3+2M\le169/3+2(16+9+36)+23<208.
```
This concludes the three-class case.

## A class of six

Retain $q\ge10$ and suppose there are at least four classes.
Write $A$ for a largest class and assume $|A|=6$. Again this class
must generate $H$ since every nonzero character to a prime field
has support at least eight. Take its coefficients to be units.
Let $B$ be the remaining seven positions, with $b$ doubles forming
a set $P$ and $t=7-b$ other positions forming $T$. Then $t\ge2$.
Put $R=\sum_{j\ge4}m_j$. We use
```math
 V+4R\le M-39,\qquad \sigma_B\ge7.
 \tag{11}
```
In applying (11), a group of $k$ positions in one sign class
contributes at most $4\lfloor k^2/4\rfloor$ to $M$, except that
three order-two positions can contribute twelve. Thus the seven
positions partitioned into at least three classes contribute at
most 24. Indeed if the largest part has size five the others are
singletons. At size four the other parts contribute at most four.
At size at most three use the bound $8k/3$ per class with a possible
extra four once. In particular $M\le60$ and $R\le5$.

A triple meeting $B$ once must contain a double, so $b>0$. If
$b=1$ the nested contact argument of (8) gives
```math
 7+16\le\sigma_B+\sigma_T\le14-b_P+2R,\qquad
 b_P=\sum_{i\in P}d_i .
```
Thus $R=5$ and $V\le1$. This already implies $\sigma_T\ge17$
by (1), since $b_T\le7$. Hence $b_P=0$ and all other degrees are
one. But then $b_B=6$ gives $\sigma_B\ge8$, impossible.

For $b=2$ the five positions in $T$ are split into at least two
classes, giving contribution at most sixteen to $M$. Indeed the
largest class can have size four, or three with a further two, or
at most two. Thus $M\le56$ and $R\le4$. A triple selecting $T$
exactly once either uses a unit, a double and a position of
magnitude three, or uses both doubles with a position of magnitude
four. In the first type the unit and double signs agree and the
third position has the opposite sign.

If the doubles have opposite signs the second type is impossible.
For a given double, with $l$ such triples and $a,c$ available
units and third positions respectively, Cauchy on the pair counts
gives
```math
 l\le 6ac/(1+a+c)\le 3(a+c)/2 .
```
Adding both signs gives at most fifteen triples since at most four
positions of $T$ have magnitude three. But $\sigma_T\ge22$ and
$R\le4$.

If the doubles have the same sign then $M\le52$, $R\le3$.
For their common sign let $a,c$ again count the available unit
and magnitude-three positions. We have $a\le4$ since $a\ge5$
would give $M\le20+16$. Also $c\le3$ since four available positions
of the same sign would leave no opposite pair in $T$.
The number of first-type triples is at most $12ac/(2+a+c)$.
The second type has at most three triples by the common double
pair. If $a\le3$, this gives at most $13.5+3+3<22$ singleton
contacts with $T$. At $a=4$ we have $M\le48$ and $R\le2$, giving
at most $16+3+2<22$. This finishes the proof that $b\ge3$.

### Magnitudes beyond four

Let $H_0\subseteq T$ be the positions of magnitude at least five
in centered representatives and put $h=|H_0|$. If $h>0$, any
triple selecting $H_0$ once also uses a position of $T\setminus H_0$.
Hence
```math
 \sigma_{H_0}\le3h(t-h)+R .
 \tag{12}
```
If $t\le3$ and $h=1$, the position $i$ there requires
$R\ge8-d_i$. Thus $M-39\ge4(8-d_i)+(d_i-1)^2\ge24$,
contradicting (11). If $h=2$ and $t\le4$, (12) and (3) of the
pair bounds give $R\ge10-\sum_{i\in H_0}d_i$.
Again $M-39\ge24$ by completing the two squares.
For $h\ge3$ we have $t\le4$, so (12) gives at most fourteen
singleton contacts, contrary to (1).

It remains to consider $t=4,h=1$, with the high position $i$.
The inequality $R\ge5-d_i$ gives $M\ge51$. The three remaining
positions of $T$ have magnitude three or four, and must all have
the same magnitude $c$ since a split would give $M\le36+8+4$.
Consequently $M=52$, with exactly balanced units and a split of
two and one in signs on each of $P$ and $T\setminus H_0$.
All three positions of magnitude $c$ must occur with $i$ in
a triple, since otherwise $R\ge8-d_i$, already excluded.
Writing $z=x_i$, we have
```math
 z+c,\ z-c\ \in\{\pm1,\pm2\}\pmod q .
```
Hence $q\le2c+4\le12$ by subtraction and $5\le|z|\le6$.
If $c=4$, then $q$ must divide $18+3c^2+z^2=91$ or 102,
impossible for $10\le q\le12$.
If $c=3$ then $q=10$ and $|z|=5$. The triples through $i$ use
a double and a magnitude-three position of equal sign. The pair
count inequality gives at most $6\cdot2\cdot2/5+6/3<7$
such triples, since the two sign populations on each side are
two and one. But $V+4R\le13$ gives $d_i\le4$ and $R\le3$,
requiring at least seven. This proves $H_0$ empty.

### Centering

With $c,f$ now the counts of magnitudes three and four, both are
positive since there are at least four classes. The squared norm
is $34+5c+12f\le75$ and the mass is $20+c+2f\le27$. Thus the sum
vanishes by the previous estimate. Hence $c$ is even, giving $c=2$
and $f=1$ or two. The corresponding squared norms are 56 and 68.
Neither has a divisor $q$ between ten and thirteen. Thus each sign
has mass strictly below $q$ and the eigenvalue reversal applies.

## Full rational rank

Suppose no completion exists. We have at least four classes of
size at most five. At least one class has size at least four.
Indeed if all have size at most three then
$M\le8\cdot13/3+4<39$, allowing a single order-two class.
The maximum under the size-five bound is $M\le52$. To see this,
if there are two fives the other three positions contribute at
most four since they split. With one five and a four the four
remaining positions split and contribute at most twelve. Without
a four, the eight remaining positions contribute at most
$8\cdot8/3+4$. If all sizes are at most four, three fours give
at most 48. With two fours the remaining five contribute at most
sixteen, and with one four the remaining nine contribute at most
$8\cdot9/3+4$. Thus $V\le13$ by (11), and (9) gives $m_3\ge35$.

In particular $q$ is prime to three, since the argument with
the ternary lift in the denominator-nine proof applies to the
character of order three and gives $m_3\le16+14$. If $q$ is even
then the binary weight cannot be twelve by the same upper bound
on the number of triples using a single exceptional position as
in the denominator-eight proof.

There is no nonzero centered rational null vector of $D$.
Put $b=\sum d_i$, $D_2=\sum d_i^2$ and $N_{ij}=(D^tD)_{ij}$.
For each support $U$ of a row of $D$, the vector $F\mathbf1_U$
is integral. As in the three-position estimate, each entry of
$G\mathbf1_U$ is integral outside $U$ and half integral on $U$.
Its squared norm is therefore at least $b_U+|U|/4$, giving
```math
 \sum_{i<j\in U}N_{ij}\le 2\binom{|U|}2 .
```
Summing over the rows gives $\sum_{i<j}N_{ij}^2\le2\sum_{i<j}N_{ij}$.
But $\sum_{i<j}N_{ij}=156-D_2/2$ by the contact identity. Thus
```math
 \sum_{i<j}(2-N_{ij})^2\le D_2,\qquad
 \mathop{\mathrm{tr}}G^4\le3D_2+b/2+13/16 .
 \tag{13}
```
Now $D_2=V+2b-13\le2b$ and $b\le26$ by Cauchy–Schwarz.
A centered null vector would give eigenvalue $49/4$ of $G^2$.
The remaining twelve eigenvalues sum to $b-9$, whence
```math
 (49/4)^2+(b-9)^2/12\le 13b/2+13/16 .
```
This fails even at $b=26$ and the difference of the two sides
is decreasing up to that point. Hence the row quotient of
$E=(D;\mathbf1^t)$ from the
[centered kernel argument](fractional_rows.md#consequence-for-real-null-vectors)
must be finite cyclic.

## Binary labels on fourteen positions

Work now with fourteen nonintegral rows and a group of exponent
two. The cyclic case is treated in the
[order-two analysis](half_rows.md). We restrict the noncyclic case
to a specific block form.

The [binary pairing argument](fractional_rows.md#the-label-group-is-cyclic)
applies unchanged. In (1) the subtracted constant becomes fourteen.
Thus a nonzero binary word has weight at least eight, because for
$1\le k\le7$ one still has $(67/4-2k)k-14>0$. Each word has even
weight and any two words overlap evenly by self-orthogonality.
For dimension $r$ the total weight is $14\cdot2^{r-1}$, so $r\le3$.
At $r=3$ every nonzero word has weight eight. For $B=2F\bmod2$
the diagonal equation $4F^2+4F\equiv0\bmod4$ forces
```math
 \mathop{\mathrm{wt}}(B_i)\equiv 2B_{ii}\pmod4.
```
This would make $B$ alternating of rank three, impossible.

At $r=2$ the three nonzero weights sum to 28, so they are
$8,8,12$ or $8,10,10$. The three classes of equal nonzero labels
have sizes complementary to the three weights in fourteen, since
each nonzero binary character kills exactly one nonzero label.
For a weight-eight support $U$, $z=D\mathbf1_U$ is even and
```math
 \sum z_j(z_j-2)=8-\|h_U\|^2,\qquad h_U=G\mathbf1_U-\mathbf1 .
```
Each class size is even and $U$ is a union of classes. Thus
$h_U$ has half entries precisely on $U$, so $z$ has no entry four
or larger. In particular
```math
 \|h_U\|^2=8,\qquad \mathbf1^th_U=b_U-10 .
 \tag{14}
```

### The weights eight, eight and twelve

The diagonal of $B$ vanishes. Hence a row sees half entries in
$F$ on the two classes other than its own. Write $X,Y,Z$ for the
classes of sizes six, six and two. The minimum $d_i$ from the
squared norm of $G_i$ is two on $X,Y$ and three on $Z$. Write
$\alpha,\beta,\gamma$ for the sums of the excesses on $X,Y,Z$
respectively. Let $F(P,Q)$ denote the sum on a rectangular block.
On each class $P$,
```math
 F(P,P)\le \sum_{i\in P}\text{excess}_i.
```
Indeed an integral off-diagonal entry $a$ costs $a^2\ge a$ in the
row excess, while a diagonal entry costs $a(a+1)\ge a$, with equality
only when $a=0$. On $Z$ the reverse bound $F(Z,Z)\ge-2-\gamma$
holds using $a^2\ge-a$ and $a(a+1)\ge-1-a$, with diagonal equality
only at $a=-1$.

Take $U=X\cup Z$. Then $\sum h_U=8+\alpha+\gamma$. Outside $X$
the squared norm is at most $8-6/4$, and two entries there are
halves. Thus the sum outside $X$ is at most seven. Summing on $X$
gives
```math
 F(X,Z)\ge 4+\alpha+\gamma-F(X,X)\ge4+\gamma .
```
The same holds for $Y$. Yet $F(X,Z)+F(Y,Z)=6+\gamma-F(Z,Z)
\le8+2\gamma$. All inequalities are equalities, forcing trace
$-2$ on $F$, contrary to divisibility by seven.

### The weights eight, ten and ten

There are classes $X,Y,Z$ of sizes four, four and six. The
nondegenerate symmetric binary pairing is nonalternating. In a
binary plane of this type the unique nonzero isotropic label is
orthogonal only to itself among nonzero labels. The other two
are orthogonal to each other. Thus $Z$ is the isotropic class,
$F$ is integral on $ZZ,XY,YX$, and its other entries are halves.
Every $d_i\ge2$ by the row norms.

Put $U=X\cup Y$, $\alpha=b_U-16$, $\gamma=b_Z-12$.
From (14), $\sum h_U=6+\alpha$. Using the squared norm at most
six on $Z$ gives $\sum_Z h_U\le6$ and hence
$F(Z,U)\le12$. As above $F(Z,Z)\le\gamma$, forcing
$F(Z,U)=12$. Equality requires $F_{ZZ}$ hollow binary and all
entries of $F_{ZU}$ of magnitude $1/2$. In fact $h_U$ equals one
on $Z$ and is a half sign on $U$ by equality in the norm bound.
Thus $\alpha\le4$ and the row sums of $F_{UU}$ are zero or one.

The integers $g_i=G_{ii}$ on $U$ satisfy
$\sum_U g_i^2\le\alpha$ and $\sum_U g_i\equiv4\bmod7$ by the
trace. The latter sum is therefore four or $-3$. At $-3$ there
must be precisely three entries $-1$ and the rest zero, since
a sum of absolute values at most four with sum $-3$ is three.
Each of these three rows has diagonal $-3/2$, and the other three
half entries within its class contribute at most $3/2$ at minimum
cost. Since at most one unit of excess remains, at least two rows
have row sum zero in $F_{UU}$. This would imply $\alpha\le2$
by summing $h_U$ on $U$, a contradiction.

Thus four entries are one and four zero, $\alpha=4$ and all
off-diagonal entries have minimum magnitude. All sums on $F_{UU}$
are one. A row with $g_i=0$ has all three other entries of its class
positive, and a row with $g_i=1$ has precisely one negative.
On $Z$ the corresponding rows have two and one negative entries
respectively. For $i\in X,j\in Y$ the dot product $G_i^tG_j$ is
integral, supported on $Z$. Its fractional part is that of
$6/4-(n_i+n_j)/2$ for the two counts of negatives. Hence the
counts have opposite parity. Interchanging $X,Y$ if necessary,
we have the following necessary form.
```math
 F_{XX}=J/2-P,\qquad F_{YY}=J/2-I,\qquad F_{XY}=0,
```
where $P$ is a perfect matching. The rows of $F_{XZ},F_{YZ}$ have
one and two negative halves respectively. Every column across
the two blocks together has exactly two negative halves, since
its sum is two. Also $d_i=3$ on $X$ and $d_i=2$ on $Y$.

### A matching on the six positions

Put $W=F_{ZZ}$ and view it as a graph on $Z$ with $e$ edges and
degrees $w_z$. Call a negative half a mark. Write $p(x)$ for the
unique mark of $x\in X$ in $Z$, and $t_z$ for the number of such
marks at $z$. There are $2-t_z$ marks from $Y$ at $z$.
Set $N=D^tD$ and use subscripts such as $N_{xZ}$ for sums over
a class. Since $d_z=2+w_z$, direct multiplication in
$N=12I+2J-F^2-F$ gives
```math
\begin{aligned}
 N_{xz}&=1+(t_z-w_z)/2+[p(x)=z]-[p(Px)=z]+W_{p(x),z},\\
 N_{xY}&=6+t_{p(x)},\qquad N_{xZ}=8-e+w_{p(x)},\\
 N_{Xz}&=4+2t_z-2w_z+\sum_{v\sim z}t_v,\qquad
 N_{Yz}=8-2t_z-\sum_{v\sim z}t_v .
\end{aligned}
```
In particular $w_z\equiv t_z\bmod2$. Every row of $D$ selects zero
or two positions in $U$ by (14). Its counts on $X,Y,Z$ have equal
parity by the three binary words. Thus a row with one $X$ and
one $Y$ uses at least one $Z$, giving $N_{xZ}\ge N_{xY}$.
Summing the differences gives
```math
 0\le \sum_{x\in X}(N_{xZ}-N_{xY})
 = 8-\sum_z t_z^2-\sum_z(2-t_z)w_z\le0 .
```
For the last inequality use $\sum t_z=4$ and $w_z\ge1$ at $t_z=1$.
Equality forces $w_z=0$ at $t_z=0$ and $w_z=1$ at $t_z=1$.
Every row containing $X$ is either a pair in $X$ or a triple with
one position of each class. In particular $N_{Xz}\le N_{Yz}$.

If some $t_z=1$ then $N_{xZ}=N_{xY}$ at a corresponding $x$
gives $e=2$, so $w=t$ by the degree sum. A position with $t_z=2$
would then have a neighbour with positive $t_v$, contradicting
$N_{Xz}\le N_{Yz}$. If no $t_z=1$, the only two possible nonisolated
positions have even degrees and hence $e=0$, again contradicting
the same inequality at $t_z=2$. Thus $W$ is a matching on a set
$T$ of four vertices, with $p$ a bijection from $X$ to $T$.
Write $R=Z\setminus T$ for the two isolates.

### The incidences of the known rows

The surplus $N_{Yz}-N_{Xz}$ is zero on $T$ and four on $R$.
Thus there are precisely two rows meeting $Y,Z$ but avoiding $X$.
Both use $R$ and two positions in $Y$. Their $Y$ pairs are disjoint
since distinct rows of $D$ overlap in at most two positions.
The positions of $R$ occur together at least twice, and their
pair count is two minus their number of common marks in $Y$.
Thus they have no common mark, so every $y$ marks one isolate and
one endpoint of the matching. The marks from $Y$ to $T$ are also
bijective.

Call a row active if it meets $U$. The number of active rows
containing $z$ is $(N_{Xz}+N_{Yz})/2=6-w_z$. The total number of
rows containing $z$ is $12-w_z$. Thus each $z$ occurs in six
inactive rows. Also
```math
 \sum_{v\in Z\setminus\{z\}} N_{zv}
 =26-(Fd)_z-N_{Xz}-N_{Yz}
 =8+t_z-\sum_{v\sim z}w_v=8.
```
The two active rows using both isolates supply two of these
contacts at each isolate. Every nonempty inactive row has even
size, so every inactive row at an isolate must be a pair.
Each endpoint has eight contacts among its six inactive rows,
requiring precisely one row of size four and the others pairs.
Thus $T$ itself occurs once. The sixteen remaining nonempty
inactive rows are pairs.

There are $(112-b_U)/2=46$ active rows, of which
$\sum_{x\in X}N_{xY}=28$ are triples. Together the rows of $D$
therefore have counts
```math
 (m_0,m_2,m_3,m_4)=(22,32,28,3).
```

## What remains

For exactly thirteen fractional rows one must still exclude or
complete the case in which the centered incidence matrix $E$ has
full column rank over the rationals. Its finite cyclic row quotient
has order divisible by $q$, where $q\ge10$ and $3\nmid q$. If $q$
is even the binary word has weight eight or ten. The classes of
fractional row labels up to sign number at least four, and their
largest size is four or five. Four times the number of opposite
pairs, $M$, lies between 40 and 52. By (9) and (11) at least
35 rows of $D$ have size three and at most three have size greater
than three.

For fourteen fractional rows, write $`V=\|d-\mathbf1\|^2`$ as before.
The same row count gives only
```math
 2m_2=14+V+\sum_{j\ge4} j(j-3)m_j .
```
Indeed $\sum a_j=196-\sum d_i$ and
$\sum a_j(a_j-2)=168-\sum d_i(d_i-1)$.
The cyclicity and rank arguments for thirteen rows use the stronger
constant 39. At exponent two the noncyclic case reduces to
the stated block form with three classes of sizes four, four and six.
Its six-position graph consists of a matching on four positions
and two isolates. The supports have counts $(22,32,28,3)$ at
sizes $0,2,3,4$. One four-set consists of the matching endpoints
and each of the other two uses both isolates.
The [cyclic order-two restrictions](half_rows.md) are separate.
This argument leaves the feasibility of the block form and the
other fractional groups on fourteen positions open.
