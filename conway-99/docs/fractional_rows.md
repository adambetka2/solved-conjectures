# Thirteen fractional rows

This is a paper calculation outside the Lean verification record.
Use the [normalization of 86 columns](seidel_completion.md#exactly-one-test-column-at-86)
and the [rational completion](outer_triangles.md#a-rational-completion).
For the unrestricted [Conway problem](../lean/Conway99/MathlibStatement.lean)
the question is whether every such partial family already has an
integral completion. The [87-column argument](extension_87.md) suffices
if any one of the remaining thirteen rows is integral. Here we retain
the squared remainder in the cut bound and constrain the denominators
in the case that all thirteen are fractional.

**Claim on paper.** If the rational completion has thirteen nonintegral
rows then its least common denominator exceeds six and the label group is cyclic.

## Cuts and pairs

Use the [block identities](extension_87.md#block-identities) with
$F$ of order thirteen. In particular
```math
 G=F+I/2,\quad d=F\mathbf1,\quad
 D^tD=(49/4)I+2J-G^2,\quad DF=2J-(C+I)D .
```
The entries of $d$ are nonnegative integers,
$D^t\mathbf1=14\mathbf1-d$ and $`\|G_i\|^2=d_i+1/4`$.
Let $v_i$ be the row labels of $F$ modulo integers and $H$ the finite
abelian group they generate. Every label is nonzero. Their sum and the
sum on each row of $D$ vanish. Write $a=D\mathbf1$. Then
```math
 L=\sum_j a_j(a_j-2)=130-\sum_i d_i(d_i-1).
 \tag{1}
```
In particular no $a_j$ is one. For a set $U$ of $k$ indices put
$z=D\mathbf1_U$, $h_U=G\mathbf1_U-\mathbf1$ and
$`\sigma_U=\#\{j:z_j=1\}`$. Expansion gives
```math
 \sum_j z_j(z_j-2)=(2k-67/4)k+13-\|h_U\|^2 .
 \tag{2}
```
Thus the magnitude of the negative of the right side is a lower
bound for $\sigma_U$ whenever that side is negative. In particular
every nonzero word annihilated by $D$ over a field has weight at
least eight, since a singleton contact is impossible.

For $i\ne j$ set $N_{ij}=(D^tD)_{ij}$. Then
```math
 N_{ij}\le 3,\qquad v_i+v_j=0\ \Longrightarrow\ N_{ij}\le2 .
 \tag{3}
```
Indeed $G_i+G_j$ has sum $d_i+d_j+1$ and squared norm
$d_i+d_j+9/2-2N_{ij}$. Each coordinate $t$ satisfies
$t^2-t\ge-1/4$. For opposite labels all coordinates except $i,j$
are integers, giving the second inequality.

Let $p_i$ count rows of $D$ of size two containing $i$, and $m_r$
the number of rows of size $r$. Then
```math
 p_i\ge4+(F(d-2\mathbf1))_i,\qquad
 2m_2=39+\|d-\mathbf1\|^2+\sum_{r\ge4}r(r-3)m_r .
 \tag{4}
```
For the first inequality subtract $\sum_{j\ne i}N_{ij}=24-(Fd)_i$
from twice the number $14-d_i$ of contacts at $i$. For the second,
subtract (1) from $\sum a_j=182-\sum d_i$.

## The label group is cyclic

For a prime $p$ identify $H[p]$ with a code $W_p$ over $\mathbb F_p$,
using $v\mapsto pv\bmod p$ on rational representatives of elements
killed by $p$. This space is self-orthogonal. Indeed $v,w$ can be
represented by $Fa,Fb$ with $a,b$ integral. Then
```math
 p^2a^tF^2 b\equiv-p^2a^tFb\equiv0\pmod p .
```
Each word is killed by $D$ and has sum zero. Symmetry gives a
nondegenerate symmetric pairing on $H$,
$\langle Fa,Fb\rangle=a^t F b\bmod1$.
This is well defined since changing $Fa$ by an integral vector
changes the value by an integer, and similarly for $Fb$. Pairing
against all the $v_i$ reads the coordinates. Thus $W_p$ is also the
space of evaluations on the labels of homomorphisms $H\to\mathbb F_p$.
In particular its dimension is the number of cyclic factors in the
$p$-primary subgroup.

For odd $p$ every nonzero word has weight at least ten. Suppose its
support $U$ has size eight or nine. Partition $U$ by equality of the
nonzero coefficients up to sign. Any row meeting a union of classes
exactly once has at least three contacts with $U$, hence costs at
least three in (2) for $U$. A union of two through four positions
would therefore cost at least $3\cdot25/2$, exceeding even the
nine-position budget $97/4$. Thus at most one position lies outside
a dominant class.

With one exceptional position $i$, scale the other coefficients to
signs. If no triple of contacts with $U$ uses $i$, then
$8(14-d_i)\le97/4$, so $d_i\ge11$. This contradicts (2), since
$`\|h_U\|^2\ge(d_i+|U|/2-13)^2/13>1/4`$ and the budget is at most
seven for eight positions and strictly less than 24 for nine.
Hence the exceptional coefficient is $\pm2$. Self-orthogonality
then requires $p\mid |U|+3$. At weight nine this forces $p=3$,
when $\pm2$ belongs to the unit class. At weight eight the budget
seven and $14-d_i\ge3$ already exclude the singleton. For this
last inequality use $d_i(d_i-1)\le130$.

With one class, self-orthogonality leaves only $p=3$ and weight
nine. Use the lift $x$ with entries $0,\pm1$ and choose its sign
so $S=\mathbf1^t x\ge3$. Then the left side in (2) is at least
$`\|Dx\|_1`$, since each entry of $Dx$ is a multiple of three. It is
therefore at least $42-b_U$ for $`b_U=\sum_{i\in U}d_i`$. But the right
side is at most $97/4-(b_U-17/2)^2/13$, giving
$42\le97/4+17/2+13/4=36$, impossible. In particular every nonzero
ternary word has weight twelve.

If $\dim W_p\ge2$ for odd $p$, each class of labels up to sign
has size at most three. Some nonzero homomorphism vanishes on that
class and gives a nonzero word of $W_p$. At most two positions have
order two, since two independent words have a union of size at least
$10(p+1)/p>10$ by counting weights on their $p+1$ projective lines.
By (3) a sign class of size $k\le3$ supplies at most
$2\lfloor k^2/4\rfloor\le4k/3$ pair rows. This also holds for
order-two labels since then $k\le2$. Thus $m_2<20$, contrary to (4).

### The binary subspace

Three independent binary words would require
$7\cdot8\le4\cdot13$ by counting the total weight on their span.
Suppose there are two independent words. The three nonzero weights
are even and sum to at most 26. Their sum is divisible by four by
self-orthogonality, so all are eight. The partition by the image
of the label in $H/2H$ has three classes $U,V,W$ of four for the
three nonzero images and one exceptional index $e$ with zero image.

The two cyclic factors of the 2-primary subgroup cannot consist of
one of order two and one of higher order. In fact for each order-two
element $Fa\bmod1$ the word $2Fa$ has weight eight. Hence
$4a^t F^2 a=0\bmod4$, giving $2a^t F a=0\bmod2$. The pairing restricted
to $H[2]$ is therefore alternating after scaling by two and reducing
modulo two. Its radical is $H[2]\cap 2H$, since all binary characters
annihilate precisely $2H$. An alternating bilinear form on a plane
has rank zero or two. In the mixed case the radical would have
dimension one.

If both factors have order at least four, none of the twelve labels
in $U,V,W$ has order two. If both factors have order two, the
exceptional label $v_e\in2H$ has odd order greater than one. There
is then an odd prime dividing $|H|$, so at most three positions can
have order two by the odd weight bound. In either case all labels
of order two in the same class coincide. Indeed in the latter case
their image in $H/2H$ determines them.

Pairs lie inside one of the three classes. Within a class the number
of unordered opposite pairs is at most four, with equality only
for two copies each of $v,-v$. To check this, at most three positions
can have order two. With three such positions they give three pairs,
and with one or two the total is at most two. Without order-two
positions the assertion follows by splitting the four positions
into sign classes. If there are precisely three opposite pairs the
class is either three copies of $v$ and one of $-v$, or three
order-two positions and a fourth label.

Not all three classes attain four, since the total label is zero
and $v_e\ne0$. Thus $m_2\le22$. In a row of $D$ the three class
counts have equal parity. Each two classes give an eight-position
binary word. Their combined row count is even and at most two by
the budget seven in (2). Thus a nonempty row selects either a pair
inside one class or one position from each, with $e$ optional.
By (4),
```math
 \|d-\mathbf1\|^2+4m_4\le5.
```
In particular $d_e\le3$ and $m_4\le1$. Let $Q_U,Q_V,Q_W$ count
the selections of a pair in each class, including those with $e$.
Then
```math
 Q_U+Q_V+Q_W=m_2+14-d_e-m_4\ge30 .
```
Each $Q_U$ exceeds eight. Indeed $2Q_U=56-b_U-c$, where
$b_U=\sum_{i\in U}d_i$ and $c$ counts rows meeting all three classes.
If $Q_U\le8$ then
```math
 Q_U+Q_V+Q_W\le24+(2b_U-b_V-b_W)/2
 \le24+\sqrt{6\cdot5}<30 .
```
Consequently each class has two labels summing to $-v_e$, since
(3) allows at most eight pair rows there without $e$.

There must be at least ten unordered opposite pairs in total.
If some class has only two then the other two have four each.
The class with two opposite pairs must have sum $-v_e$. By complementation the number of such pairs is exactly two.
Thus $Q_U\le2\cdot2+3\cdot2=10$ for that class by (3). Also
$m_2=20$, so $m_4=0$ and $`\|d-\mathbf1\|^2\le1`$. In particular
$d_e\le2$ and $2b_U-b_V-b_W\le2$. Thus the total of the three
$Q$'s is at least 32 and at most 31. This excludes the case of two
opposite pairs.

Every class now has three or four opposite pairs. If both cyclic
factors have order at least four, each class has a single label
up to sign, say $v$. The pair summing to $-v_e$ must give
$2v=\pm v_e$. But doubling induces an isomorphism
$H/2H\to 2H/4H$ in this case. The three distinct images cannot all
map to the image of $v_e$.

Otherwise $v_e$ has odd order. Take a nonzero character to
$\mathbb F_p$ for an odd prime dividing $|H|$. In every class with
a single label up to sign, the odd character takes values
$\pm\chi(v_e)/2$ by the pair summing to $-v_e$. In a class with
three order-two positions the remaining position has value
$-\chi(v_e)$. There is at most one such class. Hence $\chi(v_e)\ne0$.
Scale it to two. The word then has squared norm either
$12+4=16$ or $8+4+4=16$, impossible modulo $p$.
This proves cyclicity.

## The small denominators

Let $q=|H|$, the least common denominator of $F$. For a generator $v$
write $v_i=x_i v$. The nondegenerate pairing gives
```math
 F=K+\alpha xx^t,\quad K\text{ integral},\quad
 \mathop{\mathrm{den}}(\alpha)=q,\quad
 q\mid \mathbf1^t x,\quad q\mid x^t x .
```
For the last assertion expand $F^2+F$ and use that the entries
of $x$ together generate the unit ideal modulo $q$.
Also $Dx\equiv0\bmod q$. If $q$ is even and some $x_i$ is odd then
$(x^tx)\alpha$ is odd, by reducing the diagonal identity
```math
 2x_i(Kx)_i+x_i^2(1+(x^tx)\alpha)\equiv0\pmod q
```
modulo two. The values $q=2,3$ are impossible since a full-support
binary or ternary word violates the weight restrictions.

### Denominator four

Choose entries $\pm1$ on the odd positions $U$ and two on the
other $k$ positions, so $x^tx=13+3k$. The binary weight bound
gives $k\le5$. Since $13+3k$ must be four times an odd integer,
$k=5$. Let $u$ equal $x$ on $U$ and zero elsewhere. Its sum
is two modulo four, so take it to be two or six after changing
the overall sign. Write $\alpha=\delta/4$ with $\delta=\pm1$.

The entries of $D\mathbf1_U$ are zero or two by the binary condition
and (2). Hence $`\|h_U\|^2=7`$. The vector $h_U$ is integral, since
$F\mathbf1_U$ is half integral precisely on $U$. On each row of
$G$ in $U$ there are eight odd quarters and five half integers.
Thus $d_i\ge2$ there. Consequently $\mathbf1^th_U\ge16+4-13=7$,
forcing $d_i=2$ on $U$ and every entry of $h_U$ zero or one.

The squared norm of such a row is $9/4$, exactly $1/2$ above the
minimum $8/16+5/4$. Thus exactly one quarter entry changes magnitude
from $1/4$ to $3/4$. By symmetry the block on $U$ is
```math
 G_{UU}=\delta(uu^t/4-I/2+P),
```
where $u$ is restricted to $U$ and $P$ is a symmetric signed
permutation matrix with diagonal changes $+1$ and off-diagonal
changes $-u_i u_j$. On this block the row sum is one or two.
If the sum of $u$ is six, a positive position requires $\delta=1$
and the negative position requires $\delta=-1$. If it is two,
a negative position requires $\delta=-1$ and row sum $-1$ in $P$.
Now the positive positions also require row sum $-1$ in $P$.
This pairs positions of the same sign, impossible with five positive
and three negative positions.

### Denominator five

Lift a generator of $W_5$ to $x$ with entries $\pm1,\pm2$, putting
the smaller class $B$ at the double positions. Then $|B|=4$
by $x^tx=0\bmod5$, and $x^tx=25$ over the integers. Symmetry gives
```math
 F=K+\delta xx^t/5,\qquad \delta\in\{1,-1,2,-2\},
```
where $K$ is integral. Row norms imply
```math
 \begin{array}{c|cc}
  & i\notin B & i\in B\\ \hline
 |\delta|=1 & d_i\ge1 & d_i\ge2\\
 |\delta|=2 & d_i\ge2 & d_i\ge1
 \end{array}
 \tag{5}
```
Indeed the off-diagonal squares alone sum to at least $24/25,39/25$
in the first case and $36/25,21/25$ in the second.

For any integral lift $y$ of a word of $W_5$ with sum $s$,
```math
 (49/4)\|y\|^2+2s^2=\|Dy\|^2+\|Gy\|^2
 \ge(145/2)|s|-325/4 .
 \tag{6}
```
Use $t^2\ge5|t|$ on $Dy$, $t^2\ge5|t|-25/4$ on $Gy$, and add
their entry sums. Choose the sign of $x$ so its sum is positive.
It is an odd multiple of five at most seventeen, and (6) excludes
fifteen. Write $x=u+2w$, with $w$ supported on $B$ and $u$ on its
complement, and put $T=\mathbf1^t w$. The lift $y=2u-w$ has squared
norm forty and sum $10-5T$. Since $|5-2T|\le9$, we have $T\ge-2$.
Equation (6) excludes $T=-2$, leaving $T=0,2,4$.

Set $`t=\|h_B\|^2`$. By (2), $t$ is an integer and $\sigma_B\ge22+t$.
In all three cases $t\ge1$. At $T=0$ the entries of $h_B$ on $B$
are half integers. Otherwise its entries off $B$ are nonintegral.
For a row of $D$ write $a$ for its size, $l$ for its number of contacts
with $B$, $r,s$ for its sums against $u,w$, and $k=(r+2s)/5$.

**Case $`T=0`$.** We have
```math
 a(a-2)\ge 3[l=1]+5k-2[\text{both positive doubles selected}] .
```
For $a\ge4$ use $5k\le2a$ and, at $l=1$, $5k\le a+1$.
For a triple with $k>0$ the two positive doubles are necessary.
For a pair $k=0$ and $l\ne1$. The last indicator sums to at most
three by (3). Hence (1) gives
```math
 130\ge 69+70-6+\sum_i d_i(d_i-1-x_i).
```
The sum is at least three by (5), using seven positive and two negative
units, and two doubles of each sign. This is impossible.

**Case $`T=2`$.** Since $r+2s=5k$,
```math
 r^2+s^2\ge 5[l=1]+5k.
```
Indeed $r^2+s^2\ge5k^2$ by projection, and for $l=1$ we have
$s=\pm1$, giving the extra five at $k=0,1$. Summing gives
```math
 637/4+2(1^2+2^2)-\|Gu\|^2-\|Gw\|^2
 \ge 5\sigma_B+70-d^t x .
```
But $d^t x=\mathbf1^t(Gu+2Gw)-5/2$, so
$`d^t x-\|Gu\|^2-\|Gw\|^2\le65/4-5/2=55/4`$.
This contradicts $\sigma_B\ge23$.

**Case $`T=4`$.** All doubles are positive. Since $Dy$ is divisible
by five and is odd at each singleton contact with $B$,
$`25\sigma_B\le\|Dy\|^2\le690`$ by (6). Thus $1\le t\le5$.
No pair row meets $B$, and a triple cannot lie entirely inside $B$.
It follows that
```math
 L\ge3\sigma_B+\tfrac32(56-b_B-\sigma_B),
 \qquad b_B=\sum_{i\in B} d_i.
```
Write $b_U$ for the sum on the units and $f=b_U-b_B/2$.
Consequently (1) gives
```math
 \|d-\mathbf1\|^2\le26-3t/2-f.
```
Since $p_i=0$ on $B$, summing (4) there and using
$F\mathbf1_B=h_B+\mathbf1-\mathbf1_B/2$ gives
```math
 0\ge f+5+\langle h_B,d-\mathbf1\rangle
 \ge f+5-\sqrt{t(26-3t/2-f)}.
```
For $f\ge4$ this is impossible, since $t(22-3t/2)\le145/2<81$.

For $|\delta|=2$, (5) gives $b_U\ge18$, while (1) implies
$b_B\le25$ by convexity. For $|\delta|=1$ write $d_i=1+c_i$ on
units and $d_i=2+c_i$ on doubles. Put $R=\sum_{i\notin B}c_i$,
$V=\sum_{i\in B}c_i$. Then $c_i\ge0$ and
```math
 2R+5V/2\le\sum_i c_i^2+R+3V/2\le17-3t/2 .
```
In this case $t\ge2$ because $h_B$ has nine entries of magnitude
at least $2/5$ off $B$. The required $f<4$ gives $V\ge3+2R$.
Thus $R=0$ and $3\le V\le5$. Yet $d^t y=-14-V$ must be divisible
by five by $D^t\mathbf1=14\mathbf1-d$. This finishes the exclusion.


### Denominator six

There is one position $e$ with label three by the ternary weight
restriction. Choose $x_e=3$ and lift the remaining entries to
units $\pm1$ and doubles $\pm2$. If $k$ is the number of doubles,
then $x^t x=21+3k$ is six times an odd integer. The binary weight
$13-k$ is at least eight, so $k=3$. Write $U,B$ for the unit and
double positions, and $x=u+2w+3e$, identifying $e$ with its indicator.
The signed indicators $u,w$ have disjoint supports $U,B$.

For an integral vector $y$ with $Dy$ divisible by $l$, the argument
of (6) gives
```math
 (49/4)\|y\|^2+2s^2\ge(29l/2)|s|-13l^2/4,\qquad s=\mathbf1^ty .
 \tag{7}
```
Apply (7) to $u-w$ with $l=3$. Its sum is even and divisible by
three. The inequality fails at six and twelve, so the sum vanishes.
Choose the overall sign on the units and doubles so their common
sign sum $T$ is positive, keeping the representative three at $e$.
If $T=3$ the sum of $x$ is twelve, violating (7) with $l=6$ and
$`\|x\|^2=30`$. Thus $T=1$, and $x$ has five positive units, four
negative units, two positive doubles and one negative double.

Write $\alpha=\delta/6$ with $\delta=\pm1$. All $d_i$ on $U$ are
at least one, since the minimum squared row norm of $G$ is
$8/36+3/9+1/4+1/9=11/12$. At $e$ the nine half entries give
$d_e\ge2$. On $B$ we also have $d_i\ge2$. Indeed equality to one
would require the minimum squared norm $9/9+2/9+1/36=5/4$.
Every entry must then be its unique minimum lift. In that block row
the matrix would be
```math
 G_{BU}=\delta wu^t/3,\qquad
 G_{BB}=-\delta ww^t/3+\delta I/2,\qquad G_{Be}=0
```
on the selected row, giving row sum $\delta/2$ instead of $3/2$.

Put $r=\mathbf1^t Dx/6$, so $d^t x=84-6r$.
A positive row of $Dx$ has sum six or twelve, since the total
positive mass is twelve. A sum of twelve requires all eight
positive positions, hence excludes every other positive row by
the overlap bound of two. In that case $r\le2$.

At most two positive rows omit $e$. A row using one positive double
needs at least four positive units, so only one such row is possible.
Rows using both positive doubles need at least two positive units,
with disjoint unit sets since any two rows of $D$ share at most two
indices. Two such rows preclude a row using one positive double,
since that row would need to omit at least one unit from each of
the two disjoint sets. At most six positive rows use $e$ and a
positive double by (3). A positive row using $e$ and neither positive
double needs three positive units. There are at most two such rows,
since three triples of five positions with pairwise intersection
at most one would have union of size at least six. This gives
$r\le10$, including the possibility of a row of sum twelve.

The total number of contacts with $B$ on rows of size at least three
is at least $34-b_B$ by (3), since at most four pair rows lie in $B$.
For any row of size $a\ge3$ meeting $B$ in $l$ positions,
$a(a-2)\ge3l$. Indeed a triple meets $B$ at most once and a
four-set cannot contain all three doubles by reduction modulo six.
A positive row omitting $e$ costs at least two extra, since it
has size at least four. A positive row containing $e$ and no
double costs at least eight extra. If $r>8$, there are at least
$r-8$ omitting $e$ and at least $r-8$ containing $e$ without a positive
double. For the second assertion, at most six positive
rows use $e$ and a positive double. A positive row using $e$ and
only the negative double costs at least eight extra as well,
since it requires five positive units. Thus (1) gives
```math
 \sum_{i\in U}d_i(d_i-1)+d_e(d_e-1)+\sum_{i\in B}(d_i-2)^2
 \le 40-10\max(0,r-8).
 \tag{8}
```

Let $j$ count negative unit positions with $d_i\ge2$. The baseline
values one on $U$ and two elsewhere give $d^tx=11$. For nonnegative
integral increments $c$ use
```math
 c\le c(c+1)/2,\qquad 2c\le c^2/2+2,\qquad
 3c\le ((c+2)(c+1)-2)/2+1.
```
Apply these to positive units, positive doubles and $e$, respectively.
Each of the $j$ exceptional negative units decreases the sum by at
least one and costs at least two in (8). Thus
```math
 84-6r\le35-5\max(0,r-8)-2j .
 \tag{9}
```
For $r\le8$ this is impossible. At $r=9$ or $10$ it forces $j=0$.

Finally each negative unit with $d_i=1$ forces $\delta=-1$ and
$(Gx)_i=-1/2$. Indeed the nearest lifts of the entries
on $U$ and $B$ are the corresponding row of
$\delta uu^t/6-\delta I/2$ and $\delta uw^t/3$, respectively.
The entry at $e$ is a half sign. To raise the minimum squared norm
$11/12$ to $5/4$ requires changing either the diagonal or one double
entry by one. The starting sum on a negative unit is $-\delta$
plus the half sign. To attain $3/2$ we need $\delta=-1$, the
half sign $-1/2$, and a change of $+1$ at a negative double.
Taking the dot product with $x$ gives $-1/2$.

By expanding $F^2+F$ at one unit column and its diagonal,
$2Gx\equiv5\delta x\bmod6$. Thus for $\delta=-1$ every positive
unit has $(Gx)_i\equiv1/2\bmod3$. It follows that
```math
 \|Gx-2\mathbf1\|^2\ge4(5/2)^2+5(3/2)^2=145/4 .
```
But since $`\|Dx\|^2\ge36r`$ and $\mathbf1^tGx=87-6r$,
```math
 \|Gx-2\mathbf1\|^2\le879/2-36r-4(87-6r)+52
 =287/2-12r\le71/2 ,
```
a contradiction.

## A three-part cut

Let $U,V$ be disjoint unions of sign classes of the labels with
$|U|=2$, $|V|=3$. Some row of $D$ selects exactly one position
in each of $U,V$ and their common complement.

Suppose otherwise. A singleton contact with either set requires
a row of size at least three, and simultaneous singleton contacts
require size at least four. Thus
```math
 L\ge3(\sigma_U+\sigma_V) .
```
We have $3\sigma_U+\sum_{i\in U}d_i(d_i-1)\ge58$, since
$\sigma_U\ge22-b_U$ by (3). Equality requires both degrees two
and $N_{ij}=3$ for the pair $`U=\{i,j\}`$.

Also $3\sigma_V+\sum_{i\in V}d_i(d_i-1)\ge72$. Indeed for
$b=b_V$ the lower bound (2) gives
```math
 351/4-7b+3(b+3/2)^2/13+\sum_{i\in V}d_i^2 .
```
At $b\le5$ use $\sum d_i^2\ge3b-6$, giving at least $143/2$
by minimization at five. At $b\ge7$ use $\sum d_i^2\ge5b-18$,
giving more than 72 by minimization at seven. Equality to 72
cannot hold at $b=5$ since
$\sigma_V\ge23$ and $\sum d_i(d_i-1)\ge4$. For $b\le4$ the bound
exceeds 72. At $b=6$ use $\sigma_V\ge22$ and $\sum d_i^2\ge12$,
with equality in the resulting bound only for all three degrees two.

Thus equality holds throughout by (1). All nonempty rows have size
two or three, and every triple has exactly one singleton contact
among the two sets. The three rows containing the pair $`\{i,j\}`$
are triples completed by positions in $V$, since $N_{ij}=3$ excludes
opposite labels by (3). For any triple of labels summing to zero,
the sum of the three pair counts $N$ is at most six. Indeed the
sum of the corresponding rows of $G$ is integral outside the triple
and has three half entries inside, so the proof of (3) applies.
Thus no third position can occur twice with $`\{i,j\}`$, since that
would give $3+2+2>6$. All three labels on $V$ therefore coincide
with $v=-v_i-v_j$.

The total of 36 contacts with $V$, including 22 singletons, requires
seven rows with two contacts there. None can be a triple, since the
third position would have to belong to $U$ with label $-2v$.
The other position of $U$ would then have label $v$, contrary to
the class partition. But three pairs in $V$ allow at most six
pair rows by (3). This proves the assertion.

If a binary word of $W_2$ has support of size eight, the five remaining
positions are a union of sign classes. They cannot split into two
and three by this assertion since the binary support has no
singleton contact. Thus at least four of the five labels coincide
up to sign.

## The centered incidence kernel

For every odd prime $p$, including primes away from $q$, the
kernel of the matrix
```math
 E=\begin{pmatrix}D\\ \mathbf1^t\end{pmatrix}
```
over $\mathbb F_p$ has minimum nonzero weight at least ten and
dimension at most one. The same holds over the rationals.

Indeed the small-support argument above applies up to the use of
self-orthogonality. At weight eight the entries are necessarily all
signs after scaling. With $z=D\mathbf1_U$, (2) gives
```math
 \#\{j:z_j=2\}
 \ge(112-b_U-7+\|h_U\|^2)/2
 \ge(112-7-9-13/4)/2>46 .
```
Here a contact of size at least three costs at least its size in
(2). The bound alone gives at least 47 pair contacts, regardless
of triples. They can use at most sixteen opposite pairs of signs.
At least fifteen pairs must therefore be used three times, by (3).
None of these can be a pair of opposite fractional labels by (3),
so all 45 rows have size at least three in $D$. This costs at least
135 in (1), a contradiction.

At weight nine with all entries signs the preceding sum argument
still works. In fact the sum of an odd number of signs must have
magnitude at least three if it vanishes modulo an odd prime. Over
the rationals it cannot vanish. With an exceptional entry of
magnitude two the prime is at least five, and the lift $x$ has
even sum $S$. A nonzero sum has magnitude at least five.
Each nonzero entry of $Dx$ has magnitude at least five, so requires
$z_j\ge4$ and has magnitude at most $z_j+1\le z_j(z_j-2)$.
Consequently
```math
 70\le 2b_U+97/4-(b_U-17/2)^2/13\le217/4,
```
impossible. Thus $S=0$. The unit positions split three against
five. At most fifteen opposite pairs can supply rows of size
two on $U$. But (2) requires at least
```math
 (126-b_U-97/4+(b_U-17/2)^2/13)/2\ge45
```
such rows. Again all fifteen pairs must occur three times,
contradicting (1).

In dimension at least two take as labels the coordinate evaluation
functionals on this kernel. Every class up to sign has size at most
three by the weight bound, and the zero class has size at most two
since some nonzero word vanishes at one further position. Each
pair row uses opposite evaluations. Exactly the capacity argument
for $W_p$ now contradicts (4).

If this kernel over the rationals is a line with primitive integer
generator $y$, every odd prime power $p^a$ dividing $q$ therefore
satisfies
```math
 x\equiv c y\pmod{p^a},\qquad p^a\mid y^t y
```
for some unit $c$ modulo $p^a$. Indeed a nonzero entry of $y$
modulo $p$ allows choosing $c$ so $x-cy$ vanishes there modulo
$p^a$. If any coordinate is nonzero modulo $p^a$, divide by the
common power of $p$ and reduce modulo $p$ to contradict the
one-dimensional kernel. The coefficient is a unit since $x$ is
primitive modulo $p$, so the second conclusion follows from
$q\mid x^t x$.

### Binary rank

The binary kernel of $E$ has dimension at most one as well.
First no order-two label can occur four times. If $q$ has an odd
prime factor this follows from the minimum weight ten. Otherwise
$q$ is a power of two at least eight. Four even positions force
binary weight eight for $x$ by even parity. In $x^t x$ the eight
odd squares sum to zero modulo eight, so the remaining even
position must also be divisible by four. Thus all five positions
outside the binary support are zero modulo four. On the support
use signs lifting the odd residues modulo four. Each row of $D$
meets it in zero or two positions, so these signs cancel over
the integers. The resulting signed vector lies in the rational
kernel of $D$. It has equally many signs of each kind, since
there are at least 47 pair contacts by the preceding argument
and each unordered pair supplies at most three. This contradicts
the rational bound.

Dimension three is impossible by the same weight count as before.
In dimension two the nonzero weights are either $8,8,8$ or $8,8,10$.
The coordinate classes are determined by the two binary evaluations.
When $q$ is even, $x\bmod2$ belongs to this plane. Its weight is ten
if $q\equiv2\bmod4$, and eight or twelve if $4\mid q$, since
$(x^tx)/q$ is odd.

For $8,8,8$ we again have three classes of four and one exceptional
position $e$. The earlier argument through the bounds on $Q_U$
applies verbatim. It used the binary evaluations to force the row
types, and the fractional labels for the pair capacities. Therefore
each class contains at least three opposite pairs and two labels
summing to $-v_e$. If $q$ is odd then every class is a single sign
class with $2v=\pm v_e$. All twelve labels therefore coincide up to
sign. The word of squared norm sixteen gives the same contradiction
as before. If $q$ is even then $4\mid q$ and two classes are odd
and one even. The even class cannot contain three order-two labels
and another label. Indeed the complement of the support of $x\bmod2$
consists of this class together with $e$, and must contain four
equal labels up to sign by the three-part cut. This would require
four order-two labels. So all three classes are single sign classes
and satisfy $2v=\pm v_e$. This is impossible modulo four because
both odd and even classes occur.

For $8,8,10$ denote the classes by $A,B,C$ of sizes three, five,
five. The two supports of size eight are $A\cup B,A\cup C$.
Each row has counts of the same parity in $A,B,C$, and each
eight-position support has row count zero or two. Thus the
possible nonempty rows are a pair within a class, a triple across
the three classes, or a quadruple with two each in $B,C$.
No index of $A$ has order-two label. Indeed when $4\mid q$, $A$
belongs to the support of $x\bmod2$ and the order-two label is
even. When $q\equiv2\bmod4$, $A$ is disjoint from that support
and the order-two label is odd.

Write $P_A,P_B,P_C$ for the three counts of pair rows. By (3)
we have $P_A\le4$ and $P_B,P_C\le12$. In each five, seven or more
unordered opposite pairs are impossible. A single sign class offers
at most six, while a proper partition with at most three order-two
positions offers at most four, by splitting off the largest class.

In fact $P_B,P_C\ge9$. If $P_B\le8$ then (4) gives
$V+4m_4\le1+2P_A$ for $`V=\|d-\mathbf1\|^2`$. Subtracting the contact
counts on $A$ from those on $B$ gives
```math
 2m_4=28+b_A-b_B+2(P_A-P_B)
 \ge10+2P_A-\sqrt{8V}.
```
Together these require $V-2\sqrt{8V}+19+2P_A\le0$, impossible.
The other five positions obey the same bound. Thus both fives
have labels in one sign class each, split three and two.

Fix $i\in A$. All triples using $i$ use a single choice of signs
in $B,C$. Changing just one sign would give an order-two label
there, and changing both would give one at $i$. Thus at most three
positions in each of $B,C$ are available. Let $t$ count these
triples. Sum the upper bound six on the three pair counts over
them. Each pair count is at least its multiplicity in these triples.
Cauchy–Schwarz on the three kinds of pairs gives
```math
 6t\ge t^2/3+t^2/3+t^2/9 .
```
Thus $t\le7$, giving at most 21 triples altogether. But (4)
gives $V\le17$ and hence $b_A\le3+\sqrt{51}<11$. Consequently
$m_3=42-b_A-2P_A\ge24$, a contradiction.

### Consequence for real null vectors

It follows that the quotient of $\mathbb Z^{13}$ by the integral
row span of $E$ is cyclic, finite or infinite, by Smith normal
form. If its rational kernel is a line with primitive integral
generator $y$, the preceding prime-power argument now applies
to every prime. In particular $x\equiv c y\bmod q$ for a unit $c$,
and $q\mid y^ty$. All thirteen entries of $y$ must be nonzero.
The kernel line is $F$-invariant by the block equations, so
$2Gy=\varepsilon7y$ for a sign $\varepsilon$. Thus the fractional
block has the form
```math
 F=K+\beta yy^t,\qquad K\text{ integral},\qquad
 n\beta\equiv\varepsilon7\bmod q,\qquad n=y^t y,
```
where $\beta$ has denominator $q$. The congruence follows by
expanding $F^2+F$ and using primitivity of $y$.

Reversing the eigenvalue on this line replaces $\beta$ by
$\beta-\varepsilon7/n$. Let $q'$ be this new denominator.
At every prime other than seven the two denominators $q,q'$
are coprime. Indeed any such prime dividing $q$ divides $n$ to
the same multiplicity by the congruence, and cancels in $q'$.
Since both denominators divide $n$ and their difference in
coefficients is $\varepsilon7/n$, one has
$\mathop{\mathrm{lcm}}(q,q')=n$ away from seven.

If neither choice gives an integral row, then $n\ge72$. Indeed
both denominators exceed six by the preceding exclusions. If seven
divides either denominator, its congruence forces $49\mid n$, and
$n$ is even since $\mathbf1^ty=0$. Otherwise the two denominators
are coprime integers at least eight, so their product is at least
$8\cdot9$ and divides $n$.

The outstanding cases are a rationally full-column-rank matrix
$E$ with finite cyclic quotient of order divisible by $q\ge7$,
and a primitive centered null vector of full support and squared
norm at least 72 when neither reversal supplies an integral row.
The arguments here do not exclude those cases.
