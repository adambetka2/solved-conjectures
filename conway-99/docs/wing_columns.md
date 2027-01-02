# Wing columns with three exterior positions

This paper construction gives **36 columns** with the ordinary degree
and common-neighbour conditions. It starts with the supports of the
[27 triangle columns](outer_triangles.md#a-partial-family-of-33-words)
and changes the two signing rules at infinity in $A,B$. This change is necessary for the
example, since the [original 27](sign_design.md) have extension maximum
33. The new family has an obstruction of its own. It cannot reach the
[76-column criterion](column_weights.md#an-equivalent-construction-on-76-columns).
Already the new 27 have extension maximum at most 59 and the new
33 have extension maximum at most 41. The unrestricted existence
question remains open. These arguments are outside Lean.

For a prescribed position $i$ let $v_i$ be the binary column of its
14 contacts. It is zero at $i$. We require contact symmetry at
prescribed positions and
```math
 v_i^tv_j=2-(v_i)_j\quad(i\ne j).
 \tag{1}
```
This gives inner product 49 between any two distinct columns
$\mathbf1-e_i-2v_i$ and squared length 98.

## Changing the signs at infinity

Use the triangle, wings $A,B,C$, axes $`\{\infty\}\cup\mathbb F_5`$
and the two copies of each of the six lines in the
[incidence table](outer_triangles.md#a-partial-family-of-33-words).
Write $P_x^+$ for the first copy and $P_x^-$ for the second, and
likewise for the other five names. Copy signs and signs on labels
in the wings are distinct.

Prescribe the triangle and all of $A,B$. Keep the contacts within
these 39 positions as in the aligned construction. A wing vertex
meets its triangle vertex, its mate on the same axis and the same
signed label in each other wing. Keep all finite-axis incidences
with the exterior as in the table. At infinity use the following
signs, now **the same on both copies**.

| Wing | Positive label | Negative label |
|---|---|---|
| $A$ | $P_x$ | $Q_x$ |
| $B$ | $S_x$ | $R_x$ |
| $C$ | $T_x$ | $U_x$ |

In $C$ prescribe the six labels on axes $\infty,1,2$. On the two
finite axes use the original finite-axis table for $C$ with
```math
 (\alpha_1,\beta_1)=(1,-1),\qquad
 (\alpha_2,\beta_2)=(-1,-1).
```

These 33 columns satisfy (1). For pairs on finite axes, use the
[finite-axis calculation](sign_design.md#at-most-three-axes-in-the-remaining-wing).
For a label at infinity in any wing, its exterior contacts are both
copies of one line name at all five centres. In that wing each
finite axis occurs at one centre, with its two signs on opposite
copies. In another wing each finite axis occurs at two centres,
with its two signs on opposite copies. Thus each finite signed
label occurs once in the same wing and twice in another wing.
No two labels at infinity share an exterior contact. The unchanged
contacts inside the 39 positions give the rest of (1). Every
prescribed wing vertex has ten exterior contacts.

## Three additional columns

At $P_x^+$ for $x=0,2$ take six positive wing labels, using the
following axes.
```math
 A:\ \infty,x,\qquad B:\ x+1,x-1,\qquad C:\ x+2,x-2.
```
Take the eight exterior contacts
```math
 P_{x+1}^-,\quad S_{x+2}^+,\quad T_x^+,\quad Q_{x+3}^+,\quad
 R_{x+3}^-,\quad R_{x+4}^-,\quad U_{x+4}^-,\quad U_x^- .
 \tag{2}
```
At $Q_3^-$ take $A_\infty^-,A_3^+$ and the positive labels on
$0,1$ in $B$ and $2,4$ in $C$. Its eight exterior contacts are
```math
 Q_1^+,\quad R_4^+,\quad U_3^-,\quad P_2^-,\quad
 S_2^-,\quad S_0^-,\quad T_0^-,\quad T_3^- .
 \tag{3}
```
There are no other contacts of these three positions.

For a check against prescribed wing labels, fix one new exterior
position $y$. Each axis $j$ occurs just once among its six wing
contacts. Let $\epsilon$ be the sign there. In the wing using $j$,
the eight exterior contacts of $y$ must use each sign at $j$ once.
In either other wing they must use $\epsilon$ once and $-\epsilon$
twice. Indeed in the first wing the mate supplies a common contact
for the opposite label. In the other wings the matching supplies
one for the same label. The triangle equations just require two
contacts in each wing.

Here is the arithmetic for $A,B$ in (2). Set $x=0$ by translation.
The entries are counts of the positive and negative labels among
the eight exterior contacts. Write $E_i=e_{i+1}+e_{i-1}$,
$F_i=e_{i+2}+e_{i-2}$, $D_i=e_{i+1}-e_{i-1}$ and
$G_i=e_{i+2}-e_{i-2}$ on the five finite axes.

| Wing | $\infty$ | $0$ | $1$ | $2$ | $3$ | $4$ |
|---|---|---|---|---|---|---|
| $A$ | $(1,1)$ | $(1,1)$ | $(1,2)$ | $(1,2)$ | $(1,2)$ | $(1,2)$ |
| $B$ | $(1,2)$ | $(1,2)$ | $(1,1)$ | $(1,2)$ | $(1,2)$ | $(1,1)$ |

For example the finite signed sums, in the order of (2), are
```math
-e_1+F_2+D_0-e_3-E_3-E_4-G_4-G_0=-E_0-F_0 ,
```
```math
 -E_1-e_2+G_0-F_3+e_3+e_4+D_4+D_0=-e_0-F_0 .
```
Replacing each signed incidence summand by its unsigned incidence
gives the totals in the table. Formula (3) and its $A,B$ counts
follow from (2) at $x=0$ by the affine map $j\mapsto3-2j$ on
finite axes and a sign reversal on both infinity labels. On the
line names this map exchanges $P,Q$ reversing the copy signs,
exchanges $R,S$ preserving the copy signs, sends $T$ to $U$
reversing the copy signs and sends $U$ to $T$ preserving them.
These transformations follow from the finite signed pairs in the
original table.

In $C$, the number of occurrences on each prescribed axis is eight
minus the corresponding unsigned counts in $A,B$, since each exterior
position leaves precisely two axes unused. At infinity the counts
are $(1,2)$ in (2) and $(2,1)$ in (3). For (2) the signed sums at
a finite $j$ are obtained by summing the finite-axis table, giving
```math
\begin{array}{c|ccccc}
 j-x&0&1&2&3&4\\ \hline
 \text{signed sum}&\beta_j&\beta_j&0&0&-\beta_j-2\alpha_j .
\end{array}
```
At $j=1,2$ these are $(-1,0)$ for $x=0$ and $(-1,-1)$ for $x=2$.
For (3) the corresponding sums are
$-\alpha_1-\beta_1+\beta_1=-1$ and
$-\alpha_2+\alpha_2=0$. The first and third new positions use
the positive label at $2$ in $C$ and the second uses neither
finite prescribed axis, as also read from the prescribed rows.
None uses axis $1$ there. This checks contact symmetry and
(1) against all prescribed positions.

The three lists of eight exterior contacts are pairwise disjoint
and omit all three new positions. The two $P$ columns share
$A_\infty^+,B_1^+$. The $Q$ column shares $B_1^+,C_2^+$ with
the first and $B_1^+,C_4^+$ with the second. Thus (1) holds for
all three remaining pairs.

## The remaining restriction on the changed signs

Here is a structural bound on this construction. Any extension of
the **changed 33** by arbitrary one-zero sign columns has size at
most 41. This applies in particular to the displayed 36. The proof
does not impose a symmetry on the extension.

The [normalization of the first 27](sign_design.md#the-sign-vectors-force-ordinary-contacts)
applies unchanged. It uses just the numbers of contacts with the
triangle and each wing and the four contacts outside the exterior
of each prescribed wing vertex. Thus every new column has weight
14 in negative signs, contact symmetry and (1).

For an exterior position $z$ retain the **old** signed incidence
vectors $a_z,b_z$ of the two wings, before changing the signs at
infinity. Write $a_z^\circ,b_z^\circ$ for their restrictions to the
five finite axes, where the signs did not change. By the
[signed relation on the six axes](sign_design.md#a-signed-relation-on-the-six-axes),
with the matrix there denoted here by $Q_*$, one has
```math
 Q_*(2a_z-b_z)=5t_z b_z,\qquad
 Q_*(a_z+2b_z)=5t_z a_z .
 \tag{4}
```
In particular, for any set $Z$ of exterior contacts put
$w=\sum_{z\in Z}(2a_z-b_z)$. Write
$M_k=\sum_{i\in\mathbb F_5}i^k w_i$ using $i^0=1$. Then
```math
 M_0\equiv M_1\equiv0,\qquad w_\infty+M_2\equiv0
 \pmod 5 .
 \tag{5}
```
Indeed the infinity component of $Q_*w$ is $M_0$, and its finite
components modulo five are
$w_\infty+i^2M_0-2iM_1+M_2$, since the quadratic character is
the square modulo five. These identities also hold after translating
the finite axes.

### At most six columns in the third wing

For this argument prescribe only the changed 27 columns in the
triangle and $A,B$. A new column at $C_j^\epsilon$ would have one
mate $C_k^\eta$ by the triangle equation. It also selects
$A_j^\epsilon,B_j^\epsilon$ and ten exterior contacts $Z$.
Subtracting the common-neighbour equations at the two signs of
each finite axis in $A,B$ gives
```math
 \sum_Z a_z^\circ=\sum_Z b_z^\circ=-\epsilon e_j-\eta e_k .
```
Here $e_\infty$ denotes zero on the five finite coordinates. The
zeroth moment in (5) excludes exactly one of $j,k$ being infinite.
For finite indices the zeroth and first moments force $\eta=-\epsilon$
and $k=j$. If both are infinite, hollowness gives the same conclusion.

It follows that the ten exterior contacts all leave $j$ unused,
with each signed label on every other axis occurring twice in
each of $A,B$. The condition also holds with the old signs at
infinity. For $j=\infty$ the infinity signs are unused. For finite
$j$, indeed $`(Q_*a_z)_j=(Q_*b_z)_j=0`$ on these ten contacts
by the signed relation, and both sums on the finite axes vanish.
Hence the sums of both old infinity signs vanish as well. This
restores the original two occurrences of each sign there.

The [three-axis bound](sign_design.md#at-most-three-axes-in-the-remaining-wing)
therefore applies to these contact sets. At most six labels in $C$
can be prescribed. In our changed 33 the axis at infinity is
constant on copies and axes $1,2$ already realize both reversing
parameters.

### A restriction independent of the third wing

For a new exterior column at $y$, let $Z$ be its eight exterior
contacts, and let $c^\circ$ be its signed incidence on the finite
axes of $C$. Its other six contacts split two per wing by the
triangle equations. As in the
[exterior calculation](sign_design.md#no-exterior-position-extends-the-27)
subtract the equations for opposite finite labels. This gives
```math
 \sum_Z a_z^\circ=-b_y^\circ-c^\circ,\quad
 \sum_Z b_z^\circ=-a_y^\circ-c^\circ,\quad
 w^\circ=a_y^\circ-2b_y^\circ-c^\circ .
 \tag{6}
```

Write $`\pi=\sum_Z(a_z)_\infty`$ and $`\rho=\sum_Z(b_z)_\infty`$
using the old signs. From (4) and (6),
```math
 5\sum_Z t_z(a_z)_\infty
 =\sum_i\left(-2a_y^\circ-b_y^\circ-3c^\circ\right)_i,\qquad
 5\sum_Z t_z(b_z)_\infty=\sum_i w_i^\circ .
 \tag{7}
```

No position $y$ on $R,S$ is possible, even when none of $C$ has
been prescribed. Translate its centre to zero. The finite sums
of $a_y^\circ,b_y^\circ$ are $2e,-e$ for a sign $e$. By (5)
the finite sum in $C$ is congruent to $4e$, hence equals $-e$.
One contact in $C$ is at infinity and the other is at zero by
the first moment. Write $\sigma$ for the infinity sign in $C$.
The right sides of (7) are zero and $5e$ respectively.

The eight contacts in $Z$ use the infinity label in $B$ once,
with sign $-\sigma$, because the other two contributions to its
pair equations come from the mate and the matching. This position
is on $R$ if $\sigma=1$ and on $S$ if $\sigma=-1$. Thus
$\rho=-\sigma e$ by (7). In $A$ the infinity labels are used
twice. If the signs at infinity of $y$ in $B,C$ agree, the two
positions use the same line name $P$ or $Q$, so $\pi=0$ by (7).
But (5) would give $\rho\equiv M_2$, impossible as $M_2$ is
$2e$ on $R$ and $8e$ on $S$ and $\rho=\pm e$.

If the signs disagree, there is one position each on $P,Q$.
Their old infinity signs agree by (7), giving $\pi=\pm2$.
Here $\sigma=1$ on $R$ and $-1$ on $S$, so $M_2\equiv2\sigma e$.
Equation (5) gives $2\pi+\sigma e\equiv-2\sigma e$, or
$\pi\equiv\sigma e$, again impossible.

Now take $y$ on $P$ or $Q$ at some centre $x$. Its finite contacts
in $A$ and $B$ have the same sign $e$, on $x$ and on a symmetric
pair about $x$ respectively. By (5) and (6) the sum of $c^\circ$
is $2e$ and the two finite contacts in $C$ are symmetric about
$x$. Thus they repeat the pair in $B$ or use the unused pair.
For the first possibility fix the line name $P$ or $Q$ and the
finite sign $e$. Two different centres cannot have intersecting
$B$ pairs, since they would then share the infinity contact in
$A$ and one contact in each of $B,C$. Moreover if $C_j^e$ is
prescribed, the $B$ pair cannot use $j$. Otherwise $y$ selects
$C_j^e$, whereas $C_j^e$ only selects positions with $j$ unused.
With $k_e$ finite prescribed labels of sign $e$ in $C$, there
are at most $(5-k_e)/2$ such columns for each line name and sign.

For the second possibility translate $x$ to zero. In the changed
incidence system $y$ uses $A_\infty$ and no other infinity label.
Consequently $Z$ contains one $P$ and one $Q$ position. It contains
one $S$ and two $R$ positions if $y$ is on $P$, and one $R$ and
two $S$ if $y$ is on $Q$. The first right side of (7) is $-10e$.
Since $t_z$ is opposite on the two positions of $Z$ with an $A$
contact at infinity, this implies $\pi=0$.

For $y$ on $P$, equation (6) gives $M_2=-12e$ modulo five, from
the $B$ pair at $\pm1$ and the $C$ pair at $\pm2$. For $y$ on
$Q$ the roles of the pairs reverse and $M_2=-18e$ modulo five.
By (5), $\rho\equiv M_2$ because $w_\infty=2\pi-\rho=-\rho$.
As $\rho$ is a sum of three signs it must equal $3e$ on $P$
and $-3e$ on $Q$. In the old table the infinity sign in $B$
is opposite to the copy sign on $R$ and equal to it on $S$.
Thus every $P$ column of finite sign $e$ selects two exterior
positions of type $R^{-e}$. Every $Q$ column of finite sign $e$
selects two of type $S^{-e}$.

Two columns of the same type $P$ or $Q$ and the same finite sign
have different centres. They share the infinity contact in $A$
and exactly one finite wing contact, since their two translated
pairs of radius one intersect once for centre difference $\pm2$,
and those of radius two intersect once for difference $\pm1$.
By (1) their exterior contact sets must therefore be disjoint.
There are only five available positions of the required line
name and copy sign for their two contacts just found. Hence at
most two columns can occur for each of the four choices of type
and sign in the second possibility as well.

Let $p$ count prescribed exterior positions on $P,Q$. Combining
the four choices of type and sign gives
```math
 p\le8+(5-k_+)+(5-k_-)=18-k_+-k_- .
 \tag{8}
```

### The two remaining line names

Let $t$ count prescribed exterior positions on $T,U$. Their
finite sums in $A,B$ vanish, so the finite sum in $C$ is also
zero by (5). They cannot use both infinity labels in $C$. Indeed
the first moment of $a_y^\circ-2b_y^\circ$ is nonzero modulo
five. For a first copy it is $2-2\cdot4$ on $T$ and
$4+2\cdot2$ on $U$, and changing the copy negates it. Thus each
of these positions has all six wing contacts on finite axes.
Its eight exterior contacts must therefore use the two infinity
labels of $A$ and the two of $B$ twice each by (1). These exhaust
the eight since the two wings cannot both use infinity at one
position. All eight belong to $P,Q,R,S$.

Consequently the $t$ columns are pairwise nonadjacent. They have
their fourteen contacts among 70 positions, the thirty finite
wing labels and the forty positions on $P,Q,R,S$. Let $\ell_j$
count the contacts at these positions across the $t$ columns.
By (1) and Cauchy,
```math
 (14t)^2\le70\sum_j\ell_j^2
 =70(12t+2t^2).
```
Hence $t\le15$. Equality would give $\ell_j=3$ throughout. A
prescribed $y$ on $P,Q$ has three contacts on $T,U$, five on
$P,Q,R,S$ and five finite wing contacts. At equality it would
therefore have three neighbours among the $t$ positions, and
$10\cdot3=30$ common contacts with them in total. Equation (1)
requires $2\cdot15-3=27$. Thus $t=15$ forces $p=0$.

If either infinity label in $C$ is prescribed, its ten exterior
contacts are all on $T,U$ and cannot be among the $t$ columns by
symmetry. In this case $t\le10$ and (8) bounds the total by
$27+18+2+10=57$. With neither infinity label, (8) gives
$27+18+14=59$ when $t\le14$. At $t=15$ the three-axis bound and
$p=0$ give at most $27+6+15=48$. This proves the claimed bound
for every extension of the changed 27.

### The bound for the changed 33

The two prescribed infinity labels in $C$ force any position on
$T,U$ to have just one finite contact in $C$. Its finite sums
in $A,B$ are both zero, contradicting $M_0\equiv0$. On $P,Q$
the possibility of repeating the $B$ pair is also excluded.
At least one of the two prescribed finite axes $1,2$ differs
from $x$, and the prescribed columns there require membership
exactly on the unused pair. This leaves $33+8=41$.

## Thirty-five columns with the exterior pair bound

There is a distinction between the equations on the prescribed
columns and the upper bound on common neighbours of two other
positions. In the 36-column example $R_0^-$ and $T_2^+$ already
share $A_1^-,C_2^-,P_2^+$. Thus the 36 columns cannot come from a
graph, even before using the extension bound.

**Claim.** Omitting the column $C_2^-$ leaves 35 columns satisfying
(1) such that every two omitted positions have at most two common
prescribed contacts.

Two omitted positions in $C$ can share $t_C$ and at most one of
the three new exterior positions, by their three distinct $C$ pairs.
An omitted position in $C$ and an omitted exterior position have
at most one common contact in the wings. Indeed the contacts of a
$C$ position in the wings are all on its own axis, which an exterior
position uses at most once. They can also share at most one of the
three new positions since (2) and (3) are disjoint.

To treat two omitted exterior positions, first count their common
wing contacts. Two different positions cannot share two labels in
one wing, by the pair counts for labels on different axes in that
wing. Nor can they share one in each of $A,B,C$. If a shared label
is at infinity the positions use the same line name. To share in
all three wings they would have to meet on the other two pairs
of axes as well. At different centres this requires differences
both $\pm2$ and $\pm1$, and opposite copies have opposite finite
signs.

It remains to consider three shared finite labels. Fix the one in
$C$ and translate its axis to zero. The ten exterior contacts split
into the five positions with copy signs determined by the $\alpha$
term of the finite-axis table and the five determined by $\beta$.
On the four remaining finite axes, write the corresponding signed
incidence vectors as $a',b'$. For each of these two parts the
matrix $`\sum |a'|\,|b'|^t`$ is $J_4-I_4$, where absolute values
are entrywise. Their matrices $\sum a'(b')^t$ are respectively
```math
 V=\begin{pmatrix}
 0&-1&1&1\\
 -1&0&-1&1\\
 1&-1&0&-1\\
 1&1&-1&0
 \end{pmatrix}
 \quad\text{and}\quad -V .
```
For the first sum use the rows $U_0,Q_1,R_2,R_3,Q_4$ of the
incidence table and for the second $T_0,S_1,P_2,P_3,S_4$.
Changing the copy reverses both finite vectors, preserving the
outer products. Thus for any common pair of finite axes in $A,B$
the two available sign products are opposite. Two positions with
the specified $C$ label cannot share both signed labels in $A,B$.

Finally two exterior positions have at most one common contact
among the three new positions. For this to increase their common
count past two they must share two wing labels within a single
list (2) or (3). Index each list by $1,\ldots,8$ in the displayed
order. From the signed pairs in (2), the repeated labels in $A$
give the pairs of indices
```math
 17,\ 58,\ 46,\ 35 ,
```
and those in $B$ give
```math
 56,\ 14,\ 12,\ 37 .
```
Here $17$ denotes $`\{1,7\}`$, and so forth. Translation and the
affine map used above preserve these pairs of indices in all three
lists. In $C$ the infinity label gives $78$. The repeated label
on axis $1$ gives $25,47,26$ respectively in the lists for
$P_0^+,P_2^+,Q_3^-$. The label $C_2^+$ is never repeated.
These pairs are distinct within each list, proving the claim.

## The integer row test on the 36 columns

Write $D$ for the incidence from the 36 prescribed positions to the
remaining 63, as in the [coordinate-row test](column_weights.md#an-equivalent-construction-on-76-columns)
with the smaller initial family. In fact no coordinate unit belongs
to the rational row span of this $D$. This statement concerns the
current 36 columns only. Adding columns changes both the rows and
the coordinate set of this test.

Here is a common annihilator. Extend it by zero on prescribed
positions. On the axes $0,3,4$ of $C$, in the order of signs
$-,+$, take
```math
 (-20,26),\quad (181,-163),\quad (-91,67).
```
Use the following exterior values, in the order of copies $+,-$.

| Centre | $P$ | $Q$ | $R$ | $S$ | $T$ | $U$ |
|---|---|---|---|---|---|---|
| 0 | $0,-79$ | $-192,-48$ | $-164,-70$ | $-65,-38$ | $38,-117$ | $-176,-58$ |
| 1 | $-116,93$ | $-14,134$ | $47,79$ | $88,-93$ | $104,-133$ | $108,18$ |
| 2 | $0,30$ | $48,18$ | $18,18$ | $18,18$ | $18,18$ | $18,18$ |
| 3 | $18,18$ | $18,0$ | $18,18$ | $18,18$ | $18,18$ | $18,18$ |
| 4 | $18,18$ | $18,18$ | $18,18$ | $18,18$ | $18,18$ | $18,18$ |

For a direct check, the six $C$ values sum to zero. Summing the
exterior entries on the contacts of either $A$ or $B$ gives, in
axis order $0,1,2,3,4,\infty$ and sign order $-,+$,
```math
 (20,-26),\quad(0,0),\quad(0,0),\quad(-181,163),
 \quad(91,-67),\quad(0,0).
```
For example $A_\infty^+$ sums the $P$ column, giving
$-79-23+30+36+36=0$. The six prescribed labels in $C$ have exterior
sums zero. The three exterior lists (2) and (3) sum to
$163,-93,-67$, cancelling the corresponding $C$ sums
$-163,26+67,67$. Thus the restriction of the displayed vector to
the omitted positions is in $\ker D$ and has no zero coordinate.

## Regeneration

From the repository root run

```sh
uv run --no-project --with numpy python -B conway-99/experiments/wing_columns.py --output /tmp/wing_columns
```

The [generator](../experiments/wing_columns.py) writes the sign matrices
`wing_columns.csv` and `wing_subset.csv` without headers. Omitting
`--output` runs the fixed-example diagnostics only. Rows are indexed
first by the three triangle vertices, then $A,B,C$ in axis order
$0,1,2,3,4,\infty$ with signs $-,+$, then the five centres with
line names $P,Q,R,S,T,U$ and copies $+,-$. Column order follows
the prescribed triangle and wings in their row order, then
$P_0^+,P_2^+,Q_3^-$. The smaller matrix omits $C_2^-$.

The diagnostic checks the contact and Gram equations, maximum
common-contact counts on the omitted positions, the offending
pair for the 36, and its displayed annihilator. These calculations
are independent checks of the examples, outside Lean.
