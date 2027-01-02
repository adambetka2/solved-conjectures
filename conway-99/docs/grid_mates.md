# The mate in the third fibre

This paper argument uses the 29 prescribed columns of
[the grid construction](grid_columns.md). They consist of the grid
vertices $g_i$ and the two fibres $X_p,X_q$. It suffices to assume
these columns in a graph with the prescribed degree and common
counts. No commutation of an extension with shifts of labels is
assumed.

**Claim.** Exactly one further sign line with its zero in $X_r$
can be added to the 29-column seed. Each individual choice of zero
in this fibre admits a unique line, and no two choices are compatible.
In particular these 29 columns cannot occur together in a Conway graph.

## From signs to adjacency

Write $i_x$ for the vertex of $X_i$ with label $x$ modulo ten.
Use the known columns in the convention $\mathbf1-e_i-2A_i$.
Orient any further line at $r_0$ to have dot product 49 with all
these columns by the
[three-line argument](outer_triangles.md#recovering-a-graph-at-equality).
Write $v$ for its binary column of negative entries and $b$ for
their number. Counting the 24 disagreements of common signs gives
```math
 b-10=(A_i)_{r_0}+v_i+2A_i^tv
```
at each prescribed position $i$.

For odd $b$ the contacts are opposite, and $v$ includes all grid
points except $g_r$. Summing the common counts at the nine grid
points gives $9(b-11)/2=4\cdot8+b-8$, so $b=21$. At $g_p$ three of
the five common contacts are in the grid, leaving two in $X_p$.
But the opposite contacts to $p_x$ require all nine positions with
$x\ne0$. Thus $b$ is even and the contacts agree. Only $g_r$ in
the grid is selected, and $9(b-10)/2-1=4+b-1$ gives $b=14$.

The new column at $r_0$ must select $g_r,p_0,q_0$, a mate $r_j$
and ten positions in the other six fibres. Indeed the pair with
$g_r$ forces one further position in $X_r$, and the equations with
the other grid vertices give the fibre sizes below. For a selected
position $i_x$ the last two columns give the offsets $a$ of its
neighbours $p_{x+a}$ and $q_{x+a}$ in the two known fibres.

| Fibre $i$ | Number selected | $P_i$ | $Q_i$ |
| --- | ---: | --- | --- |
| $s$ | 2 | $0$ | $-1,-4$ |
| $t$ | 2 | $-1,-4$ | $0$ |
| $u$ | 1 | $-3,-4$ | $0,-2$ |
| $v$ | 2 | $0$ | $-3,-7$ |
| $w$ | 2 | $-2,-8$ | $0$ |
| $z$ | 1 | $3,1$ | $0,-1$ |

For each $y$ the required number of contacts from the ten positions
to $p_y$, and likewise to $q_y$, is
```math
 2-2[y=0]-[y=5]-[y=j].
 \tag{1}
```
This subtracts the contributions of $p_0,q_0,r_j$ from the common
counts. The [opposite mate](grid_columns.md#the-opposite-mate)
excludes $j=5$. Here we show that the only remaining possibility
for a single oriented choice is $j=-1$, which cannot be reciprocal.

## Reducing the labels modulo five

Let $h=j\bmod5\ne0$. At residue zero in each known fibre,
(1) allows one contact, at label five. No single row of the table
can give both these contacts at once, as seen from the offset sets
modulo five. Call the two selected positions responsible for these
contacts exceptional, listing the one for $p$ first. The other
positions are called ordinary. For each of the residues $d=1,2,3,4$
the required count in each known fibre is $4-[d=h]$.

Write $`O=\{1,-1\}`$, $`I=\{2,-2\}`$ in $\mathbb F_5$.
For the moment suppose $h\in O$. The ordinary residues in the six
fibres in table order are
```math
 I,\ I,\ \{1\},\ O,\ O,\ \{3\}.
```
Each ordinary position in a fixed fibre contributes the same
two counts on $O$, measured in the $p$ and $q$ fibres. Subtract
the contributions of an exceptional position from these ordinary
counts to obtain the last two columns here. These are counts of
contacts, without parity signs.

| Fibre | Ordinary counts on $O$ | Loss at a $p$ exception | Loss at a $q$ exception |
| --- | --- | --- | --- |
| $s$ | $(0,1)$ | $(0,-1)$ | $(-1,1)$ |
| $t$ | $(1,0)$ | $(1,-1)$ | $(-1,0)$ |
| $u$ | $(0,2)$ | $(-1,1)$ | $(-1,2)$ |
| $v$ | $(1,1)$ | $(1,1)$ | $(1,0)$ |
| $w$ | $(1,1)$ | $(0,1)$ | $(1,1)$ |
| $z$ | $(2,0)$ | $(2,-1)$ | $(1,-1)$ |

The ordinary totals would be $(8,8)$, so the two losses must add
to $(1,1)$. The second coordinate of a $p$ loss and the first of
a $q$ loss are odd. Thus the first coordinate of the $p$ loss is
zero or two. At zero the $q$ loss must be $(1,0)$, as its second
coordinate is even, giving the ordered fibres $(w,v)$. At two the
$p$ loss is $(2,-1)$, giving $(z,u)$.

To separate the two signs of each residue, let $S,T$ be the
differences of the ordinary counts at $2$ and $-2$ in $s,t$.
Let $V,W$ be the differences at $1$ and $-1$ in $v,w$. Measure
the contact differences in the order
```math
 (p_1-p_{-1},p_2-p_{-2},q_1-q_{-1},q_2-q_{-2})
```
where these subscripts denote residues for this calculation only.
The target is $(-h,0,-h,0)$ with $h$ lifted to $\pm1$.
The ordinary contributions from $s,t,v,w$ sum to
```math
 (T+V-W,\ S-T-W,\ S-V+W,\ T-S-V).
 \tag{2}
```
Ordinary $u,z$ positions give zero differences.

* For $(w,v)$ write the exceptional residues as $2e,2f$, with
  $`e,f\in\{1,-1\}`$. Their contribution is $(-e,f,-f,e)$.
  The two inner-residue equations (the second and fourth entries)
  give $V+W=e+f$. Subtract the first equation from the third
  and use the second to get $5W=4f+e$. Since $W$ is a sign, this
  forces $e=f=V=W$. Thus the ordinary $v,w$ positions each
  have residue $e$.
* For $(z,u)$ write the exceptional residues as $3+f,1+e$.
  Their contribution is $(-e,f-e,-f,e-f)$. Now the second and
  fourth equations give $V+W=0$. Subtracting as above gives
  $5W=2(f-e)$, hence $W=V=0$ and $e=f$.

For $h\in I$ the unsigned calculation is identical after multiplying
residues by $-2$ and exchanging $s,v$ and $t,w$. Exchange $u,z$
using centred labels, namely $x-1$ in $u$ and $x-3$ in $z$.
Indeed in these centred labels the offsets in the two known fibres
are $(I,O)$ for $u$ and $(O,I)$ for $z$. Multiplication by $-2$
exchanges $I$ and $O$. Likewise the nonzero offset pair of $s,t$
is $O$ and that of $v,w$ is $I$. Thus the unsigned incidence
equations are carried into the ones just solved. Transforming back
multiplies residues by two. In the original labels the two
possibilities are now $(t,s)$ with exceptional residues $-e,-e$
and ordinary $s,t$ residues $2e,2e$, or $(u,z)$ with exceptional
residues $1+2e,3+2e$. In the latter case the ordinary $s,t$ positions
have one of each residue $2,-2$, since $V=W=0$ before transforming
back.

## Lifting with parity

For the rest of the proof retain the original labels. Let $c_{i,d}$
be the sum of $(-1)^x$ on the ordinary positions in fibre $i$
with $x\equiv d\pmod5$. Define an eight-entry column $L(i,d)$
by putting $(-1)^a$ at entry $d+a\bmod5$ for each offset $a$
of $P_i$ and similarly for $Q_i$, omitting residue zero. Add
contributions at a repeated entry. The order of the entries is
$p$ residues $1,2,3,4$ followed by $q$ residues $1,2,3,4$.
An ordinary position of sign $(-1)^x$ contributes that sign
times $L(i,d)$ to the eight signed contact counts. For each
exceptional position its sign is forced to be $-(-1)^a$ by its
offset $a$ giving the contact at label five.

Let $E$ be the signed contribution of the two exceptional positions.
Then
```math
 \sum_{i,d} L(i,d)c_{i,d} = b-E .
 \tag{3}
```
Here $b$ consists of two copies of $(\alpha,0,0,\beta)$ for $h\in O$,
or two copies of $(0,\alpha,\beta,0)$ for $h\in I$. The only
nonzero entry in each copy is $-(-1)^j$, in position $h$, by (1).
In particular $|\alpha|+|\beta|=1$.

The following row multipliers of (3) give all the parity tests
needed. The expression in the last column is the resulting equality.
In each row the displayed $c$ is the sign of a single ordinary
position. In the table $e=+$ and $e=-$ mean $1$ and $-1$.

| Exceptions | Multiplier in the eight-entry order | Equality |
| --- | --- | --- |
| $(z,u)$ | $(-3,8,1,6,10,-4,2,-5)$ | $17c_{w,1}=7\alpha+\beta+6$ |
| $(w,v)$, $e=+$ | $(19,-4,8,-17,9,11,13,3)$ | $3c_{v,1}=1+28\alpha-14\beta$ |
| $(w,v)$, $e=-$ | $(-3,-13,-11,-9,-17,8,-4,19)$ | $3c_{w,4}=-13-20\alpha+10\beta$ |
| $(u,z)$ | $(2,6,5,-4,-1,-3,10,-8)$ | $17c_{s,2}=3(e+\alpha+5\beta)-7$ |
| $(t,s)$, $e=+$ | $(11,-9,-7,3,4,-1,13,-2)$ | $-19c_{t,2}=-10\alpha+6\beta-5$ |
| $(t,s)$, $e=-$ | $(-9,11,5,-1,-4,3,-7,-2)$ | $-19c_{t,3}=14\alpha-2\beta-1$ |

For explicit verification, the exceptional columns $E$ in the
order of the four types are
```math
 \begin{aligned}
 (z,u):\quad &L(z,3+e)-L(u,1+e),\\
 (w,v):\quad &-L(w,2e)+L(v,2e),\\
 (u,z):\quad &eL(u,1+2e)-eL(z,3+2e),\\
 (t,s):\quad &-eL(t,-e)-eL(s,-e).
 \end{aligned}
```
For example the first multiplier has zero product with the ordinary
columns in $s,t,v$, and with $L(w,4)$. Its product with $L(w,1)$
uses the following entries. The offsets $-2,-8$ from residue one land
at four and three, and the $q$ offset zero lands at one. Thus its
product is $6+1+10=17$. Its product with $E$ is $-6$.

For $(z,u)$ the right side has magnitude at most 13, impossible.
For $(w,v)$ and $e=+$ the equality fails modulo fourteen.
For $(u,z)$ reduction modulo three forces $c_{s,2}=1$, requiring
$e+\alpha+5\beta=8$, impossible. For $(t,s)$ both right sides
have magnitude at most 15.

It remains only to consider $(w,v)$ with $e=-$. Reduction modulo
ten gives $c_{w,4}=-1$. Thus $-2\alpha+\beta=1$, forcing
$\beta=1$ and $\alpha=0$. Consequently $j\equiv-1\pmod5$ and
$j$ is odd, so $j=-1\pmod{10}$.

## The unique extra column

For the surviving orientation $j=-1$, $e=-1$, the unsigned calculation
gives one of each ordinary residue in $s,t$. Indeed $V=W=e$ and
the first and third entries of (2) give $T=S=e-h=0$. The coefficient
matrix of (3) on the ordered ordinary positions
```math
 (s,2),(s,3),(t,2),(t,3),(u,1),(v,4),(w,4),(z,3)
```
is
```math
 \begin{pmatrix}
 0&0&-1&0&0&0&1&-1\\
 1&0&0&-1&1&0&1&0\\
 0&1&1&0&-1&0&0&0\\
 0&0&0&1&0&1&0&-1\\
 -1&0&0&0&1&-1&0&0\\
 0&-1&1&0&0&-1&0&-1\\
 1&0&0&1&0&0&0&1\\
 0&1&0&0&1&0&1&0
 \end{pmatrix}.
```
Its determinant is $-3$, and the solution in this order is
$(1,1,-1,1,1,-1,-1,-1)^t$. Restoring the two exceptional positions
gives the following full column at $r_0$, in addition to
$g_r,p_0,q_0,r_{-1}$.

| Fibre | $s$ | $t$ | $u$ | $v$ | $w$ | $z$ |
| --- | --- | --- | --- | --- | --- | --- |
| Labels | $2,8$ | $7,8$ | $6$ | $8,9$ | $3,9$ | $3$ |

In both known fibres the ten counts supplied by the table are
$(0,2,2,2,2,1,2,2,2,1)$, as required in (1). The six fibre sizes
give the grid equations. Thus the column is compatible.

All the fixed incidences are unchanged by translating every fibre
label by the same amount. Consequently the unique choice at $r_x$
is the translate by $x$. Two consecutive choices violate reciprocity
since the proposed mate of $r_x$ is $r_{x-1}$. For any two different
nonconsecutive choices the two columns have $g_r$ in common and
no further common contact in the grid or $X_p,X_q,X_r$.
The two-element sets in the table have differences up to sign
$4,1,1,4$, respectively. Hence two different translates have
either zero or two common contacts there. The common count can
never be two in total, as required for these nonadjacent positions.
This proves the claim without any restrictions on the contacts
between the six other fibres.
