# Outer triangles at a root

The target is the [locked existence statement](../lean/Conway99/MathlibStatement.lean#L95).
All counts here are integral. The constructions and exclusions below are
paper arguments, outside the Lean verification record. There is no
automorphism assumption. A grid through the root means a copy of the
three by three rook graph containing it.

## The completion conditions

Use the [folded cube assignment](cube_algebras.md#realizing-the-squares-at-one-root).
It assigns the 99 labels to a root, fourteen signed directions and
84 outer vertices. The seven axes are the nonzero elements of
$V=\mathbb F_2^3$. For each two-element support $A$ the cell $B_A$
consists of the four choices of signs on $A$. Each $x\in B_A$ has the
two signed parents $P(x)$ so specified. The 189 prescribed edges join
the root to all directions, opposite directions to one another and
outer vertices to their parents. They are fixed throughout.

For each signed direction $a$, match the twelve vertices in
$`X_a=\{x:a\in P(x)\}`$. Add 140 triples of outer vertices, each vertex
in five triples. Use each matching pair and each pair of a triple at
most once in total. Joining these pairs gives $84+420=504$ edges.
Write $N(x)$ for the twelve outer neighbours of $x$. Two conditions
remain, for every signed direction $a$ and all distinct outer $x,y$.

1. **Step 7.** The count $|N(x)\cap X_a|$ is at most
   $`2-|P(x)\cap\{a,-a\}|`$.
2. **Step 8.** The count $|N(x)\cap N(y)|+|P(x)\cap P(y)|$ is at most
   $2-[y\in N(x)]$.

In the first condition both sums over $a$ are 24. In the second both
sums over $y\ne x$ are $12\cdot11+2\cdot11=154$. Hence both inequalities
force equality. These are precisely the missing common-neighbour
counts. Pairs of directions on different axes have the root and their
unique outer vertex in common. Partners have only the root. The root
has the prescribed common-neighbour counts as well. This proves
sufficiency, including degree 14 at every vertex.

Conversely, fix **any** root of a solution. Its neighbourhood is a
matching since each neighbour has just one neighbour there. Two
directions on distinct axes have exactly one common neighbour besides
the root. That common neighbour lies outside the neighbourhood. Every
outer vertex has exactly two parents and they cannot be matched
directions. This gives all 84 labels bijectively. At each direction
the unique triangles through its twelve outgoing edges pair the
twelve children. At each outer vertex two of its seven triangles
use a parent, so the remaining five are entirely outer. There are
$84\cdot5/3=140$ such triangles. This recovers all the data above.
Thus ruling out **all** completions would decide nonexistence,
independently of how the graph might have been constructed. The
particular two-plane and Room square prescriptions impose extra
conditions. No invariance under the folded cube is required here.

## Step 8 as an eigenvalue bound

The following arguments are on paper. The block identities for an
already existing graph are
[the two identities in SecondNeighborhood.lean](../lean/Conway99/SecondNeighborhood.lean#L119).
Here the input is weaker. We assume the prescribed edges, matchings,
edge-disjoint triples and step 7, and test whether step 8 follows.
All spectra are over the reals and eigenvalues are ordered decreasingly
with multiplicity.

Write $A$ for full adjacency, $C$ for outer adjacency, $D$ for the
$14\times84$ parent incidence and $T$ for the parent matching. Put

$$
 R=C^2+C-12I-2J+D^tD.
$$

Step 7 is $DC=2J-D-TD$. The only possibly nonzero block of
$A^2+A-12I-2J$ is now $R$. This matrix commutes with $A$ by regularity,
so $DR=0$. Step 8 is exactly $R=0$.

### The spectral Moore bound

Each candidate has a partition of its edges into 231 triangles. These
triples form a linear 3-uniform hypergraph with seven triples at each
point. Linearity means two triples share at most one point. Its point
graph joins vertices lying in a common triple. There may be further
triangles in that graph.

Let $h(r,u,\theta)$ have the meaning of
[Cioabă, Koolen, Mimura, Nozaki and Okuda, Theorem 6.3](https://arxiv.org/pdf/2009.03022#page=11).
It is the maximum order of a connected linear $r$-regular $u$-uniform
hypergraph whose point graph has second eigenvalue at most $\theta$.
For $(r,u,\theta)=(7,3,3)$ their parameters are $k=14$, $q=12$,
$d=2$, $c=2$. The upper bound is $1+14+14\cdot12/2=99$.

Here is the equality argument directly. For any such hypergraph
with $n$ points, adjacency $A$ and $t$ triangles in the point graph,
put $f(z)=(z-3)(z+4)^2$. Since $t\ge7n/3$,

$$
 36n\le 6t+22n=\mathop{\mathrm{tr}} f(A)\le f(14)=3564.
$$

The upper bound uses $f(z)\le0$ for $z\le3$. At $n=99$ every
nonprincipal eigenvalue must be 3 or $-4$, so
$(A-3I)(A+4I)=2J$ by projection onto constants. Conversely a Conway
graph has precisely this spectrum off the constants and its unique
triangles give the required hypergraph. Thus

$$
 \mathrm{srg}(99,14,1,2)\text{ exists}\quad\Longleftrightarrow\quad
 h(7,3,3)=99.
$$

As $3$ divides $7n$, the alternative is $h(7,3,3)\le96$.
This is the equality question for a known bound. The bound alone
does not determine which alternative holds.

The same calculation places the two known orders either side of 99
in the same extremal problem. For $r$ triples per point put $k=2r$
and choose $a>0$ with $a(a+1)=k-2$. Use
$f_a(z)=(z-a)(z+a+1)^2$. When $\lambda_2\le a$,

$$
 n\big(k(a+3)-a(a+1)^2\big)\le
 \mathop{\mathrm{tr}} f_a(A)\le f_a(k).
$$

The coefficient of $n$ is $2(a^2+2a+3)>0$. Division gives
$n\le1+k^2/2$. Equality is equivalent to the point graph being
strongly regular with parameters $(1+k^2/2,k,1,2)$, by the same
projection argument. The $3\times3$ rook graph and the
[Berlekamp–van Lint–Seidel graph](https://arxiv.org/pdf/2610.22299#page=3)
therefore give $h(2,3,1)=9$ and $h(11,3,4)=243$ respectively.
For the latter, take the [cosets of the perfect ternary Golay code](https://aeb.win.tue.nl/2WF02/spectra.pdf#page=156).
Every coset has a unique representative of weight at most two.
Join two cosets when their difference has weight-one representative.
A weight-one difference splits into two weight-one steps only by
using the opposite sign twice on that coordinate. A weight-two
difference splits in exactly two orders. Translation gives these
counts simultaneously at all pairs. A quotient of a ternary vector
space by a linear subspace has order a power of three, so this
particular construction cannot give order 99.

### Obstruction to using Golay adjacency

The following paper argument also excludes non-linear identifications
preserving all edges. Let $G$ be a hypothetical Conway graph and $T_0$
the ternary Golay graph on 243 cosets. There is no graph homomorphism
in either direction.

Suppose first $f:G\to T_0$. Fix a nonempty fibre $X$ of size $a$ and
let $U$ be the preimage of the neighbours of its colour, of size $u$.
Put $d_y=|N_G(y)\cap X|$. All neighbours of $X$ belong to $U$.
For $y\in U$ the triangles at $y$ pair its neighbours in $X$ with
its neighbours in $U$. Indeed the third vertex of an edge from $y$
to $X$ maps to a neighbour of the colour, while for an edge from
$y$ to $U$ the third vertex must map to the colour by uniqueness
of the common neighbour in $T_0$. Hence the degree of $y$ in $U$
is $d_y$. Now
```math
 \sum_{U}d_y=14a,\qquad
 \sum_{U}d_y^2=14a+2a(a-1)=2au-14a.
```
The two expressions for the second sum count walks of length two
from $X$ to $X$ and from $X$ to $U$, respectively. They agree by
the pairing. Thus $u=a+13$, and Cauchy–Schwarz gives
$(a-1)(a-78)\ge0$. Independence of $X$ and regularity give
$14a\le14(99-a)$, so $a=1$. This proves injectivity.

Write $B$ for Golay adjacency. For the indicator $x$ of any 99
cosets inducing $e$ edges, put $z=(B-4I)x-7\mathbf1$. Expanding
with $B^2+B=20I+2J$ and $B\mathbf1=22\mathbf1$ gives
```math
 0\le\sum_i z_i(z_i-1)=10044-18e .
```
Thus $e\le558$, whereas $G$ needs 693. Every construction on 99
distinct cosets must introduce at least 135 edges outside the Golay
relation. If all 231 triangles are affine lines, at least 47 must use
new directions. Indeed let $g$ count retained edges and $j=e-g$ count
unused Golay edges. At a selected point $i$ let $r_i$ count incident
unused edges. The retained degree is even since a line is wholly
retained or wholly outside the relation. Hence $z_i-r_i$ is odd,
so $z_i^2+r_i\ge1$. Summing $z_i(z_i-1)\ge1-z_i-r_i$ on selected
points gives $10044-18e\ge1188-2e-2j$. Thus $16g+14j\le8856$,
and $3\mid g$ gives $g\le552$.

Conversely the projector of $G$ at eigenvalue $-4$, normalized
to diagonal one, is $(27I-9A+J)/28$. Its entries on edges are
$-2/7$. Pulling it back under a homomorphism $T_0\to G$ would
give a positive semidefinite $Y$ with trace 243 and
$\mathop{\mathrm{tr}}(BY)=-(44/7)\cdot243$. This contradicts
$B+5I\succeq0$. The argument leaves open constructions changing
adjacency and does not decide the extremal equality.

### What step 7 already forces

Let $K=\ker D$ and $P$ be its orthogonal projector. The identity
$DD^t=11I+J-T$ follows by counting parent incidences. Its eigenvalues
on constants, zero-sum functions constant on matched pairs, and
functions antisymmetric on matched pairs are respectively $24,10,12$.
Thus $\dim K=70$. Step 7 makes $K$ invariant under $C$ and gives
eigenvalues $12,-2,0$ on $K^\perp$ with multiplicities $1,6,7$.
Indeed, transpose step 7 and apply it to the three parent spaces.

Extend $K$ by zero on the first 15 vertices. On it $A$ acts as $C$.
On its 29-dimensional orthogonal complement the full error vanishes
because $DR=0$ and $R$ is symmetric. This complement contains the
constants and has trace zero, since $C|_K$ has trace zero. Hence the
eigenvalues there are 14 once, 3 fourteen times and $-4$ fourteen
times. In particular

$$
 \lambda_2(A)=\max\{3,\lambda_2(C)\}.
$$

Consequently step 8 holds exactly when $\lambda_2(C)\le3$. Equivalently
$C|_K$ must have eigenvalues 3 and $-4$ of multiplicities 40 and 30.
This follows from $R|_K=(C-3I)(C+4I)|_K$ and the zero trace on $K$.
The [outer spectrum for a solution](https://arxiv.org/pdf/2610.16266#page=4)
is a necessary condition in the literature. Sufficiency here uses
the fixed parent incidences and step 7.

### A gap for failed completions

**Paper claim.** Under the same assumptions, if step 8 fails then

$$
 \lambda_2(C)\ \ge\ \frac{1+\sqrt{899/35}}{2}
 \ >\ \frac{91}{30}.
$$

Choose a nonzero column $r=Re_x$ and put $v=(C+4I)Pe_x$.
Both are in $K$, and $(C-3I)v=r$ since $R$ kills $K^\perp$.
Two local identities are

$$
 \|v\|^2=70/3,\qquad v^t r=2(t_x-5),
$$

where $t_x$ counts outer triangles at $x$. To see the first,
the diagonal of $(C+4I)^2$ is 28. Its part on $K^\perp$ has
constant diagonal $(16^2+6\cdot2^2+7\cdot4^2)/84=14/3$.
Indeed the three subspaces on $K^\perp$ are images under $D^t$
of the three parent spaces. Their projectors are invariant under
permuting the seven matched pairs and swapping their ends, a group
transitive on the outer labels. This uses no symmetry of $C$.
For the second identity, $R_{xx}=0$ and
$(CR)_{xx}=2t_x+12-24+2$. The last term follows from step 7 at
the two parents of $x$. The prescribed triples give $t_x\ge5$.

If $t_x>5$, the Rayleigh quotient of $v$ gives at least $3+3/35$.
Otherwise $v\perp r$. Put $`s=\|r\|^2`$.
As $r$ is integral with $Dr=0$, its entries sum to zero. Squared
norm two would require two equal columns of $D$, which are excluded
by the labels. Squared norm is even, so $s\ge4$. Each of the positive
and negative parts of $r$ has sum at most $s/2$ in absolute value
since $\sum_i |r_i|\le s$. As $C$ has entries zero or one,
$r^tCr\ge-s^2/2$.

On the orthonormal pair obtained by normalizing $v,r$, the compression
of $C$ has first diagonal entry 3, off-diagonal entry $\sqrt{3s/70}$
and second diagonal entry at least $-s/2$. Let
$\delta=\lambda_2(C)-3\ge0$. Both vectors are orthogonal to the
constants. The determinant test for this compression gives

$$
 \delta(3+\delta+s/2)\ge 3s/70.
$$

Dividing by $s$ and using $s\ge4$ yields
$\delta(5+\delta)\ge6/35$, as claimed. This gives a sufficient
threshold for a construction. It supplies no candidate attaining it.

### A determinant bound on the residual image

**Stronger paper criterion.** With the binary construction through
step 7, $\lambda_2(C)\le43/14$ implies $R=0$. In particular the
requested $91/30$ suffices. Here is the full argument.

Suppose $R\ne0$ and let $\delta=1/14$. Put $B=(C+4I)^2P$ and
$T_1=(C+4I)R$. Both vanish on $K^\perp$. On $K$ the assumed
bound gives $T_1\preceq\delta B$. By the local identities above
```math
 0\le (T_1)_{xx}=2(t_x-5)\le(70/3)\delta=5/3 .
```
Thus $T_1$ has zero diagonal. Each edge has its prescribed third
vertex, possibly a parent, so $R$ is nonnegative on edges. Since
$(CR)_{xx}=0$, it vanishes on edges.

Let $L=\mathop{\mathrm{im}} R$, with projector $Q$. For $r=Re_x$
let $`s_x=\|r\|^2`$. Call $x$ active if $s_x>0$ and let $n$ count
active sites. Put $v=(C+4I)Qe_x$. Then $(C-3I)v=r$ and
$v^tr=(T_1)_{xx}=0$. On active sites the determinant of the
compression of $(3+\delta)I-C$ to $v,r$ gives
```math
 s_x\le\delta\|v\|^2(3+\delta-r^tCr/s_x).
```
The incidence matrix $H_1$ of the 231 specified triangles satisfies
$H_1H_1^t=A+7I$. Hence $C\succeq-7I$, and $`\|v\|^2\le70/3`$
gives $s_x<17$. As above $s_x$ is even, at least four, and
$r^tCr\ge-s_x^2/2$. Consequently
```math
 a_x=\|v\|^2/49\ \ge\ f(s_x),\qquad f(s)=4s/(43+7s).
```

For $s_x\le8$ and $y$ in the support of $r$, the pair $xy$ is
a nonedge and $|R_{xy}|\le2$. With $b,s$ the overlap and signed
overlap [defined below](#a-reversible-change-of-variables),
```math
 B_{xy}=R_{xy}-14/15-7b_{xy}/10-7s_{xy}/6 .
```
Indeed expand $(C+4I)^2$ and subtract the contributions of the
three parent spaces. The correction after $R_{xy}$ lies between
$-7/3$ and zero since the two labels differ. The positive
semidefinite matrix $\delta B-T_1$ has constant diagonal $5/3$.
Therefore $|(T_1)_{xy}|\le\delta(70/3+13/3)<2$. Integrality gives
$|4r_y+(Cr)_y|\le1$. Each sign has mass at most four, so every
nonzero $r_y$ is a unit and has at least three neighbours of
opposite sign. This excludes $s_x=4$.

When $s_x=6$ the support induces $K_{3,3}$, since a same-sign edge
would violate that last inequality. Write $y,z,w$ for the three
positive sites and $U$ for the negative sites. The common neighbours
in $U$ give $R_{yz},R_{yw},R_{zw}\ge1$. If $s_y\le8$, then $x,z,w$
are positive sites of $Re_y$. Each sees at least three of at most
four negative sites, so at least one is common to all three. It is
outside $U$ because $x$ is nonadjacent to $U$. This gives
$R_{zw}\ge2$, hence $s_z,s_w\ge10$ by the unit property. If $s_y=6$,
all three negative sites are common and outside $U$, forcing
$R_{zw}\ge4$, impossible since the zero row sum would give
$s_z\ge16+4$. Thus every site of squared norm six has at least two
positive links to sites of squared norm at least ten, and none to
another site of squared norm six. A site $y$ of squared norm at
least ten with such a link already has two positive links to $z,w$
of squared norm different from six. Thus at most $s_y/2-2$ links
from $y$ go to sites of squared norm six.

Transfer $1/70$ from the higher value of $a_y$ along each such link
to the site of squared norm six. With $c=777/2500$ one has
$f(6)+2/70>c$, $f(8)>c$ and $f(s)-(s/2-2)/70>c$ on $[10,16]$
by concavity and the endpoints. Hence $a=\sum_x a_x\ge cn$.

Finally let $y=3-\lambda$ range over the shifted eigenvalues on $L$.
They satisfy $y\ge-1/14$ and $y\ne0,7$. We have
```math
 a=\sum_L(y-7)^2/49,\qquad
 b_1=\sum_L y^2/49\le5n/14.
```
Indeed $Qe_x=0$ at inactive sites and the diagonal of
$(3I-C)^2P$ is $21-(81+150+63)/84=35/2$. From
$\mathop{\mathrm{tr}}R=\mathop{\mathrm{tr}}CR=0$ one obtains
$\sum_L y=7b_1$, $\dim L=a+b_1$ and $\sum_L y(y-7)^2=0$.
Since $C$ preserves $L\cap\mathbb Z^{84}$, a full lattice in $L$,
the absolute determinant of $3I-C$ on $L$ is a positive integer.

Use the majorant
```math
 \log|y|\le p(y)=
 \log7+(y-7)/7+(y-7)^2(y/12-13/200).
```
For $y\ge39/50$ use the tangent at seven. For $0<y<39/50$,
replacing the square by 49 gives an affine lower bound for $p$
above the tangent to $\log y$ at $1/4$, by slope comparison and
$\log28>637/200$. On $[-1/14,0)$ the polynomial is increasing and
$p(-1/14)>\log(1/14)$ by $\log98>4.58$. Consequently
```math
 0\le\log|\det_L(3I-C)|\le
 a(\log7-837/200)+b_1\log7 .
```
Using $\log7<1.946$ gives $a<cn$, a contradiction. All three log
bounds follow by writing $\log7=3\log2-\log(8/7)$ and expanding
$\log u=2\sum_{j\ge0}t^{2j+1}/(2j+1)$ for $t=(u-1)/(u+1)$,
keeping six terms with tail at most $2t^{13}/(13(1-t^2))$.

For the [two-plane example](#two-fano-planes-give-steps-4-to-7)
the fixed count of 168 extra triangles gives
$\lambda_2(C)\ge3+6\cdot168/(84\cdot70/3)=123/35$ by taking
traces of $T_1\preceq(\lambda_2(C)-3)B$. The [binary Room lift](#a-lift-passing-the-126-within-cell-tests)
fails step 7. The [matching construction](#a-different-construction-using-perfect-matchings)
still requires the sign split and is subject to the 21-grid obstruction.
None supplies the required upper bound.

## Two Fano planes give steps 4 to 7

Label the axes by $i\in\mathbb Z/7$. Use the type $\alpha^i$ in
$\mathbb F_8$ with $\alpha^3=\alpha+1$, so the lines used to assign
the folded labels are the translates of $`\{0,1,3\}`$. In this cyclic
notation 0 denotes an axis. Orient a support $ij$ from $i$ to $j$
when $j-i$ belongs to $`Q=\{1,2,4\}`$. Write $ij(a,b)$ for the
vertex with signs $`a,b\in\{1,-1\}`$ in that order.

The translations and multiplications by $Q$ act transitively on the
21 directed supports. In each of the four rows below, translate all
indices by every residue. Each row partitions the supports. Indeed
each of the three lengths $1,2,4$ occurs once per row. Multiplication
by 2 takes each row to a cyclic rotation followed by translation.

| Family | First support | Second | Third | Use |
|---|---|---|---|---|
| $L_5$ | 01 | 15 | 50 | parent matchings |
| $L_3$ | 01 | 13 | 30 | opposite signs |
| $M_3$ | 01 | 52 | 46 | omitted axis 3 |
| $M_5$ | 01 | 24 | 63 | omitted axis 5 |

For $L_5$, at each signed parent $i^a$ of a line $`\{i,j,k\}`$,
pair $ij(a,b)$ with $ik(a,ab)$. The notation here lists $i$ first
regardless of orientation. The rule is symmetric in $j,k$ since
$a^2=1$. The three lines through $i$ partition the other six axes
into pairs. This defines fourteen perfect matchings of size six.

In the next three families the sign pairs below are in the order of
the displayed supports, with all signs free except as indicated.

* $L_3$ uses $(a,-b),(b,-c),(c,-a)$ with $abc=1$.
* $M_3$ uses $(a,-ab),(b,-bc),(c,-ca)$.
* $M_5$ uses $(a,ha),(b,hb),(c,hc)$ with $abc=1$ and $h=\pm1$.

Each entry gives a triple. There are $7(4+8+8)=140$ of them. The
rules are invariant under cyclic rotation. Prescribing one vertex
leaves respectively one, two and two triples. In each family two
vertices of a triple determine the signs of the third. The two
line systems have distinct lines through each support. The disjoint
partners in $M_3,M_5$ are distinct as seen at 01. Thus no edge is
repeated. In particular there are no internal cell edges. There
are seven specified triangles at each vertex and the degree is 14.

**Step 7.** At $01(a,b)$ the two matching neighbours use the two
given signs and both have sign $ab$ on axis 5. The other two
members of its $L_3$ triple use opposite parent signs on axes 0,1
and opposite signs to one another on 3. In $M_3$ the first sign
on 52 is $-ab$ in both triples. Its second sign varies, as do
both signs on 46. In $M_5$ the two triples give both signs once
on each of 2,4,6,3. Hence both signs occur once on axes 0,1 and
twice on each remaining axis. Transitivity proves the assertion.

**Step 8 fails.** The vertices $01(+,+)$ and $01(-,-)$ have the same
two neighbours in 52 and the same two in each of 24 and 63. Their
other neighbours are disjoint. They have six common neighbours.

The [fixed construction](../experiments/outer_triangles.py) builds
the folded labels and these triples directly. It checks the integer
matrix residual on all rows, with no search over constructions.
It gives 693 edges and 168 triangles in addition to the 231 specified.
Of the 3,486 unordered pairs of distinct outer vertices, 2,226 fail
step 8. This is a fixed-example diagnostic outside Lean.
Run from the repository root with

~~~sh
uv run --no-project --with numpy python -B conway-99/experiments/outer_triangles.py
~~~

### A constraint independent of signs

Let $e_A$ count the edges internal to $B_A$, and $k_A(x)$ the number
of neighbours of $x$ in $B_A$, for outer $x$. Counting common
neighbours of the six pairs in $B_A$ forces

$$
 \sum_x\binom{k_A(x)}2=8-e_A .
$$

Indeed the six pairs require $12-e_A$ common neighbours counted
with multiplicity. Four come from signed parents. The construction
has $e_A=0$ and four other cells sending two contacts per vertex
to $B_A$. They alone contribute 16. Thus changing only the signs of
the triples, while retaining those contact counts, cannot work.

**At least 105 edges must be replaced.** This applies to every
completion retaining the 189 prescribed edges, even if the triangle
partition changes. In a cell, the two opposite pairs each have
six common neighbours instead of two. Two further pairs keep the
first sign and change the second. Each has one common parent and
two common neighbours in the preceding cell of $M_3$ (46 for 01),
where the first sign of the original vertex fixes the sign product.
They require at most two common neighbours each. Thus the original
excess is at least $2\cdot4+2\cdot1=10$ per cell.

Deleting one original outer edge $xz$ can destroy at most one common
neighbour for pairs in the cell of $x$ and at most one in the cell of
$z$. Indeed each end has at most two contacts in the other cell,
including the edge itself. It affects no other within-cell pair.
Insertions cannot decrease any common-neighbour count. Consequently
at least $21\cdot10/2=105$ original outer edges must be deleted.
The same number must be inserted since both graphs have degree 14.

## A different construction using perfect matchings

For this construction, match the points at parent $a$ by flipping
the other sign. Each cell now contains a four-cycle. Each support with
the root and its four directions gives a grid.

Use the design idea of [Horton, A hyperfactorization of order 8,
index 2](https://unbscholar.dspace.lib.unb.ca/server/api/core/bitstreams/70c32503-bd00-407c-b545-1aa2ee60a76b/content#page=2).
The following binary construction gives the required multiplicities
directly. Include zero as an eighth point. Give each pair its nonzero
sum as colour. Give a perfect matching of the eight points multiplicity
two if all four colours agree, one if all four colours are distinct,
and zero otherwise.

Every two disjoint pairs occur together twice. For pairs of equal
colour the remaining four points are invariant under translation by
that colour, giving exactly one monochromatic completion. For distinct
colours $s,t$, exactly one pair of colour $s$ remains, since the pair
of colour $t$ meets two different $s$-pairs. Its complement has colour
$t$ by summing all eight points. This completion is discarded. The
other two completions have four distinct colours since the last two
colours sum to $s+t\ne0$.

Remove the pair containing zero from each occurrence. This gives
$105\cdot 2/3=70$ triples of disjoint supports counted with multiplicity.
For each support $A$ make a graph on the ten supports disjoint from it,
joining $B,C$ once per occurrence of $ABC$. This graph is 2-regular.
It has a doubled edge from the unique monochromatic matching through
$A$. The rest is an eight-cycle. Indeed it is simple, and the graph
of disjoint pairs on five points has no triangles or four-cycles.
Three disjoint pairs need six points and two distinct pairs have at
most one common disjoint pair on five points.

Alternately colour the edges of these two even cycles by a bit,
independently at each $A$. Thus an occurrence $t=ABC$ gets one bit
$b_A(t)$ at each of its three supports. In each cell identify the four
sign choices with two bits, using any bijection. For each occurrence
put in the two triangles

$$
 ((A,b_A(t),v),(B,b_B(t),v),(C,b_C(t),v)),\qquad v\in\{0,1\}.
$$

This specifies all 140 triples. Between any two disjoint supports
the two occurrences use opposite bits at both ends, hence give a
perfect matching. Each vertex sees one neighbour in each of ten
disjoint cells and lies in five triples. No edges are repeated.

This proves steps 4 to 6. The four contacts at each outside axis
still need a two-two sign split for step 7. The following obstruction
holds even if this split is achieved.

## Excluding 21 grids at a root

**Claim on paper.** If the graph satisfies all the Conway conditions,
no root has 21 grids. In particular no choice of the 140 outer
triangles can complete the choice of parent matchings in the perfect
matching construction above.

### Transport between four-element cells

Suppose all 21 cells form grids with the root and their parents.
A grid has 90 outgoing edges. Every exterior vertex has at most
one contact since all pairs in the grid already have their full
common-neighbour counts. Hence every exterior vertex has exactly one.
Consequently intersecting distinct supports have no edges between
their cells. Disjoint supports $A,B$ are connected by a bijection
$f_{AB}:B_A\to B_B$ with inverse $f_{BA}$. This is a permutation
cover of the disjointness graph on pairs, with the internal four-cycles
added separately. Compare [Gross and Tucker](https://www.sciencedirect.com/science/article/pii/0012365X77901315).

Write $q_A$ for the involution exchanging opposite corners in $B_A$.
For fixed disjoint $A,B$, take the three supports $C$ disjoint from
both and form the return permutations on $B_A$

$$
 h_C=f_{BA}f_{CB}f_{AC},\qquad s=f_{BA}q_B f_{AB}.
$$

For each $x\in B_A$ one has the multiset equality

$$
 \{h_C(x):C\}=\{x,q_Ax,sx\}.
$$

Indeed the common neighbours of $x$ and $f_{AB}(y)$ inside the two
cells contribute $2-2[x=y]-[y=q_Ax]-[y=sx]$. There is no common
parent. Subtract this from $2-[x=y]$.

Write $n(ABC)$ for the number of triangles on the three cells. This
is the fixed point count of $h_C$. Its values are $0,2,4$. A permutation
of four points cannot fix exactly three. One fixed point would require
a three-cycle, whose edges cannot lie in the union of two matchings.
For each $AB$ the counts sum to four. Thus either a single triple
has count four or two triples have count two. In the latter situation
the two permutations are transpositions with complementary fixed pairs.
Their product $r$ pairs all four points and equals $q_A$ or $s$,
since a transposed pair determines the whole pairing. The third
permutation is the other one of $q_A,s$, deleting one copy of $r$
from this two-element multiset.

### Two factorizations at every support

Append an auxiliary point $\infty$ to the seven axes. Extend $ABC$
to a perfect matching of the eight points by pairing the unused axis
with $\infty$. Give this matching weight $n(ABC)/2$. Every pair of
disjoint edges has total weight two. For two finite edges this was
just shown. For a finite $A$ the incident weight totals ten by
summing over its ten disjoint finite partners and dividing by two.
At each outside axis $i$ the four finite pairs through $i$ avoiding
$A$ account for eight. The other two use $i\infty$.

Fix $A$. On the ten pairs of the other five finite axes, join $B,C$
with multiplicity $n(ABC)/2$. This gives a 2-regular graph. On each
simple cycle the fixed pairs in $B_A$ alternate between two
complementary pairs, as the two incident transpositions at each
support $B$ have complementary fixed pairs. Thus every cycle is
even. Splitting alternately gives two perfect matchings on the ten
pairs. Each yields a one-factorization of the complete graph on the
six points outside $A$, using $\infty$ and the unused axis at each
factor. Each finite axis occurs in four finite pairs in different
factors, so it is unused exactly once.

Recall the [one-factorization property of $`K_6`$](https://linear.pugetsound.edu/eagts/section-19.html).
Each factor occurs in two factorizations and any two distinct
factorizations share exactly one factor. For a short proof, two
edge-disjoint perfect matchings form a six-cycle. The complement
is a triangular prism whose decomposition into three perfect matchings
is unique. Each of the three matchings must use one joining edge
because each must use an edge of each triangular face. A fixed
matching has eight disjoint partners, giving $8/4=2$ factorizations
through it. There are $15\cdot2/5=6$ factorizations. Two can share
at most one factor, and the 15 factors account for all 15 pairs.

The two factorizations at $A$ cannot coincide. Otherwise choose a
finite support $A'$ meeting $A$ in one point. Identify their two
six-point complements by fixing their five common points. One
factorization at $A'$ must share a factor with the repeated one at
$A$, allowing also equality. Two edges of that factor are on the
five common points. The factors extended by $A$ already supply
weight two for this pair of edges. Extension by $A'$ contributes
again, impossibly, since $A$ and $A'$ intersect.

Consequently at $A$ there is exactly one doubled edge. The other
eight vertices form an eight-cycle, by the same girth argument as
in the construction. All the count-two triples through $A$ therefore
give the same partition of $B_A$ into two pairs, represented by an
involution $r_A$. On such a triple the edge maps carry these pairings
to one another, because the two actual triangles identify the two
fixed points at each end and the remaining two points are the
complement.

### The pairing must be opposition

Call the eight vertices on the cycle at $A$ its cycle neighbours.
Assume $r_A\ne q_A$. For each cycle neighbour $B$ the two count-two
triples at $AB$ force

$$
 f_{BA}q_Bf_{AB}=r_A,\qquad r_B=q_B .
$$

The remaining return at $AB$ is $q_A$. Among the eight cycle
neighbours there are two, $B,C$, disjoint from each other but not
consecutive on the cycle. Indeed the graph on all ten pairs has
15 edges. Eight are on the cycle, one joins the two omitted vertices,
and four run from the omitted vertices to the cycle. Two edges remain.

On $ABC$ the return at $A$ is $q_A$. Conjugating around this triangle,
the return at $B$ is $f_{AB}q_Af_{BA}$, different from $q_B$.
Yet $f_{BC}$ transports $q_B$ to $q_C$. To see this, both are the
transports of $r_A$ along $AB,AC$, and $q_A$ commutes with $r_A$
as any two perfect pairings of four points commute. The multiset
identity at $BC$ now permits only the identity or $q_B$ pointwise.
The return at $B$ is fixed-point-free, so it must be $q_B$. This
contradiction gives $r_A=q_A$ at every support.

It follows that each edge on a count-two triple preserves opposition.
For an edge $AB$ on a count-four triple $ABC$, choose a different
common disjoint support $D$. Both $AD$ and $BD$ are on count-two
triples, since the doubled edge is unique at each endpoint. The return
at $A$ around $ADB$ has no fixed points. Apply the multiset identity
at $AD$. Its two pairings agree, so that return is $q_A$. Composing
the maps shows $AB$ also preserves opposition.

### Contradiction on intersecting supports

Take supports $A,B$ sharing one axis. Fix $x\in B_A$ and opposite
vertices $y,q_By\in B_B$. The two nonedges from $x$ require a total
of four common neighbours counted with multiplicity. Exactly one
comes from the shared axis. The other three must come from the six
cells indexed by pairs on the remaining four axes.

For such a cell $C$ the contribution is one if the images of $x,y$
in $C$ lie in the same opposite pair and zero otherwise. Pair $C$
with its complementary support $D$ on the four axes. All edge maps
preserve opposition, and every triangular return preserves each
opposite pair setwise by the multiset identity. The tests in $C,D$
therefore agree. The sum must be even, contradicting three.

This last parity test is also in the [earlier matching argument](graph_families.md#a-restriction-on-the-matchings).
The preceding steps force its hypothesis.

By the [missing-grid identity](derivations/triangle_columns.md#missing-grids-at-a-root)
the missing pairs form a graph with no vertex of degree one and no
odd cycle component. A nonempty such graph has at least four edges.
Together the paper arguments therefore give at most 17 grids at a
root. This is a local bound and gives no improvement of the reported
global grid count.

## Changing the counts between cells

The following calculation uses an extra hypothesis. Suppose that
every $x\in B_A$ has the same number $Q_{AB}$ of neighbours in $B_B$.
This is equitability of the 21 cells, a finer partition than the
[seven blocks](cube_algebras.md#neighbour-sums-on-the-seven-blocks).
The two-Fano-plane example has this property. The unrestricted
problem allows inequitable cells.

Let $W$ be the $7\times21$ zero-one incidence matrix of axes against
supports. Step 7 summed over signs and step 8 summed over target
cells give, respectively,

$$
 WQ=4J-2W,\qquad Q^2+Q=12I+8J-2W^tW .
$$

Indeed, for each target cell there are four vertices, and each
parent on an axis in that cell occurs twice. All cells have equal
size, so $Q$ is symmetric. Each row has sum 12. The second equation
on its diagonal forces $Q_{AA}$ even. At most two internal neighbours
are possible by step 7, so this number is zero or two.

### A root lattice and a skew Room square

Put $Q_0=3I+J-W^tW$. This is twice the identity plus disjointness
adjacency. It satisfies both equations since $WW^t=5I+J$. Write
$R=Q_0-Q$. Then $WR=0$ and $R$ has row sum zero. Thus $Q_0R=3R$,
and subtracting the quadratic equations gives

$$
 R^2=7R,\qquad R_{AA}\in\{0,2\}.
$$

If $R=0$, all cells have internal degree two. A neighbour reversing
both signs would exhaust the opposite signs on both axes, making
a second internal neighbour impossible. Hence both single flips occur,
giving the excluded case of 21 grids.

Otherwise $R$ is a positive semidefinite integral Gram matrix of
rank at most six, by $7\mathop{\mathrm{rank}}R=\mathop{\mathrm{tr}}R\le42$.
Its nonzero vectors $v_A$ generate a root lattice $L$. On their span
the sum of the operators $v_Av_A^t$ is $7I$, so $7L^*\subseteq L$.
The determinant of $L$ must be a power of seven. By the
[classification and determinants of root lattices](https://www.math.rwth-aachen.de/homes/Gabriele.Nebe/talks/lat1op.pdf#page=10)
the only possibility in ranks one through six is $A_6$. The determinants
for $A_n,D_n,E_6$ are $n+1,4,3$ respectively.

All 21 vectors therefore have squared length two. Write them as
$e_i-e_j$ on seven symbols. Their outer products sum to $7I-J$
in the ambient seven coordinates. The off-diagonal entries show that
each unordered pair $ij$ occurs once. The zero sum of the vectors
orients these pairs as a regular tournament. Place the support $A$
in position $(i,j)$ if $v_A=e_i-e_j$.

Two supports in a row or column are disjoint, since their inner product
is one and $Q$ is nonnegative. They form three disjoint pairs covering
six axes. The same axis is omitted by row $i$ and column $i$, since
$WR=0$ implies that the vectors containing any fixed input axis sum
to zero. Every axis occurs six times among the supports, so the omitted
axes are all distinct. Fill each diagonal slot with the omitted axis
paired with $\infty$. This is a skew Room square of side seven.

### A solution of both summed equations

Use the cyclic starter $15,23,46$ over $\mathbb Z/7$. Translate it
by $i$ for row $i$ and place pair $xy$ in column $(x+y)/2$. The
three differences of column and row are $3,6,5$, one of each
opposite pair of nonzero residues. Each row omits $i$ and each
column omits its midpoint. This is the skew Room construction,
up to the choice of column order. Compare
[Handbook of Finite Fields, Example 14.7.73](https://cpb-us-w2.wpmucdn.com/sites.udel.edu/dist/d/5653/files/2017/02/RamanujanChapterHFiniteFields-wog9la.pdf#page=82).

Take the Gram matrix of the resulting $e_i-e_j$ and set $Q=Q_0-R$.
The outer product sum and the row and column incidences verify
$R^2=7R$ and $WR=0$ directly. Thus both summed equations hold.
For support 01 the positive entries are

* One for $12,23,34,45,56,60,13,30$.
* Two for $52,46$.

Translation and multiplication by $1,2,4$ give every row. The
two doubled cells now account for exactly eight repeated contacts,
as required. This is an unsigned quotient. It does not specify the
individual edges.

### Restrictions on the four by four blocks

For cells with quotient entry one the block must be a permutation.
For entry two it is a simple 2-regular bipartite graph on four plus
four vertices. At a fixed cell the two doubled blocks must supply
all the outer common neighbours for pairs within that cell. Thus
each opposite pair needs two and each adjacent pair of sign choices
needs one. Here adjacent sign choices differ in one sign, and the
vertices of the cell are independent in the proposed graph.

If one doubled block is two four-cycles, the two pairs with identical
neighbour sets must be the opposite pairs. The other block must be
an eight-cycle whose four consecutive pairs on this side are the
four single flips. If both blocks are eight-cycles, each contributes
four distinct pairs. Both must include the two opposite pairs, and
they must use complementary single flips. In particular putting two
copies of the opposite-pair construction at a cell is impossible.

The outstanding problem in this family is the simultaneous choice
of these blocks and the permutation blocks. Let $D$ be the fixed
parent incidence matrix, $T$ the parent matching and $C$ the outer
adjacency matrix assembled from the blocks. The required unsummed
equalities are

$$
 DC=2J-D-TD,\qquad C^2+C=12I+2J-D^tD.
$$

The quotient calculation alone establishes neither unsummed condition.
There is no argument requiring every possible completion to have
an equitable 21-cell partition.

### A lift passing the 126 within-cell tests

Use the signs and oriented supports of the two-plane construction.
At the parents use the lines $L_3$ and match $ij(a,b)$ with
$ik(a,-ab)$ at $i^a$. For each length $`d\in\{1,2,4\}`$ put
$E_i=(i,i+d)$. The one-contact blocks at this length form a
complete graph on its seven cells. Use the triples of supports

$$
 E_i,\ E_{i+d},\ E_{i+3d}.
$$

Each pair occurs once by the six nonzero differences of $`\{0,1,3\}`$.
For each triple, insert the four triangles with signs
$(a,b),(-b,ab),(ab,-a)$. Each map is bijective and consecutive
supports use opposite signs on their common axis.

The two-contact blocks form seven triangles of supports, the translates
of $(E,F,G)=(01,52,46)$. For each $u,v=\pm1$ insert the two triangles

```math
 (E(u,u), F(uv,uv), G(u,v)),
```
```math
 (E(uv,-uv), F(v,-v), G(u,v)).
```

The first two cells are joined by two complete bipartite graphs on
two plus two points, grouped by sign product. For fixed $G(u,v)$ the
two neighbours in $E$ are indexed by $u,uv$ in the two product
classes. In $F$ they are indexed by $uv,v$. All four choices occur
once on either side. Thus the blocks with $G$ are eight-cycles.
In $G$ an opposite pair shares its $uv$ label twice and a single flip
shares just one of $u,v$. These are exactly the three within-cell
tests on $E,F,G$, with six vertex pairs per test. There are
$21\cdot4+7\cdot8=140$ outer triangles in the partition.

The fixed check gives zero errors on all $21\cdot6=126$ within-cell
pairs, and zero outer residual when summed in each target cell.
Step 7 fails on 252 of the $14\cdot84$ parent pairs. Step 8 still
fails between different cells.

### Why changing the signs of this lift cannot finish it

Keep the cyclic quotient and the displayed support triples, including
four triangles over each triple in one length and eight over each
triple of doubled blocks. Allow arbitrary signs consistent with a
partition of edges. Suppose all the common-neighbour conditions hold.

At any vertex in 01 its neighbours in 45 and 56 lie with it in a
triangle by the same-length triple based at 45. They must have
opposite signs at 5. Otherwise their edge already has a second
common neighbour at that parent. The only other contacts at 5
are the two in 52. Step 7 forces those two to have different first
signs as well. Translation and multiplication by $`\{1,2,4\}`$
carry this requirement to each directed transition
$E\to F\to G\to E$ in the doubled triples. This uses the symmetry
of the prescribed supports only.

If one doubled block consists of two four-cycles, at each end the
other doubled block must be an eight-cycle supplying all four single
flips. At one of the two ends this eight-cycle is the incoming
transition. Two of its single flips preserve the first sign. This
contradicts the preceding requirement.

All three blocks would therefore be eight-cycles. Let $U_{EF}$ be
the four by four matrix of one block, rows in $E$, columns in $F$,
and define $U_{FG},U_{GE}$ accordingly. In each cell use the
orthonormal basis given by the four functions $1,a,b,ab$ divided
by two. Each block acts by 2 on constants. On the other three
coordinates it has a single zero row and a single zero column,
and its remaining two by two matrix has entries $\pm1$.
Indeed, opposite rows in an eight-cycle have complementary supports.
The sign function constant on each of these opposite row pairs is
the left null direction, and likewise on the right. Each of the
other two sign functions on the columns sums to zero on two rows
and to $2,-2$ on the other two. Expansion on the row signs gives
the asserted coefficients.

At each cell the two omitted directions are distinct because the
two cycles omit complementary single flips. Hence in the trace of
the product on contrasts exactly one term survives, with value
$\pm1$. The number of actual triangles across $E,F,G$ is therefore

$$
 \mathop{\mathrm{tr}}(U_{EF}U_{FG}U_{GE})=8\pm1.
$$

Seven cannot supply the specified eight triangles. Nine would put
an additional triangle on an already covered edge. This excludes the
entire prescribed support-triple pattern. The next argument removes
the hypothesis on the support triples.

## Obstruction for the cyclic Room square

**Paper argument, unverified in Lean.** Fix the equitable quotient
constructed from the [cyclic starter](#a-solution-of-both-summed-equations).
No choice of the individual edges satisfies step 8. This includes lifts
with arbitrary signs and arbitrary triangle placements. The cyclic
symmetries below act only on the quotient.

There are $21\cdot8/2=84$ permutation blocks and $21\cdot2/2=21$
doubled blocks, counted without their transposes. Write $H$ for an
eight-cycle and $K$ for two disjoint four-cycles. A labelled doubled
block has $4!^2/8=72$ choices of type $H$ and $3^2\cdot2=18$ of type
$K$. Before the unsummed tests there are $24^{84}90^{21}$ assignments.
We use two partitions of the cells instead of testing assignments.

* The translates of $M=(01,52,46)$ are seven triangles of doubled blocks.
* The translates of $L=(01,13,30)$ are seven triangles of permutation
  blocks. Their edges are exactly the permutation blocks joining
  supports of different lengths.

These assertions follow from the row at 01 by translation and
multiplication by $1,2,4$. In each triple the three lengths are distinct.

### Fourteen marked cells

The within-cell tests allow at most one $K$ in each $M$ triangle.
If there is none, the contrast trace computed above gives seven or
nine triangles of vertices across its three cells. Nine violate the
unique triangle condition on the eight edges of any one block.
Seven must be edge-disjoint. Removing them from the three blocks
leaves three edges and every degree even, since each initial degree
was four. Those edges form an eighth triangle, a contradiction.

Thus each $M$ triangle has exactly one $K$. At either end of $K$,
the rows with identical neighbours are the pairs of opposite sign
choices. The other incident block is $H$ and its complementary rows
are those same pairs. In the basis $1,a,b,ab$ divided by two, the
contrast part of $K$ is supported only on the $ab$ coordinate at
both ends. The adjacent $H$ annihilates this coordinate at the
common end. Hence the trace of the triple product is exactly eight
from constants alone. Every doubled edge belongs to a triangle
inside its $M$ triple and cannot belong to another triangle.

Mark the two end cells of every $K$. This gives exactly 14 marks.

### The equation on an edge of L

Take $A=01$, $B=13$, $Z=30$. The common outer neighbour cells
of $A,B$ are exactly $Z,46,45$. The paths through 46 and 45 use
respectively the doubled blocks at $A$ and at $B$. Each endpoint
of an $L$ edge therefore singles out one incident doubled block.
The other $L$ edge at $A$, towards 30, singles out 52 instead of
46. Affine symmetry gives the same bijection at every cell.
Consequently each marked cell contributes exactly one incidence
of type $K$ among the two edges of its $L$ triangle.

Identify the four vertices of $B$ with those of $A$ by their
permutation block, so that this block becomes $I$. Let $x_i,y_i$
be the two signs on the shared axis at the matched pair $i$.
Put $N_{ij}=[x_i=y_j]$. Write $F$ for the permutation matrix of
two-step paths through $Z$, with rows at $A$ and columns at $B$
in this identification. Its trace $t$ counts triangles across
$A,B,Z$ and is independent of which edge was selected.

Let $V,W$ be the path matrices through 46 and 45. Each is a doubled
block with a permutation acting at the other end. Each has zero
diagonal, since a diagonal entry would give a second triangle on a
doubled edge. Both have row and column sums two. Thus

$$
 V=J-I-S,\qquad W=J-I-T
$$

for derangement matrices $S,T$ of order four. Step 8 on this
block gives $I+F+V+W+N=2J$, or

$$
 S+T=F+N-I. \tag{1}
$$

We use two properties of this representation.

* A $K$ at the $A$ end makes $S$ the permutation interchanging
  opposite sign choices. Indeed the equal rows of $V$ omit their
  two diagonal positions and have weight two. In particular $S$
  reverses $x$. For $H$, $S$ must be a four-cycle, since two
  transpositions would give two pairs of equal rows. The same
  statements hold for $T$ at $B$ using columns and $y$.
* At a marked cell the other block, of type $H$, has the two
  opposite sign choices as complementary rows. Its left nullspace
  is spanned by the sign product $ab$, by the contrast computation
  above. Column permutation preserves that nullspace. The
  corresponding assertion at the column end uses the right
  nullspace.

### Each L triangle has zero or three marks

The diagonal of (1) gives $F_{ii}=1-[x_i=y_i]$. Both sign vectors
are balanced, so $t$ is zero, two or four.

**If $`t=0`$**, then $x=y$ and $N=I+D_x$, where $D_x$ swaps the
two positions in each sign class. If the incidence at $A$ were
$K$, then $S$ would reverse $x$ and have support disjoint from
$D_x$. Equation (1) forces $F=S$ and $T=D_x$. This is impossible.
An $H$ at $B$ gives a four-cycle, while a $K$ reverses $y=x$.
The same reasoning applies to either end of every edge, so there
are no marks.

**If $`t=4`$**, then $F=I$, $y=-x$ and $S+T=N$. Both permutations
interchange the two sign classes of $x$. In particular $x^tV=0$
and $Wy=0$. A marked cell has an $H$ incidence on one of its
two $L$ edges. At that incidence the null direction would have
to be both the shared coordinate sign and the product of the
two signs. These functions are orthogonal. Again there are no marks.

**If $`t=2`$**, label the four positions $i,j,k,l$ by the respective
values $(+,-),(-,+),(+,+),(-,-)$ of $(x,y)$. Balance forces each
once. Then $F$ fixes $i,j$ and interchanges $k,l$. The row supports
of $F+N-I$ in order are

$$
 \{j,k\},\quad\{i,l\},\quad\{j,l\},\quad\{i,k\}.
$$

This bipartite graph is one eight-cycle. Its two alternating
matchings are unique up to exchange and are the permutations
$`(i\,j)(k\,l)`$ and $`(i\,k\,j\,l)`$, read from row to column.
Thus precisely one end of each edge has type $K$. This gives
three marks on the triple, since no cell contributes twice.

Summing over the seven $L$ triangles makes the number of marks
divisible by three, contrary to 14. This excludes the specified
quotient. The argument does not assume that the full graph has
any automorphisms. Equitability of the 21 cells at a root is an
additional restriction beyond the folded-cube labelling.

## Cell totals without equitability

**Paper argument, unverified in Lean.** The following necessary
conditions apply at every root, including in an asymmetric graph.
Let $G$ be the $84\times21$ matrix of cell indicators. Keep the
axis incidence $W$ and $Q_0=3I+J-W^tW$ from the quotient calculation.
Use the average counts and their deviations

$$
 Q=\tfrac14G^tCG,\qquad E=CG-GQ,\qquad B=4Q_0-G^tCG.
$$

Here $B$ is a symmetric integer matrix. The diagonal of $G^tCG$
counts internal edges twice. The sum of the two signed parent
rows for each axis in step 7 gives $WQ=4J-2W$, so $WB=0$.
Since $G^tG=4I$ and $G^tE=0$, compressing step 8 by $G$ gives

$$
 Q^2+Q+\tfrac14 E^tE=12I+8J-2W^tW.
$$

Indeed $DG$ has two copies of each row of $2W$. The right side
is $Q_0^2+Q_0$. As $WB=0$ also implies $JB=0$, we have
$Q_0B=BQ_0=3B$. Substituting $Q=Q_0-B/4$ yields

$$
 \boxed{28B-B^2=4E^tE}.
$$

In particular $0\preceq B\preceq28I$ over the reals. Equality
$B^2=28B$ holds exactly for an equitable partition. Thus even
prescribing only the aggregate edge counts of the cyclic Room
square forces equitability, and the preceding obstruction applies.

For any $u\in\mathbb Z^{21}$ take $r_A$ to be the least nonnegative
residue of $-(Bu)_A$ modulo four. Then

$$
 u^t(28B-B^2)u-\sum_A r_A(4-r_A)\ \in\ 8\mathbb Z_{\ge0}.
$$

In cell $A$ the four entries of $CGu$ are integers of sum
$s=((4Q_0-B)u)_A$. Four times the sum of their squared deviations
from $s/4$ is $4\sum_i z_i^2-s^2$, minimized when the four integers
$z_i$ differ by at most one. That minimum is $r_A(4-r_A)$.
The excess is divisible by eight since $\sum_i z_i^2\equiv s\bmod 2$.
This tests totals alone, including combinations of columns.

### Size of the remaining data

Set aside the seven supports on a Hamilton cycle of the axes. Their
seven columns of $W$ form an invertible matrix over the rationals,
since a vector alternating in sign around an odd cycle is zero.
By $WB=0$ and symmetry, the principal submatrix on the other 14
supports determines all of $B$. This gives at most 105 independent
integer entries before the quadratic conditions.

* Each diagonal $8-2e_A$ belongs to $`\{0,2,4,6,8\}`$, by positivity
  and the nonnegative internal edge count $e_A$.
* For distinct intersecting supports $A,B'$ the entry $-B_{AB'}$
  counts edges between cells. At each axis the four retained
  supports through it give six such counts of total at most 16.
  Indeed $WB=0$ bounds the sum incident to each of the four by
  its diagonal, at most eight. Each of the six counts occurs twice.
* The remaining $\binom{14}2-7\cdot6=49$ off-diagonal entries are
  between disjoint supports. They lie between $-8$ by positive
  semidefiniteness and $4$ by nonnegativity of edge counts.

Thus a loose upper bound on the number of possible aggregate
matrices is $5^{14}\binom{22}{6}^7 13^{49}$, about $3.01\cdot10^{98}$.
This counts neither surviving matrices nor individual graphs.
The unresolved step is to realize the deviations and the individual
binary blocks simultaneously with the unsummed equations. The
variance identity alone supplies no bound on the cost of doing so.

## Fermionic one-particle matrices

**Paper arguments, unverified in Lean.** The target is still a binary
completion, with no restrictions on its automorphisms. First allow
real symmetric weights and retain the linear equation of step 7.
This relaxation drops the prescribed outer triangle decomposition.
It will be recovered if the inverse gives a graph satisfying both
matrix equations. All matrices here are real.

### A reversible change of variables

Let $P$ project onto $K=\ker D$ as [above](#what-step-7-already-forces).
For labels $x,y$ write $b_{xy}$ for the size of the intersection of
their supports and $s_{xy}$ for the sum of products of the two signs
over the shared axes. Put

$$
 H_{xy}=(2-b_{xy})/10,\qquad
 F_{xy}=3[x=y]+(1-b_{xy})/4-s_{xy}/8.
$$

The projectors on constants, the other pair sums and the pair
differences in the row space of $D$ are respectively $J/84$,
$(b-4J/7)/20$ and $s/24$. This follows by normalizing the images
of the three parent spaces using $DD^t=11I+J-T$. Consequently
$H$ acts by $12,-2,0$ on them and kills $K$, and $F=H+3P$.
Step 7 fixes precisely the action of $C$ on $K^\perp$. Hence it
is equivalent for symmetric matrices to the following parametrization.

$$
 \Gamma=(F-C)/7,\qquad \Gamma=P\Gamma P,\qquad C=F-7\Gamma.
$$

Every inverse has row sum 12. The hollow condition on $C$ becomes
$\Gamma_{xx}=5/14$, so $\mathop{\mathrm{tr}}\Gamma=30$. The error of
step 8 is exactly

$$
 C^2+C-12I-2J+D^tD=49(\Gamma^2-\Gamma).
$$

Indeed both sides vanish on $K^\perp$, and on $K$ the left hand
side is $(C-3I)(C+4I)$. For an existing graph $\Gamma$ is the last
of the [five projectors in SecondNeighborhood.lean](../lean/Conway99/SecondNeighborhood.lean#L337).

On the 70-dimensional space $K$, a real rank-30 orthogonal projector
is the one-particle density matrix of a Slater determinant of 30
fermions. Wedge an orthonormal basis of its image to construct the
state. The 84 site labels are ambient coordinates, with 14 modes
excluded. A general step 7 matrix is only a candidate density matrix.
The [occupation bounds](https://arxiv.org/pdf/1603.04634#page=3)
are $0\preceq\Gamma\preceq P$. For binary hollow $C$ the error above
has zero diagonal. Thus the occupation bounds alone would imply
zero error, since a negative semidefinite matrix of trace zero vanishes.

In the reverse direction, **a Conway graph exists if and only if**
there is a real rank-30 projector supported on $K$ with

$$
 (F_{xy}-1)/7\le\Gamma_{xy}\le F_{xy}/7
 \qquad\text{for all }x,y.
$$

These are entrywise bounds, including the diagonal. Indeed
$0\le C_{xy}\le1$ and $\mathop{\mathrm{tr}}C=210-7\cdot30=0$ force
zero diagonal. The diagonal of step 8 gives $\sum_y C_{xy}^2=12$.
Since $\sum_y C_{xy}=12$, every entry equals its square. The
prescribed 189 edges and this binary matrix now give the required
graph. The converse follows by the same formulas. In particular
this criterion includes inequitable partitions.

### What a prescribed subsystem determines

Put $U=G/2$ for the normalized cell indicators. The matrix from
[cell totals](#cell-totals-without-equitability) has a direct
interpretation as a restriction of the one-particle matrix.

$$
 U^t\Gamma U=B/28,\qquad
 (I-UU^t)\Gamma U=-E/14 .
$$

Indeed $U^t F U=Q_0$ and $FU=UQ_0$. Thus the earlier variance identity
is the upper left block of the projection equation. The subspace
$U\ker W$ has dimension 14 inside $K$. Its orthogonal complement
in $K$ consists of the 56 within-cell contrasts left after removing
the seven signed parent directions.

Every $S=B/28$ with $0\preceq S\preceq I$ and $WS=0$ admits a
rank-30 projection extension in $K$ **before imposing the entry bounds
or the site diagonal**. For an orthonormal eigenbasis $u_j$ of
$S$ on $\ker W$, choose 14 orthonormal vectors $v_j$ in the
56-dimensional complement. Occupy the 14 orbitals

$$
 \sqrt{\sigma_j}\,Uu_j+\sqrt{1-\sigma_j}\,v_j
$$

and 16 more orthonormal complement vectors perpendicular to the
$v_j$. This constructs the required compression by direct multiplication.
It also explains why solving a spectral marginal problem alone
cannot settle the lifting question.

There is a second, physically distinct restriction. Fill the $-4$
eigenspace of the full 99-site matrix $A$, using the [free-fermion
correlation matrix on a distance shell](https://arxiv.org/pdf/2008.04925#page=7).
For any rank-30 solution of the projection equation the full
rank-44 projector is $(3I-A+J/9)/7$. Its principal block on the
84 outer sites is $\Gamma$ on $K$, and acts on the three fixed
parent spaces by $1/21,5/7,3/7$ respectively. This follows by
substitution of $12,-2,0$ for the action of $C$ there. Consequently
the restricted correlation spectrum, with multiplicities, is

$$
 1^{(30)},\quad 0^{(40)},\quad
 (1/21)^{(1)},\quad (5/7)^{(6)},\quad (3/7)^{(7)}.
$$

The weighted lift below has the same spectrum as any graph solution.
The spectrum of this subsystem therefore cannot detect the obstruction
to recovering a graph.

### Purification of the two-plane example

The [two-plane construction](#two-fano-planes-give-steps-4-to-7)
gives $\mathop{\mathrm{tr}}\Gamma^2=\mathop{\mathrm{tr}}\Gamma=30$ and
nonzero error. Some occupation bound must fail. Applying the
[McWeeny polynomial](https://arxiv.org/pdf/2004.04174#page=18)
$3\Gamma^2-2\Gamma^3$ changes the trace to $30+288/49$.
Indeed $\mathop{\mathrm{tr}}(CR)=6\cdot168$ from the extra outer
triangles, where $R$ denotes the step 8 error. Since $FR=3R$ and
$\mathop{\mathrm{tr}}R=0$, the trace increment is
$2\mathop{\mathrm{tr}}(CR)/343$. This tests one use of the formula
outside the occupation interval.

There is a stronger obstruction. Simultaneous translation of the
seven axes preserves the original two-plane matrix, $P$ and $F$.
Every scalar spectral function of $\Gamma$, and any equivariant
postprocessing, preserves that translation. A graph recovered in
this way would have an automorphism of order seven, excluded by
[orderOf_ne_seven](../lean/Conway99/OrderSeven.lean#L34).
A choice of orbitals breaking this symmetry can change the conclusion.

### Explicit real lift with prescribed cell sums

We can meet the projection equation, the full site diagonal and
all the prescribed cell sums simultaneously. Let $Q$ be any symmetric
solution of the two [summed equations](#changing-the-counts-between-cells)
with zero diagonal, for example the cyclic Room square. Put
$S=(Q_0-Q)/7$. It is a rank-six orthogonal projector by the summed
equations and its diagonal $2/7$. We construct $\Gamma$ as a sum
of three mutually orthogonal projections of ranks 6, 15 and 9.

Take the seven planar unit vectors $z_i$ given in order by the
vertices of an equilateral triangle and a square, both starting
at $(1,0)$ and oriented counterclockwise. Then $\sum z_i=0$ and
$\sum z_i z_i^t=(7/2)I_2$. Hence

$$
 Z_{ij}=\tfrac27 z_i^t z_j,\qquad
 L=I_7-Z,\qquad M=J_7/7+Z
$$

give projectors of ranks 2, 5 and 3. Orient each cell $A$ as
$i\to j=i+2^t$ modulo seven, where $`t\in\{0,1,2\}`$.
In its four site coordinates use the orthonormal basis
$1/2,a/2,b/2,ab/2$ extended by zero off $A$. Write $f_{A,i},f_{A,j}$
for the two single-sign vectors and $p_A$ for the product vector.

* On cell constants take $USU^t$.
* For each slot $t$ modulo three and axis $i$, take
  $g_{t,i}=(f_{A,i}-f_{A',i})/\sqrt2$, where $A$ is outgoing at
  $i$ with index $t$ and $A'$ incoming at $i$ with index $t-1$.
  These 21 vectors are orthonormal and lie in $K$, since the two
  parent contributions cancel. Put a copy of $L$ on the seven
  $g_{t,i}$ for each fixed slot.
* For each $t$ put a copy of $M$ on the seven $p_A$ indexed by
  the initial axis $i$ of cells of length $2^t$.

The constant and product projections also lie in $K$, since $WS=0$
and $Dp_A=0$. Within a single cell, its two single-sign vectors use
different slots. The compression of $\Gamma$ to that cell in the
displayed basis is diagonal with entries
$2/7,5/14,5/14,3/7$. This is precisely the compression of $F/7$.
Thus $C=F-7\Gamma$ vanishes on the 21 internal blocks and $CG=GQ$.
It satisfies both unsummed matrix equations over $\mathbb Q(\sqrt3)$.

For the cyclic Room square the output has

$$
 C_{01(+,+),15(+,-)}=-3/8.
$$

Here $Q_{01,15}=0$, the two product vectors have different lengths
and only the incidences at 0 and 5 have a common slot. They contribute
$L_{05}/8=1/28$ to $\Gamma$, while $F_{xy}=-1/8$.
The [fixed diagnostic](../experiments/outer_triangles.py) checks
the two rational coefficients in $\mathbb Q(\sqrt3)$ separately
after scaling $\Gamma$ by 56 and $C$ by eight.

### A necessary correlation between cells

There is an obstruction independent of the chosen planar vectors
and of equitability. For two distinct cells $A,B$ through axis $i$,
let $`m^+_{AB},m^-_{AB}`$ be the total weights between them on pairs
with equal and opposite signs at $i$, respectively. Then

$$
 28 f_{A,i}^t\Gamma f_{B,i}=m^-_{AB}-m^+_{AB}-2.
$$

This follows by pairing $F-7\Gamma$ with the two coordinate signs.
For nonnegative $C$ satisfying step 7, each of the four vertices
in $A$ has total weight one to vertices with the opposite sign at
$i$. Therefore the sum of $`m^-_{AB}`$ over the other five cells is
at most four. A nonnegative correlation requires $`m^-_{AB}\ge2`$.
At least three of the five correlations must be strictly negative.

In the real lift above each incidence is correlated with at most
one other incidence at its axis. The other four lie in different
slots. This rules out the entire construction with that separation,
even allowing different projectors in the slots. Any successful
orbital choice must allow the missing correlations.

### A sufficient rounding criterion

An approximate state would suffice with controlled errors. Suppose
$0\preceq\Gamma\preceq P$, $\Gamma$ is real symmetric and
$\Gamma_{xx}=5/14$. For $C=F-7\Gamma$ put

$$
 d=\max_x 49(\Gamma-\Gamma^2)_{xx},\qquad
 e=\max_x\sum_y\mathop{\mathrm{dist}}(C_{xy},[0,1]).
$$

If $3(d+e+e^2)<1$, rounding $C$ at $1/2$ gives a Conway completion.
In particular $e\le1/4$ suffices for a projection. The criterion
does not assume any triangle choices or symmetry.

To see this, write $A'$ for the rounded outer block. In each row,
$\sum_y C_{xy}(1-C_{xy})$ lies in $[0,d]$. Terms outside the unit
interval are negative with total absolute value at most $e+e^2$.
Inside the interval the rounding error is at most twice $c(1-c)$
at an entry $c$. Thus each row has total absolute error at most
$b=2d+3e+2e^2<1$. Integrality preserves all row sums and all step 7
counts. The positive part of each row of $A'-C$ therefore has
sum at most $b/2$.

For real entries $c,c'$ and their rounded bits $a,a'$, write
$\epsilon(c)=\mathop{\mathrm{dist}}(c,[0,1])$. We have

$$
 aa'-cc'\le(a-c)_++(a'-c')_++\epsilon(c)\epsilon(c').
$$

When both bits are one, lower either factor above one to one
before bounding the loss. Otherwise only a negative product can
give a positive loss, and the negative factor is rounded to zero.
Sum this inequality over intermediate vertices for distinct
$x,y$. The direct edge correction fits in the same row budgets,
as the terms at $x,y$ in the product sum vanish by the zero
diagonal. The increase of an off-diagonal error is at most $b+e^2$.
The original error has absolute entries at most $d$ by positive
semidefiniteness of its negative. Each rounded error is consequently
an integer at most $d+b+e^2<1$. All are nonpositive and their row
sums are zero, so they vanish.

The outstanding problem is to construct a state meeting these bounds
or the exact entrywise conditions. The real lift fails already on the
correlation inequality. No graph follows from it.

### A row tolerance of three eighths

**Paper criterion for a projection.** Assume $\Gamma$ is a real
orthogonal projector supported on $K$ with diagonal $5/14$. Then
$C=F-7\Gamma$ is hollow and satisfies both matrix equations. Put
```math
 \epsilon_{xy}=\mathop{\mathrm{dist}}(C_{xy},[0,1]),\qquad
 e_x=\sum_y\epsilon_{xy}.
```
If $e_x\le3/8$ for every row, rounding gives a Conway graph.
The tolerance applies to the sum in each row.

Let $\Delta=A'-C$ with $A'$ the symmetric binary rounding as above.
Since $\sum_y C_{xy}(1-C_{xy})=0$, the preceding argument gives
$`\|\Delta_x\|_1\le3e_x+2e_x^2\le45/32`$. The degree error is an
integer of absolute value at most one. If it is one, the positive
mass is at most $77/64$. The 14 parent sums of that row of $\Delta$
are integers summing to two, each at most one. Two distinct sums
equal one, so their positive contributions overlap by at least
$2-77/64=51/64$. Two parents share at most one label and every
absolute error is at most $1/2$, a contradiction. Negate the row
to exclude degree error minus one. The two sign masses now agree,
say at $L_x\le45/64$. Every parent sum is integral with absolute
value below one. Thus $D\Delta=0$.

For any label, its two parents require disjoint sets of other
labels to balance its rounding error. Hence $|\Delta_{xy}|\le L_x/2$.
Writing $L=L_x$ and $e=e_x$, the interior and exterior contributions
to $\sum_y C_{xy}(1-C_{xy})$ give
```math
 2(L-e)=\sum_y\Delta_{xy}^2\le L^2.
```
Since $L<1$ and $e\le3/8$, this implies $L\le1/2$. Suppose
$L\ge19/40$. Then $L/2\le e\le L$. The exterior errors have
absolute mass $e$ and the remaining errors have mass $2L-e$.
For fixed mass the sum of squares is largest by filling entries
to the cap $L/2$ before starting a new one. Thus
```math
 2(L-e)\le3(L/2)^2+(e-L/2)^2+(L-e)^2 .
```
Subtracting the left side gives $2L^2-(2+3e)L+2e+2e^2$,
increasing in $e$ and decreasing in $L$ on the indicated range.
Its maximum at $(19/40,3/8)$ is $-3/1600$. Thus $L_x<19/40$.

The rounded residual $R'$ has zero diagonal and row sums and
$DR'=0$ since step 7 holds. By the product inequality above,
```math
 R'_{xy}\le L_x+L_y+\langle\epsilon_x,\epsilon_y\rangle<2
 \quad(x\ne y).
```
If a row is nonzero it has two positive entries at distinct $y,z$.
Indeed a single positive unit would require a single negative unit,
contradicting distinct columns of $D$. Put $u=\epsilon_x$ and
$v=\epsilon_y+\epsilon_z$. Symmetry gives $u_j+v_j\le3/8$.
With $U=\sum u_j$, $V=\sum v_j$, Cauchy–Schwarz gives
```math
 \sum_j u_jv_j\le(3/8)\sum_j\frac{u_jv_j}{u_j+v_j}
 \le(3/8)\frac{UV}{U+V}\le3/32,
```
omitting zero denominators. Consequently
$`2\le R'_{xy}+R'_{xz}<4(19/40)+3/32=319/160<2`$.
This proves the criterion.

For the [slot construction](#explicit-real-lift-with-prescribed-cell-sums)
the four zero correlations through each axis of a cell force
$`m^-_{AB}-m^+_{AB}=2`$ on four other cells. The internal block
vanishes and the total opposite-sign weight at that axis is four.
Thus the sum of the four same-sign totals and the remaining
opposite-sign total is $4-8=-4$. The two axes count disjoint
entries. Each four-row cell therefore has negative mass at least
eight, averaging at least two per row. Also, at the displayed pair
the entry is $-1/8-7L_{05}/8$. Every slot projector of diagonal
$5/7$ has $|L_{05}|\le2/7$ by $I-L\succeq0$, so that entry is in
$[-3/8,1/8]$. Even unrestricted mixing with the same integral
per-vertex cell totals cannot reach the tolerance for the cyclic
Room square, since each row changes by less than one in absolute
mass and rounding would preserve those totals.

## Rational planes in the parent kernel

This paper argument concerns the unrestricted [existence question](#the-completion-conditions).
Use the ambient dot product on the 84 coordinates. The real Grassmannian
of 30-planes in $K=\ker D$ has dimension $30\cdot40=1200$. There is an
arithmetic criterion on it which drops all entrywise inequalities.
The [rank-40 projector scaled by 105](https://github.com/piatra-institute/frontier-atlas/blob/main/mathematics/03_conway_99_graph/01_baseline/chat.md)
already occurs in a public calculation with prescribed entries. Here
both complementary projections matter.

### Two integral projections

A Conway graph exists if and only if $K=N\perp M$ is an orthogonal
direct sum with
```math
 56\pi_N\in\mathbb Z^{84\times84},\qquad
 105\pi_M\in\mathbb Z^{84\times84},
```
where $\pi$ denotes orthogonal projection extended by zero on $K^\perp$.
The dimensions, diagonal entries and allowed inner products need not
be specified.

Indeed, in [the reversible change of variables](#a-reversible-change-of-variables)
take $\Gamma=\pi_N$ and write
```math
 P=I+J/60-b/20-s/24,\qquad
 W=7P-F=4I-2J/15-b/10-s/6 .
```
Both $8F$ and $15W$ are integral, the latter since $b\equiv s\bmod 2$.
The two expressions
```math
 C=F-7\pi_N=7\pi_M-W
```
give respectively $8C$ and $15C$ integral under the stated assumptions.
Thus $C$ is integral. Conversely integral $C$ forces both conditions.

For any such splitting the two real equations hold and every row
sums to 12. On the diagonal of step 8 we have
$\sum_y C_{xy}^2+C_{xx}=12$. Subtracting the row sum gives
```math
 C_{xx}^2+\sum_{y\ne x}C_{xy}(C_{xy}-1)=0.
```
Every term is a nonnegative integer. Hence $C$ is hollow and binary.
This gives the graph by adjoining the 189 prescribed edges. Its trace
condition gives $\dim N=\mathop{\mathrm{tr}}(F)/7=30$. Conversely any
graph gives this splitting at every root, with $N,M$ the $-4,3$
eigenspaces inside $K$.

The least denominators really are 56 and 105. The denominator of
$P$ is 120, since $120P=120I+2J-6b-5s$ has an entry 1 at $b=1,s=-1$.
Thus the two denominators must supply 8 and 15 respectively. Both
must supply 7 by their diagonals $5/14$ and $10/21$.

### Discriminant groups and the rank modulo seven

Write $\Lambda=K\cap\mathbb Z^{84}$ and $L_U=U\cap\mathbb Z^{84}$
for a rational subspace $U$. The exponent of $`L_U^*/L_U`$ is the
least denominator of $\pi_U$. Indeed $`\pi_U\mathbb Z^{84}=L_U^*`$,
since each integral linear functional on the primitive lattice $L_U$
extends to $\mathbb Z^{84}$ and is represented there by an integral
vector. Thus $d\pi_U$ is integral exactly when $dL_U^*\subset L_U$.
See also [Berget et al., Section 2](https://www-users.cse.umn.edu/~reiner/REU/line_crit.pdf#page=4).
Consequently the criterion concerns two orthogonal primitive sublattices
of $\Lambda$ of total rank 70 with discriminant exponents 56 and 105.

Write $\det$ for the Gram determinant. The image of $D$ over the
integers consists of all vectors of even coordinate sum. Differences
of two columns with a common third parent give every difference of
unit vectors, and one column has sum two. Thus the row lattice has
index two in its saturation by Smith normal form. Its saturation
and its primitive orthogonal complement have the same determinant,
so
```math
 \det\Lambda=\det(DD^t)/4
 =24\cdot10^6\cdot12^7/4=2^{21}3^8 5^6.
```

Under the criterion, $\Lambda/(L_N\oplus L_M)$ injects by projection
into each discriminant group, since each summand is primitive. Its
exponent divides $\gcd(56,105)=7$. Write its order as $7^a$.
The product of the two determinants is $7^{2a}\det\Lambda$. Each
7-part has order at least $7^a$, and all the other primes are forced
to one side by the exponents. Thus
```math
 \det L_N=2^{21}7^a,\qquad
 \det L_M=3^8 5^6 7^a .
```

In fact $a=r-14$ for the [Seidel rank](face_complex.md#the-eigenvalue-gap-at-seven)
$r$ over $\mathbb F_7$. On $\Lambda$, the reduction of $3I-C=7\pi_N$
has rank $a$. The kernel of the map from $\Lambda$ to $\Lambda/7\Lambda$
consists of the vectors whose projection belongs to $L_N$, precisely
$L_N\oplus L_M$. Since $DD^t$ is invertible modulo seven, the full
centered space splits as the reduction of $\Lambda$ and a 28-dimensional
invariant complement. On the latter $(A-3I)^2=0$, so the rank of $A-3I$
is at most 14. For a parent vector $u$ put $-\sum u_i$ at the root and
zero on the outer vertices. These centered vectors lie in the complement
and their images have outer component $D^tu$, giving rank at least 14.
This proves the formula. The existing
[residue_seidel_bound](../lean/Conway99/ResidueLattice.lean#L84)
then gives $a\le28$.

### The remaining determinant condition

For every finite set of primes $S$ containing $2,3,5,7$ and every
$0\le a\le28$, there are rational 30-planes $N\subset K$ such that
both scaled projections are integral at every prime in $S$, and the
7-part of $L_N^*/L_N$ is $(\mathbb Z/7)^a$. Here integral at $p$
means that no reduced denominator is divisible by $p$. Such planes
are dense in the real Grassmannian. These claims concern the two
denominator tests alone.

To see this, work first at one prime at a time. The reduction of
$\Lambda$ has dimension 70 by primitivity. Its radical has dimension
at most 14 in the nonsingular ambient space, so the restricted form
has rank at least 56.

* At two the form is alternating modulo two because $Dx=0$ implies
  $\sum x_i=0$. Choose a nonsingular 40-space by splitting off
  symplectic pairs. Lift a basis to $\Lambda$ and let $M$ be its
  rational span. Its projector is integral at two by inversion of
  the Gram matrix. Take $N$ to be its complement in $K$. Then
  $56(P-\pi_M)$ is integral at two.
* At every odd prime other than seven choose a nonsingular 30-space
  by diagonalizing the form modulo that prime and lift its basis
  to obtain $N$. Now $\pi_N$ is integral there, and so is
  $105(P-\pi_N)$.
* At seven the form is nonsingular. Split off $a$ hyperbolic planes
  with paired bases $e_i,f_i$, and a nonsingular $(30-a)$-space
  orthogonal to them. There are enough planes since each nonsingular
  ternary form over $\mathbb F_7$ is isotropic. Indeed in diagonal
  coordinates the two sets of four values of $c_1x^2$ and
  $-c_3-c_2y^2$ intersect. Lift the bases to $\Lambda$. If the Gram
  matrix of the lifted $e_i$ is $7B$, add $7\sum_j U_{ji} f_j$
  to $e_i$ with $U+U^t=I-B\bmod 7$. The new Gram matrix is $7I$
  modulo 49. Pairings with the extra $30-a$ vectors are multiples
  of seven. Eliminating their invertible Gram block therefore leaves
  $7I$ modulo 49. The chosen 30 vectors are independent modulo seven,
  so they span the saturated lattice locally. The discriminant group
  there has the required elementary divisors. Both projectors have
  denominator dividing seven locally since $P$ is integral there.

Choose an integral basis for each local model of $N$ by taking the
intersection of its rational span with $\Lambda$. For a basis matrix
$X$, the formula $\pi_N=X(X^tX)^{-1}X^t$ shows that sufficiently high
congruences on its entries preserve these local properties. Explicitly,
keep independence modulo $p$ and fix the Gram determinant valuation
$v$ by working modulo $p^{v+1}$. The adjugate formula then preserves
integrality of each scaled projector at $p$, and the Gram rank modulo
seven together with $v$ preserves the asserted elementary divisors.
Apply the Chinese remainder theorem in a basis of $\Lambda$ to the
30 columns. The resulting matrices form a translate of a full lattice
in $K^{30}$. Approximating a large multiple of any real frame by this
translate incurs bounded error, proving density after rescaling.

For a rational plane passing these local tests one has
```math
 \det L_N=2^{21}7^a q,\qquad q\ge1,\qquad
 p\nmid q\quad(p\in S).
```
Indeed at two $\pi_M$ is integral, so the lattice splits there and
the entire 2-part belongs to $L_N$. At the other primes in $S$ except
seven, $\pi_N$ is integral. **The missing condition is $`q=1`$.**
If it holds, $\pi_N$ is integral at every prime outside $S$, hence
so is $P-\pi_N$. The two integral projections then recover the graph.
Conversely a graph has $q=1$ by the determinant identities. Equivalently
the squared Euclidean norm of the primitive wedge of a basis of $L_N$
has to attain $2^{21}7^a$, by Cauchy–Binet. The approximation argument
gives no such bound on that norm.

### A modification at seven

Here we use the projective height in [OpenAI, The arithmetic tensor
curve I](https://github.com/openai/math/blob/main/preprints/The-arithmetic-tensor-curve-December-30-2026/I/paper.tex#L1162-L1171)
and the successive line quotients in
[Paper VII.A](https://github.com/openai/math/blob/main/preprints/The-arithmetic-tensor-curve-December-30-2026/VII.A/paper.tex#L1848-L1873).
The following argument is in ordinary finite-rank Euclidean lattices.

Let $U\subset\Lambda/7\Lambda$ be totally isotropic of dimension $a$.
For lifts $u_i$ of a basis take $a$ successive kernels of the maps
$x\mapsto(x,u_i)\bmod7$ on the current lattice. This gives
```math
 \Lambda_U=\{x\in\Lambda:\bar x\in U^\perp\},\qquad
 [\Lambda:\Lambda_U]=7^a.
```
Each step has index seven by nonsingularity of the reduced form.
In particular $7\Lambda\subseteq\Lambda_U$.

For a plane passing the local tests above take
$U=\mathop{\mathrm{im}}(7\pi_N\bmod7)$ acting on $\Lambda/7\Lambda$.
This makes sense locally at seven. The operator is symmetric and
square-zero modulo seven, hence the image is totally isotropic.
Its rank is $a$ because the projection of the unimodular lattice
at seven is the dual of $L_N$ there, and multiplication by seven
identifies this dual modulo $L_N$ with its image modulo $7\Lambda$.
Both $L_N,L_M$ lie in $\Lambda_U$ by self-adjointness.

At any prime outside $S$, the projection of the unimodular lattice
$\Lambda$ onto either summand is again the local dual. Thus the
quotient by $L_N\oplus L_M$ there is isomorphic to either local
discriminant group. At two, three and five the lattice already
splits. At seven the index is $7^a$. Hence
```math
 \det L_M=3^8 5^6 7^a q,\qquad
 [\Lambda_U:L_N\oplus L_M]=q .
```

For an integral lattice $L$ write $w_L$ for a wedge of a basis
in the ambient coordinate basis. At infinity its norm is
$\sqrt{\det L}$. For primitive $L$ the finite contributions to
$h(w_L)$ are zero by primitivity of its minors. Apply the same
height to $w_{L_N}\otimes w_{L_M}$ and subtract the determinant
change from the $a$ line quotients. The exact residual is
```math
 h(w_{L_N}\otimes w_{L_M})-h(w_\Lambda)-a\log7
 =\log[\Lambda_U:L_N\oplus L_M]=\log q .
```
Here $w_\Lambda$ is primitive. Replacing it by $w_{\Lambda_U}$
in the height would lose the index since the latter wedge is just
$\pm7^a w_\Lambda$.

The residual has a gap. The lattice $L_M$ is even since it lies
in $\Lambda$. Its determinant is odd and its rank is 40. Splitting
off planes over the integers localized at two using a unit pairing
gives 20 blocks with even diagonal and odd off-diagonal. Each has
determinant $-1\bmod4$, and a change of basis has square determinant
factor $1\bmod4$. Thus $\det L_M\equiv1\bmod4$, or
$q\equiv(-1)^a\bmod4$. A solution therefore has even $a$. For even
$a$, since $q$ is coprime to $2,3,5,7$, any residual below $\log13$
must be zero.

### Recovering the graph from a modified lattice

The following criterion eliminates the unknown rational plane.
A graph exists precisely when for some totally isotropic $U$ of
even dimension at most 28, the integral lattice $\Lambda_U$ admits
an orthogonal direct sum $L_1\perp L_2$ with
```math
 \gcd(\det L_1,15)=1,\qquad 2\nmid\det L_2 .
```
Indeed a graph gives the sum above with $q=1$. Conversely let $N,M$
be the real spans of the summands. At two $\pi_M$ is integral by
inversion of its Gram matrix, so $56\pi_N=56(P-\pi_M)$ is integral
there. At three and five the same argument applies with $N,M$
interchanged and scale 105. At seven, $P$ is integral and
$7\Lambda\subseteq\Lambda_U$, so applying either projection to
$7P\mathbb Z^{84}$ gives integral vectors locally. At every other
prime both determinants are units. This proves both integrality
conditions everywhere, and $C=F-7\pi_N$ recovers the graph.

There is at most one labelled graph from the splitting of any given
$\Lambda_U$. To see this, take its nonzero vectors which cannot be
written as sums of two orthogonal nonzero lattice vectors. They
generate by induction on squared norm. Group them into components
by chains of nonzero pairings. Their spans over the integers give
an orthogonal direct sum, and in any orthogonal splitting each
component belongs to a single summand. A component with determinant
divisible by two must lie in $L_1$, and one divisible by three or
five must lie in $L_2$. A component carrying both types of primes
prevents the splitting. If a component carries neither, moving it
across a valid splitting preserves both conditions but changes
$\dim N$, impossible since the recovered graph always has
$\dim N=30$. Thus the condition is precisely that no indecomposable
component carries both types. The argument does not require listing
vectors or subspaces.

The unresolved question is whether any such modification separates
the two types of primes. The [simultaneous projections in VII.A](https://github.com/openai/math/blob/main/preprints/The-arithmetic-tensor-curve-December-30-2026/VII.A/paper.tex#L952-L980)
use amplification and rational changes of coordinates in their
arithmetic category. They do not give an orthogonal integral
projection on this fixed positive definite lattice. The [specialization
of integral entries in VII.B](https://github.com/openai/math/blob/main/preprints/The-arithmetic-tensor-curve-December-30-2026/VII.B/paper.tex#L6291-L6312)
controls image lengths and ranks. Enforcing the self-adjoint
idempotent equation at rank 70 is a further requirement.

### Independent lifts and a balance test

The local modifications give another paper criterion, this time
allowing separate choices at all 84 sites. Fix any totally isotropic
$U\subset\Lambda/7\Lambda$. For each label $i$ independently take the
possible vectors $t\in K$ satisfying
```math
 F e_i-t\in\mathbb Z^{84},\qquad \bar t\in U,\qquad
 \|t-(7/2)Pe_i\|^2\le245/24 .
```
Reduction at seven is defined since $8F$ is integral. When nonempty,
the first two conditions give a translate of
$`\{x\in\Lambda:\bar x\in U\}`$, the lattice $7\Lambda_U^*$ locally at
seven. Write $Y_i=F e_i-t$ for the resulting column.

**Criterion.** A Conway graph exists if and only if there is such a
$U$ and a probability distribution on the lifts at each site for
which the largest and smallest coordinates of $\sum_i\mathbb E Y_i$
differ by at most six. For any successful $U$ every site has exactly
one lift, and those columns recover the graph. The criterion requires
no matching, triangle, symmetry or pairwise compatibility conditions
on the choices beyond the common isotropic subspace.

Indeed the true columns give $t=7\pi_N e_i$ with reductions in the
image of $7\pi_N$ on $\Lambda$ modulo seven, since $P$ is integral
at seven. They have constant total 12. Conversely each column
$y=Y_i$ has the required parent counts and sum 12 because $Dt=0$.
Using $P_{ii}=5/6$, $Ft=3t$ and $F^2+F=12I+2J-D^tD$ gives
```math
 \|t-(7/2)Pe_i\|^2-245/24
 =\|y\|^2+y_i-12
 =y_i^2+\sum_{j\ne i}y_j(y_j-1).
```
Hence every lift is on the boundary and gives a binary column with
zero in position $i$. Two distinct choices at one site differ by a
vector of squared norm 14, since this norm is even, divisible by
seven by isotropy, positive and at most 24.

Draw all columns independently to give a matrix $Y$, possibly
asymmetric. For $i\ne j$ let
$n_{ij}=Y_i^tY_j+(D^tD)_{ij}$. Expanding
$(F e_i-Y_i)^t(F e_j-Y_j)$ using $F|_K=3I$ gives
```math
 n_{ij}\equiv2+3(Y_{ij}+Y_{ji})\pmod7 .
```
Thus the least possible counts for zero, one and two directed
contacts are respectively 2, 5 and 1. In particular
```math
 n_{ij}\ge 2-(Y_{ij}+Y_{ji})/2+(7/2)|Y_{ij}-Y_{ji}|.
```
Put $d=Y\mathbf1-12\mathbf1$ and let $H$ count unordered pairs with
a single directed contact. Summing over ordered pairs gives
$`\|d\|^2\ge7H`$ because the left side of the count inequality sums
to $`84\cdot154+\|d\|^2`$, and the first two terms on the right sum
to $84\cdot154$.

Write $p=\mathbb E Y$, $b=\mathbb E d$ and
$V=\sum_{ij}p_{ij}(1-p_{ij})$. Independence across columns gives
```math
 \mathbb E\|d\|^2=\|b\|^2+V,\qquad
 \mathbb E H=V+\sum_{i<j}(p_{ij}-p_{ji})^2 .
```
In particular $`\|b\|^2\ge6\mathbb E H+\sum_{i<j}(p_{ij}-p_{ji})^2`$.
But $b=(p-p^t)\mathbf1$, so by the assumed range bound
```math
 \|b\|^2=\sum_{i<j}(b_i-b_j)(p_{ij}-p_{ji})
 \le6\sum_{i<j}|p_{ij}-p_{ji}|\le6\mathbb E H .
```
This forces $p=p^t$, then $b=0$ and $\mathbb E H=V=0$. Thus the
columns are deterministic, symmetric and regular. The count inequalities
are all equalities by their total. These are precisely step 8.
If a further lift existed at any one site, mixing it into that
column alone would keep the range at most two and give positive
variance, a contradiction.

For a fixed $U$ this is a convex condition on separate sets of
nearest lattice points. The proof does not choose $U$. In particular
the two-plane construction fails even the common isotropy requirement.
The pair with six common neighbours has neither contact, violating
the congruence $n_{ij}\equiv2\bmod7$.

### A certificate on all 99 coordinates

The same criterion can be stated without choosing a root. Use the
[Seidel convention](../lean/Conway99/PrismRank.lean#L23). The following
is a paper argument.

Seek a single subspace $W\subseteq\mathbb F_7^{99}$ with every two
vectors orthogonal under the coordinate dot product, including each
vector with itself. For every $i$, take a word of $W$ with zero at $i$,
fourteen entries $+1$ and 84 entries $-1$. Require the 99 counts of
how often a coordinate receives $+1$ to have range at most six.
These conditions are necessary and sufficient for existence. Even
probability mixtures within each set of words suffice if the expected
counts have range at most six.

Indeed a graph gives the columns of $S=I+2A-J$ since
$S^2=49(I+J)$, with every count 14. Conversely write the words as
$e_i+2Y_i-\mathbf1$ for binary columns $Y_i$ of sum 14 with zero at
$i$. For $i\ne j$ put $n_{ij}=Y_i^tY_j$. Orthogonality gives
```math
 41+2(Y_{ij}+Y_{ji})+4n_{ij}\equiv0\pmod7.
```
Thus the least counts for zero, one and two directed contacts are
again 2, 5 and 1. Put $d=Y\mathbf1-14\mathbf1$ and count unilateral
pairs by $H$. Summing over ordered pairs gives
$`99\cdot14\cdot13+\|d\|^2\ge99\cdot14\cdot13+7H`$.
For deterministic choices,
```math
 \|d\|^2=\sum_{i<j}(d_i-d_j)(Y_{ij}-Y_{ji})\le6H .
```
Hence $H=0$, $d=0$ and all the lower bounds hold with equality.
The fractional argument above applies unchanged with 14 replacing
12. The recovered graph joins $i$ to the fourteen positive coordinates
of its word.

If a second word were available at even one position, replacing just
that column in the graph would give range at most two and a unilateral
pair, which is impossible. In particular every totally isotropic
extension of the Seidel column space determines the same labelled
graph. The certificate requires constructing a common $W$ admitting
the indicated words with the stated balance.

## Constructing words around a triangle

The target is the [99-coordinate certificate](#a-certificate-on-all-99-coordinates)
for the unrestricted graph. The following are paper calculations, with
a [fixed-example diagnostic](../experiments/outer_triangles.py). A partial
family means words that could be prescribed as the corresponding columns
of the certificate. Merely containing the span of a partial family does
not require a code to use those particular columns unless it succeeds,
in which case uniqueness forces them.

### Two affine planes

First take two copies of the 49 points of the affine plane over
$\mathbb F_7$ and one extra point. Try to generate the words by
simultaneous translations on the two copies. This fails already
for one orbit. If $s,t$ are the sums on the two copies, then
```math
 0=\sum_g (w,gw)=s^2+t^2+49w_\infty^2
 \quad\text{in }\mathbb F_7.
```
Since $-1$ is a nonsquare, $s=t=0$. Each required word sums to
$14-84=-70$, so $w_\infty=0$. Thus the only possible zero is the
extra point. This applies to any regular actions of the same group
of order 49 on the two copies. It does not impose invariance on the
other approaches.

### A partial family of 33 words

Use [a triangle and its three wings](exterior_squares.md#setting).
There are 3 triangle vertices, 36 wing vertices and 60 exterior
vertices. Denote the wings by $A,B,C$. Label each wing by the signs
on the six axes $`\{\infty\}\cup\mathbb F_5`$. A wing vertex selects
its triangle vertex, its mate in the wing, its identical label in
each other wing and ten exterior vertices. In $A,B$ the mate reverses
the sign. We start by prescribing just the triangle and $A,B$, so
the matching inside $C$ is still free.

For every $x\in\mathbb F_5$ put
```math
 H=(\infty,x),\qquad L=(x+1,x-1),\qquad R=(x+2,x-2).
```
Each line of the table gives two exterior vertices, one with the
displayed signs and one with all four signs reversed. The signed
axes in a wing are exactly the wing vertices selecting this exterior
vertex. The third column of pairs is initially unused.

| Name | Pair in $A$ | Pair in $B$ | Unused pair | Signs in $A$ | Signs in $B$ |
|---|---|---|---|---|---|
| $P_x$ | $H$ | $L$ | $R$ | $++$ | $++$ |
| $Q_x$ | $H$ | $R$ | $L$ | $+-$ | $--$ |
| $R_x$ | $L$ | $H$ | $R$ | $++$ | $--$ |
| $S_x$ | $R$ | $H$ | $L$ | $++$ | $+-$ |
| $T_x$ | $L$ | $R$ | $H$ | $+-$ | $+-$ |
| $U_x$ | $R$ | $L$ | $H$ | $+-$ | $-+$ |

The five triples of pairs form a one-factorization of $K_6$.
Within each of $A,B$, every pair of distinct axes occurs in two
lines, once with equal signs and once with opposite signs. Hence each
signed pair on distinct axes occurs once. Across $A,B$, axes that
coincide never meet outside. Every ordered pair of distinct axes
occurs on four lines with sign products summing to zero. For
$\infty$ in $A$ these are two $P$ and two $Q$ lines, and for
$\infty$ in $B$ they are two $R$ and two $S$ lines. For finite
difference $\pm1$ they are $P,R,T,U$, with products $+,-,+,-$.
For difference $\pm2$ they are $Q,S,T,U$, with products $+,-,-,+$.
Thus every signed cross pair on distinct axes occurs twice. These are
exactly the required counts after including the prescribed triangle
and wing contacts. This gives 27 words.

Add both signs in $C$ on axes $\infty,0,1$ with sign reversal as mate.
Each of these axes is used at an exterior vertex just when it belongs
to the unused pair. At $\infty$ use $+$ on both copies of $T_x$ and
$-$ on both copies of $U_x$. At a finite axis $z$ use parameters
$(\alpha_z,\beta_z)$, taking $(1,1)$ at zero and $(1,-1)$ at one.
The sign on the first copy is given below, with the opposite sign
on the second. Write $\alpha=\alpha_z,\ \beta=\beta_z$.

| $x-z$ | First line and sign | Second line and sign |
|---|---|---|
| $0$ | $T_x,\ \beta$ | $U_x,\ \alpha$ |
| $1$ | $Q_x,\ \alpha$ | $S_x,\ \beta$ |
| $2$ | $P_x,\ \beta$ | $R_x,\ \alpha$ |
| $-2$ | $P_x,\ -\beta$ | $R_x,\ -\alpha$ |
| $-1$ | $Q_x,\ -\alpha$ | $S_x,\ -\beta$ |

Here is a direct check of the signed cross counts. At $z=0$, index
the other five axes in order $1,2,3,4,\infty$. Write $a_y,b_y$ for
the signed incidence vectors of $A,B$ on the first copy of a line.
The coefficients of $\alpha,\beta$ in the sum of the signed vectors
of either wing against the $C$ sign vanish. For $\alpha$ the vector
combination is $U_0+Q_1+R_2-R_3-Q_4$ and for $\beta$ it is
$T_0+S_1+P_2-P_3-S_4$, where each name denotes its vector in that
wing. Substitution in the first table gives zero in both wings.
Translation gives the same conclusion at $z=1$. At $\infty$ the
two copies cancel within each line, and every other axis occurs in
two $T$ lines and two $U$ lines in each wing. Within $C$, the
$\infty,z$ sign pairs occur once each by $T_z,U_z$. For $0,1$
the products on the two lines are opposite because
$\alpha_0\beta_0=-\alpha_1\beta_1$. Thus each sign pair occurs once.

Let $V$ be the resulting 33 by 99 binary array, $I_S$ the same rows
of the identity, and $B_S$ its 33 by 33 principal block. The checks
give
```math
 V\mathbf1=14\mathbf1,\qquad
 B_S=B_S^t,\qquad VV^t+B_S=12I+2J.
```
Consequently the rows of $I_S+2V-J$ are mutually orthogonal modulo
seven. The diagnostic also checks that no two remaining sites have
more than two common neighbours among these 33. These checks do
not imply extendibility.

### The matching is forced

In fact even the first 27 prescribed words cannot occur in a
successful code. First we show that a completion would have to use
sign reversal as the mate on **every** axis of $C$. We allow an
arbitrary matching there.

Write $\chi$ for the quadratic character modulo five, with $\chi(0)=0$.
Let $Q_{ji}=\chi(i-j)$ for finite axes and
$Q_{\infty i}=Q_{i\infty}=1$ for finite $i$, with $Q_{\infty\infty}=0$.
For an exterior vertex $y$ use the two signed incidence vectors
$a_y,b_y$ on all six axes. For each axis $j$, the vector
```math
 ((Qa_y)_j,(Qb_y)_j)
```
is $\pm(1,2)$ if $A$ uses $j$, $\pm(2,-1)$ if $B$ uses $j$,
and zero otherwise. To check this identity by multiplication,
on the ordered pairs $H,L,R$ at center $x$ use $E=(1,1)$ and
$D=(1,-1)$, with subscripts for the pair. Then
```math
 QE_H=E_H+2E_L,\qquad QD_H=-D_H+2E_R,
```
```math
 QE_L=2E_H-E_L,\qquad QE_R=2D_H+E_R,
```
```math
 QD_L=D_L+2D_R,\qquad QD_R=2D_L-D_R .
```
These six equations follow from $\chi(\pm1)=1,\ \chi(\pm2)=-1$.

Consider a vertex in $C$ labelled $j^\epsilon$ with mate $k^\eta$.
If $k\ne j$, its ten exterior contacts have, in each of $A,B$,
zero occurrences of $j^\epsilon$, one of $j^{-\epsilon}$, one of
$k^\eta$ and two of every other signed label. Indeed the matching
edges between wings supply one common neighbour at $j^\epsilon$
through the third wing, one at the reversed label through the
within-wing matching and one at $k^\eta$ through the mate in $C$.
The sum of the displayed vectors over these ten contacts must therefore
be $-\eta Q_{jk}(1,1)$, of squared norm two. On the other hand
just one summand has type $\pm(1,2)$ and one has type $\pm(2,-1)$,
so the squared norm is ten. This contradiction forces $k=j$.

Now the exterior counts across different wings on the same axis
are zero. Every exterior vertex uses all six axes once, since it
uses two in each wing. Thus the unused pair in the table is forced
to be the pair in $C$.

### Why changing the signs cannot work

The following obstruction allows all signs to change in all three
wings. Assume the three matchings reverse signs, the cross matchings
identify labels, and the 60 exterior vertices use the six orderings
of each factor of a one-factorization of $K_6$, twice each. No
relation between the signs on the two copies is assumed.

Fix a wing and an axis $i$ there. For each other axis $j$, the pair
$`\{i,j\}`$ occurs in two orders of the other wings, twice each.
Call the means of the signs at $i$ on the two respective pairs of
copies $h_j,h'_j$. The four sign pairs at $i,j$ must occur once
each. Thus $h'_j=-h_j$, with $h_j$ in $`\{-1,0,1\}`$.

Form a five by five matrix $L$ whose column $j$ is zero at $j$,
$+1$ on the other wing's first pair and $-1$ on its second pair,
using the order chosen for $h_j$. Each signed label at $i$ must
meet each signed label on any other axis in that wing twice.
Summing over the other sign gives $Lh=0$. Each column has squared
norm four. Two distinct columns have inner product $\pm1$ because
their common support has three elements and agreement up to sign
on all three would repeat an edge of the factorization. Hence in
$L^tLh=0$ a coordinate of absolute value one requires the four
others to have absolute value one as well.

It follows that each wing-axis position either keeps its sign on
every pair of copies in which it occurs, or reverses on every such
pair. In a wing at most one axis can keep its sign. Two such axes
would repeat a signed pair on their joint occurrence. Thus at least
three of the six axes reverse signs in every wing.

For each of those three axes take its string of signs on one copy
of each of the 30 ordered factors. Any two axes have orthogonal
sign strings on all 60 vertices. This follows by adding over the
assignments to wings, since each sign pair occurs equally often
for each assignment. Both signs reverse on the second copy, so the
three strings of length 30 are pairwise orthogonal too. Their
pairwise Hamming distances would all be 15. The sum of three
pairwise binary distances is even, since each position contributes
zero or two. This rules out the entire incidence pattern.

This argument uses no symmetry of the factorization or the
hypothetical graph. It uses the doubling of the ordered factors of
a single one-factorization.

## The lattice on 99 coordinates

The [modification at seven](#a-modification-at-seven) also works
before choosing a root. This gives another way to attempt the
[whole code](#a-certificate-on-all-99-coordinates). All statements
in this section are paper arguments.

Let $`L=\{x\in\mathbb Z^{99}:\sum x_i=0\}`$, the root lattice
$A_{98}$ of determinant 99, as seen from the basis $e_i-e_{99}$.
For a totally isotropic $W\subset L/7L$ put
```math
 L_W=\{x\in L:\bar x\in W^\perp\}.
```
The centered restriction costs nothing for a certificate because
all the specified words are centered modulo seven. The criterion
is existence of such a $W$ for which $L_W=L_-\perp L_+$ as integral
lattices with $11\nmid\det L_-$ and $3\nmid\det L_+$.

To see this, denote the real projections onto the two spans by
$P_-,P_+$. Their sum is $P=I-J/99$. Then $63P_-$ and $77P_+$
are integral. At 11 invert the Gram matrix for $L_-$, at three
that for $L_+$, and obtain the other projection by subtraction.
At seven use $7L\subseteq L_W$ and that $P$ is integral there.
At every other prime both determinants are units since the index
of $L_W$ in $L$ is a power of seven. Consequently the two expressions
```math
 A=3I+J/9-7P_-=7P_+-4I+2J/11
```
give both $9A$ and $11A$ integral. The resulting integral symmetric
matrix has row sum 14, acts on the two subspaces by $-4$ and 3,
and hence satisfies $A^2+A=12I+2J$. The diagonal minus the row
sum forces binary entries with zero diagonal just as in the
[rooted calculation](#two-integral-projections).

Conversely for a graph use $W=\mathop{\mathrm{im}}(I+2A-J)\bmod7$.
On $L$, $7P_-=3I-A$ is congruent to $-(I+2A-J)/2$ modulo seven.
Thus $x\in L_W$ exactly when $P_-x$ is integral, equivalently both
components are integral. This gives the required splitting. The
projection denominators divide 63 and 77 respectively, giving the
prime restrictions by the primitive lattice argument above.

### A restriction on the dual code

For any successful code $W$, every nonzero vector in
$W^\perp\cap\mathbf1^\perp$ over $\mathbb F_7$ has Hamming weight
at least 12. Indeed it suffices to prove this on the centered kernel
of $S=I+2A-J$, since the reconstructed columns belong to $W$.
In particular the lattice $L_W$ for the Seidel image has squared
minimum at least 12. Vectors vanishing modulo seven have squared
norm at least 98 unless zero.

Suppose $Sx=0$, $\sum x_i=0$, and $X=\mathop{\mathrm{supp}}x$ has
size $1\le t\le11$. Then $Ax=3x$ over $\mathbb F_7$. Write $d_i$
for the degree of $i$ inside $X$, necessarily at least one.
For $i\in X$ put $`r_i=|\{j\in X:x_j=-x_i\}|`$.

Every exterior neighbour of $i$ touches at least two points of $X$.
If it touches exactly two, the second has coefficient $-x_i$.
Thus at most $2r_i$ exterior neighbours touch exactly two, by the
common-neighbour bound. The sum over exterior neighbours of the
number of *other* contacts with $X$ is
```math
 2(t-1)-d_i-\sum_{j\sim i,\ j\in X}(d_j-1).
```
Indeed count common neighbours with each other point of $X$ and
subtract the internal contributions. The same sum is at least
$2(14-d_i)-2r_i$. Rearranging gives
```math
 2r_i\ge30-2t+\sum_{j\sim i,\ j\in X}(d_j-2).
```
In particular $2r_i\ge30-2t-\ell_i$, where $\ell_i$ counts
neighbours of internal degree one.

Group the nonzero coefficients into classes $`\{a,-a\}`$. In a
class of size $k$, the sum of $2r_i$ is $4k_+k_-\le k^2$.
An internal leaf has its neighbour in a different class because
the neighbour's coefficient is three times the leaf's coefficient.
Thus the sum of $\ell_i$ in the class is at most $t-k$ and
```math
 k^2\ge k(30-2t)-(t-k)\ge9k-11 .
```
If two or more classes occur, the smallest has size at most five.
The displayed inequality is impossible for $2\le k\le5$ by
concavity of $9k-11-k^2$ and the endpoints. A singleton requires
at least eight leaf neighbours, all with the same coefficient.
Each such leaf has $\ell_i\le1$ and hence at least four opposite
coefficients. The singleton, eight leaves and four opposites are
disjoint, impossible.

With just one class every internal degree is at least three, since
one or two summands from $`\{a,-a\}`$ cannot give $\pm3a$ modulo
seven. The full inequality now gives $2r_i\ge33-2t\ge11$.
Summing would give $t^2\ge11t$, with strict inequality in the
upper estimate $4k_+k_-\le t^2$ when $t=11$. This is impossible.

### A tensor construction on nine by eleven coordinates

Write $E=\mathbb F_7^9$ and $F=\mathbb F_7^{11}$. For totally
isotropic $U\subset E$, $V\subset F$, consider
```math
 W=(U\otimes F)+(U^\perp\otimes V).
```
The two summands are totally isotropic and orthogonal to each
other. This realizes the first condition of the certificate at
once, including dimension 49 if $\dim U=4,\ \dim V=5$.

No subcode of this construction can succeed. If $\dim U\ge2$,
choose a nonzero centered vector in $U$ and tensor with a
coordinate vector of $F$. This lies in $W\subseteq W^\perp$,
is centered and has weight at most nine. If $U=0$, each row of
a word in the nine by eleven array belongs to $V$, so its squared
norm vanishes modulo seven. A required word has row norms squared
10 and 11. This also shows that if $U$ is spanned by one vector
$u$, then $u$ has no zero coordinate.

It remains to exclude $\dim U=1$. Suppose a subcode succeeds.
Use the actual Seidel columns given by the certificate. If $u$ is
centered the preceding weight bound applies. Otherwise rescale so
$\sum_i u_i=2$. In each array column the weighted sum of the
nine entries of any word against $u$ is zero, since
$U\otimes F\subseteq W\subseteq W^\perp$. Fix a column of nine
vertices. Each of the 90 vertices outside it therefore has neighbours
in the column with weights summing to 1 modulo seven. There are at
most $9\cdot14=126$ such incidences. At least $180-126=54$ outside
vertices have just one contact, necessarily of weight 1. Hence at
least four coordinates of $u$ equal 1.

For each Seidel word write its array rows as $w_i=u_i f+v_i$ with
$v_i\in V$. For two indices $i,j$ and ratio $r=u_j/u_i$, the
vector $rw_i-w_j$ belongs to $V$ and has zero squared norm modulo
seven. Let $d$ count disagreements between these two rows where
neither sign is zero. Summing $d$ over all 99 words gives
```math
 \sum d=11\cdot24=264.
```
Indeed for the two vertices at any one column the neighbourhoods
differ in 24 other positions. This is $2(14-2)$ for a nonedge and
$2(14-1-1)$ for an edge.

* If $r=-1$, the 77 words with neither row containing the zero
  have $4(11-d)=0\bmod7$, so $d\ge4$. This exceeds the total
  budget. No two entries of $u$ are opposites.
* If $r=2$, the 88 words with no zero in row $j$ have
  $`\|2w_i-w_j\|^2=11+8d`$ over the integers, including when row
  $i$ has a zero. Thus $d\ge3$ and $88\cdot3=264$. Every word
  with its zero in row $j$ must have $d=0$.

In particular no entry $u_j$ can be 2. If it were, the word at
any vertex of row $j$ would agree with every row of weight 1 in
the other ten columns. A unique contact in any such column would
have weight 1 and force another contact in row $j$. Thus all ten
columns would have at least two contacts, exceeding degree 14.

Finally the nonzero values of $u$ can only be $1,5$ and at most
one of $3,4$. For $b_i=u_i-1$ one has $\sum b_i=0$ and
$\sum b_i^2=5$ in $\mathbb F_7$, by isotropy and normalization.
There are $k\le5$ nonzero deviations, which must take two
different values since their sum vanishes. These values are
$4$ and $`c\in\{2,3\}`$. Summing
$b_i^2=(4+c)b_i-4c$ on nonzero entries gives $4ck=2\bmod7$.
For $c=3$ this requires $k=6\bmod7$, impossible. For $c=2$ it
requires $k=2$, but $4+2\ne0\bmod7$.

The reversed construction with 11 rows of length nine fails as
well. The centered weight bound handles $\dim U\ge2$ and row norms
exclude $U=0$ and zero entries of a generator of a line $U$.
Now the total disagreement count is $9\cdot24=216$. In the 81
words having neither row zero at any coordinate, a ratio 2 gives
$9+8d=0\bmod7$, so $d\ge5$. A ratio $-2$ gives $81-8d=0\bmod7$,
so $d\ge4$. Both exceed the budget. Reversing the row pair excludes
the inverse ratios as well. Hence all entries of $u$ agree up to
sign, contradicting isotropy since $7\nmid11$.

This rules out the displayed tensor construction in either order
for any labelling of the 99 positions. The argument does not imply
that all codes are contained in a space of this form.

## Equiangular sign vectors

This paper argument uses ordinary integer dot products. Let $M$ be the
maximum size of a family of vectors in $`\{-1,0,1\}^{99}`$ each having
exactly one zero and with absolute dot product 49 between any two
distinct members. There is no prescribed number of positive entries.
The [locked existence problem](../lean/Conway99/MathlibStatement.lean)
has a positive answer exactly when $M=99$. The maximal-minor
argument below excludes $M=98$. The stronger
[completion argument](#completion-from-88-vectors) excludes the
entire interval from 88 to 98. The [extension to 87](extension_87.md)
excludes 87 as well.

### Recovering a graph at equality

Two vectors cannot have the same zero position, since their dot
product would be even. This gives $M\le99$. Orient the vectors by
negating individual members so that all have positive dot product
with the first one. If two others had dot product $-49$, subtracting
them both from the first would give squared norm $3\cdot98-6\cdot49=0$.
This is impossible at a coordinate away from the three zeros, where
the difference of the three signs is odd.

For 99 members put the oriented vectors in the columns of $S$,
ordered to have zero diagonal. Then
```math
 S^tS=49(I+J).
```
Write $y=S\mathbf1$. Conjugating this identity by $S$ and using
$S^ty=4900\mathbf1$ gives $SS^t=49I+yy^t/100$. Each row has
squared norm 98, so $|y_i|=70$. Negate rows as needed to make all
row sums $-70$. The column sums are then also $-70$. Write
$S=I+2A-J$ for a binary hollow matrix $A$. Its row and column
sums are 14. For $i\ne j$ the Gram equation gives
```math
 A_{ij}+A_{ji}+2(A^tA)_{ij}=4.
```
Parity forces symmetry, then the common-neighbour counts follow.
Conversely any graph gives the required columns by the
[Seidel identity](#a-certificate-on-all-99-coordinates).

### Completion from 98 vectors

Let $X$ have 98 oriented columns with zeros in positions 1 through
98 respectively. Negate coordinates so $y=X\mathbf1$ is nonnegative.
We have $X^tX=49(I+J)$ of size 98. There is a rational vector $g$
perpendicular to the columns with squared norm $49\cdot99$.
Indeed the vector of signed maximal minors has squared norm
$\det(X^tX)=7^{196}\cdot99$ by Cauchy–Binet, so divide it by $7^{97}$.
The projection $X(X^tX)^{-1}X^t$ equals $I-gg^t/(49\cdot99)$. Thus
```math
 99XX^t=99\cdot49 I+yy^t-gg^t.
```
The diagonal shows $g_i^2$ integral, hence $g_i$ integral.

For $i\le98$ the row has 97 signs, so $y_i$ is odd, at most 97,
and $y_i^2-g_i^2=4752$. The positive integers
$a=(y_i-|g_i|)/2$ and $b=(y_i+|g_i|)/2$ are of opposite parity with
$ab=1188=4\cdot3^3\cdot11$. From $a\le b$ and $a+b\le97$ we get
$15\le a\le34$. If $a$ were even then $a/4$ would be an odd divisor
of 297 between 4 and 8. None exists. The odd divisors in the interval
for $a$ are 27 and 33. Consequently $y_i$ is 69 or 71.

Let $h$ count the rows among these 98 with sum 71. Since
$`\|y\|^2=49\cdot98\cdot99`$, we obtain
```math
 y_{99}^2=8820-280h.
```
Thus the squarefree integer 70 divides $y_{99}$. The last diagonal
equation $y_{99}^2-g_{99}^2=4851$ and $y_{99}\le98$ give
$y_{99}=70$, $h=14$. Choose $g_{99}=7$. The last column of the
matrix identity now gives $g_i\equiv10y_i\bmod99$. Together with
the known squares this gives $g_i=-3$ for $y_i=69$ and $g_i=17$
for $y_i=71$.

It follows that
```math
 z=(y-10g)/99
```
has entries $+1,-1,0$ respectively on the rows of sum $69,71,70$.
Also $X^tz=49\mathbf1$ and $`\|z\|^2=98`$. This is the missing column.
The only other real solution with these dot products and norm is
$(y+10g)/99$, whose last coordinate is $140/99$. Undoing the sign
and coordinate choices gives a unique completing line.

### A limit of the two-point bound

Here is a direct check of one possible disproof method. On all the
one-zero sign vectors consider the semidefinite bound maximizing
the sum of entries of a positive semidefinite, entrywise nonnegative
matrix of trace one, with zero entries between distinct incompatible
vectors. A family gives a feasible matrix by taking the outer product
of its indicator and dividing by its size. The bound is at most 99
by partitioning vectors by their zero position. Within each part the
Gram vectors of a feasible matrix are orthogonal, so the 99 part
sums have total squared norm one when their squared norms are added.
The squared norm of their sum is at most 99.

This bound attains 99 even if compatibility requires the signed dot
product $+49$. In each part put the uniform law on its $2^{98}$
words. Use this law diagonally for the block within that part. For
each pair of distinct parts use the uniform joint law on pairs with
dot product 49. Divide the resulting matrix by 99. Its trace is one
and its entries sum to 99.

For positivity use the Walsh characters in each part, indexed by
subsets of its 98 sign coordinates. In a cross block the joint law
is invariant under simultaneous coordinate sign changes, so different
subsets have zero correlation. A common subset of size $t$ gives the
mean product $c_t$ of $t$ signs sampled without replacement from 73
positive and 24 negative signs on the 97 shared coordinates. Thus,
up to positive scaling, the block for that subset has size $99-t$,
diagonal one and off-diagonal $c_t$. The size-one blocks are automatic.
The required inequalities for the others are $c_t\le1$ and
$1+(98-t)c_t\ge0$.

For completeness $c_{97-t}=c_t$ since the product of all signs is
positive. Multiplying a product of $t$ signs by the total sign sum
49 gives
```math
 (97-t)c_{t+1}=49c_t-tc_{t-1}.
```
Starting at $c_0=1,c_1=49/97$, the ratio $c_{t+1}/c_t$ is at
least $1/3$ through $t=6$, since $(49-3t)/(97-t)\ge1/3$ there.
For $8\le t\le89$, Walsh Parseval applied to the uniform probability
mass function on the weight-24 layer gives
```math
 \binom{97}{t}c_t^2\le
 \sum_{j=0}^{97}\binom{97}{j}c_j^2
 =2^{97}/\binom{97}{24}.
```
Since $98^2 2^{97}<\binom{97}{8}\binom{97}{24}$, this gives
$|c_t|<1/98$ on the middle interval. This verifies positivity
and shows why this particular semidefinite bound cannot separate
86 from 99. The witness prescribes pair laws only. Joint
realizability of 87 words remains undecided.

## Completion from 88 vectors

**Paper argument, outside Lean.** Let $M$ be the maximum in
[equiangular sign vectors](#equiangular-sign-vectors). Then
```math
 M\le 87\quad\text{or}\quad M=99.
```
In the second case a Conway graph exists. More precisely, every
family of 88 such lines extends uniquely to 99. The argument proves existence
of a completion from the stated partial data. It assumes no initial
graph. Compare [uniqueness given labelled rows](archive/adjacency_rigidity.md).

### Symmetry on the prescribed columns

Orient all dot products to be positive as before. Order the holes
first and put the columns in a $99$ by $88$ matrix $X$. Change row
signs so that $y=X\mathbf1\ge0$. Since $X^t X=49(I+J)$, the orthogonal
projection onto the column space is
```math
 (XX^t-yy^t/89)/49 .
```
Its diagonal is at most one. On the first 88 rows $y_i$ is odd with
$y_i^2\ge89(87-49)$, hence at least 59 in value. On the others it is
even with $y_i^2\ge89(88-49)$, hence at least 60. Each row has at most
14 negative entries. Put $T=\sum y_i$. By Cauchy–Schwarz
```math
 T^2\le99\cdot49\cdot88\cdot89 <6164^2.
```
In column $j$ let $b_j$ count the negative signs. Since
$X^ty=49\cdot89\mathbf1$,
```math
 59(1+2b_j)\le y_j+2\sum_{X_{ij}=-1}y_i=T-4361<1803.
```
Thus $b_j\le14$. Also $T=70\cdot88+2\sum(14-b_j)$, so there is at most
one unit of total deficiency.

Write $B$ for the negative-entry indicator. For distinct columns
$i,j$ the 97 common signs disagree 24 times. Consequently
```math
 b_i+b_j-B_{ij}-B_{ji}-2(B^tB)_{ij}=24.
```
If one column had weight 13, it would have exactly one directed
contact with each of the 87 others. Its row and column together have
at most 27 contacts. Hence all weights are 14, and the same equation
forces $B_{ij}=B_{ji}$ for all prescribed indices.

### A rational completion

For $j\le88$ put $r_j=e_j+2B_j$ with $B_j$ the column of $B$.
These vectors have sum of coordinates 29, and their Gram matrix is
$49I+8J$ since $X_j=\mathbf1-r_j$. On $\mathbf1^\perp$ prescribe
```math
 u_j=e_j-\mathbf1/99\longmapsto
 w_j=(r_j-29\mathbf1/99)/7 .
```
The two Gram matrices agree and $u_i^tw_j=u_j^tw_i$. The spans of
$u_j+w_j$ and $u_j-w_j$ are therefore perpendicular. Act by $-1$ on
the latter span and by $+1$ on its orthogonal complement in
$\mathbf1^\perp$. This rational symmetric involution interchanges
$u_j,w_j$. Rationality follows by taking a rational basis of the span
and inverting its Gram matrix.

Let $R$ be seven times the involution there and act by 29 on the
constants. Then $A=(R-I)/2$ is rational and symmetric, agrees with
the 88 columns of $B$ and satisfies
```math
 A\mathbf1=14\mathbf1,\qquad A^2+A=12I+2J .
```
The trace is divisible by seven because the remaining 98 eigenvalues
are 3 or $-4$ and $14+98\cdot3=308$. Every integral row is binary
and hollow, by the identity
```math
 A_{ii}^2+\sum_{j\ne i} A_{ij}(A_{ij}-1)=0 .
```
It remains to show that a matrix with these properties and at most
11 nonintegral rows admits an integral completion preserving all its
integral rows. We allow a change to the nonintegral block.

### Counts on the nonintegral block

Suppose there are $s>0$ nonintegral rows. Order them last and write
```math
 A=\begin{pmatrix} C&D\\ D^t&F\end{pmatrix},
 \qquad G=F+I/2,\qquad d=F\mathbf1,\qquad a=D\mathbf1 .
```
All entries of $C,D$ are binary and $C$ is hollow. We have
```math
 D^t\mathbf1=14\mathbf1-d,\quad
 D^tD=\tfrac{49}4 I+2J-G^2,\quad
 DF=2J-(C+I)D .
```
In particular $d_i$ is integral and nonnegative since
$`\|G_i\|^2=d_i+1/4`$. The sum of the $d_i$ is even by the degree
equations on $C$. Both $F^2+F$ and $DF$ are integral.

Let $v_i$ denote row $i$ of $F$ modulo $\mathbb Z^s$, a nonzero
element of $(\mathbb Q/\mathbb Z)^s$. Their sum is zero. Each row
of $D$ selects a zero-sum subfamily, so no $a_j$ is one. Summing
the displayed Gram equation gives
```math
 L:=\sum_j a_j(a_j-2)=s(2s-16)-\sum_i d_i(d_i-1).
 \tag{1}
```
In particular $8\le s\le11$. Partition the indices by equality of
$v_i$ up to sign. For any union $U$ of classes, a row of $D$
meeting $U$ exactly once must have size at least three. In fact
this holds for any $U$ with no opposite pair across its cut.

Put $k=|U|$, $b=\sum_{i\in U}d_i$ and let $\sigma$ count such rows.
For $z=D\mathbf1_U$, the pointwise bound
$[z_j=1]\ge2z_j-z_j^2$ gives
```math
 \sigma\ge (63/4-2k)k-2b+\|G\mathbf1_U\|^2
 \ge (63/4-2k)k-2b+(b+k/2)^2/s .
 \tag{2}
```
The last step uses $G\mathbf1=d+\mathbf1/2$. In particular
$\sigma\ge(67/4-2k)k-s$ by completing the square.

Here are the consequences of (1) and (2) for the classes.

* For $s\le9$ there is just one class. A smaller side of a proper cut
  has $k\le4$. The last bound in (2) exceeds $6\ge L/3$
  throughout $2\le k\le4$, by concavity. A singleton would have
  $\sigma=14-d_i\ge10$ because $d_i(d_i-1)\le18$.
* For $s=10$ a smaller side cannot have size 2 through 5, since the
  same bound exceeds $40/3$. For $s=11$ it excludes 4 and 5.
  To exclude 3, use $3\sigma+\sum_{i\in U}d_i(d_i-1)\le66$.
  The left side is at least
  $351/4-7b+3(b+3/2)^2/11+b^2/3\ge363/5>66$
  by completing the square. Thus for $s=10,11$ there is one class of
  size at least $s-1,s-2$ respectively. Indeed if all classes were
  small, their unions could reach a forbidden size by adding one
  class at a time.
* If just one index $i$ lies outside the large class, it occurs in
  a row of size three. Otherwise (1) requires
  $8(14-d_i)+d_i(d_i-1)\le66$, impossible.
* If two indices $i,j$ lie outside, $s=11$. Apply (2) to this pair.
  With $b=d_i+d_j$,
  ```math
  66\ge3\sigma+d_i(d_i-1)+d_j(d_j-1)
  \ge 141/2-7b+3(b+1)^2/11+d_i^2+d_j^2.
  \tag{3}
  ```
  The last expression is at least $974/17>56$, using $d_i^2+d_j^2\ge b^2/2$
  and completing the square. Thus at most one of the $\sigma$
  rows has size four or larger, since each costs at least five
  extra in (1). Also both $d_i,d_j$ are at most five. For example
  $d_i\ge6$ would give $d_i^2\ge12d_i-36$ and the expression in
  (3) is then minimized for fixed $d_j\ge0$ at the lower endpoint
  $d_i=6$ in this bound. There it is
  $129/2-7d_j+3(d_j+7)^2/11+d_j^2\ge607/8>66$.
  The common column count $(D^tD)_{ij}$ is at most
  $2+\sqrt{(d_i+1/4)(d_j+1/4)}\le 29/4$, hence at most seven.
  Each index therefore occurs on its own in at least $14-5-7=2$
  of these rows, and hence at least once in a triple with two
  members of the large class.

### The fractional parts

Take a representative $v$ of the large class. The triple condition
just proved shows that each exceptional row represents $2v$ or
$-2v$. Thus $v_i=x_i v$ where $x_i=\pm1$ in the large class,
$x_i=\pm2$ elsewhere. Choose the sign so some $x_i=1$.
By symmetry, with $\alpha=F_{ii}\bmod1$ at such an index,
```math
 F=K+\alpha xx^t,\qquad K\text{ integral and symmetric}.
```
Indeed $F_{ji}\equiv x_j F_{ii}$ and $F_{j\ell}\equiv x_j F_{i\ell}$.
Write $q>1$ for the reduced denominator of $\alpha$. Set $n=x^tx$.
The sum condition and the integrality of $F^2+F$ yield
```math
 q\mid\mathbf1^t x,\qquad q\mid n,\qquad
 2x_i(Gx)_i\equiv n\alpha\pmod q\quad (|x_i|=1).
 \tag{4}
```
In fact the diagonal of $F^2+F$ at a unit position, modulo integers,
is $\alpha(2x_i(Kx)_i+1+n\alpha)$. Writing $\alpha=p/q$ in lowest
terms and multiplying by $q^2$ gives $q\mid n$. Substitution gives
the last congruence. In particular $Fx$ is integral. Also $Dx$ has
all entries divisible by $q$, since the order of $v$ is $q$.

In every case $D$ has a row of size two. Otherwise
$L\ge\sum a_j=14s-\sum d_i$, while (1) and Cauchy–Schwarz give
$\sum d_i\le3s$, contradicting $L\le6s$.

For $s=8$, (1) implies that $d_i\le1$ and all nonempty rows have
size two. If $q=2$ then every off-diagonal entry of $G$ is a half
integer of magnitude at least $1/2$, contrary to the squared row
norm at most $5/4$. For $q>2$ every row of size two joins opposite
signs. Any pair occurs at most $2+5/4<4$ times by the Gram equation.
Each index occurs at least 13 times, forcing at least five indices
of each sign, a contradiction.

For $s=9$, (4) gives $q=3$ or 9 and $|\sum x_i|\ge3$. Then
$|\mathbf1^t Dx|\ge42-\sum d_i\ge24$, since (1) gives
$\sum d_i\le18$. But pairs cancel and the rows of size at least
three contribute at most $L\le18$ in absolute value.

For $s=10$ with one exception, or $s=11$ with two, the value of
$n$ is 13 or 17 respectively. It is prime and exceeds
$\sum |x_i|$, whereas $\sum x_i$ is odd. This contradicts (4).
For $s=11$ with no exception, $q=11$ and all signs are the same,
contrary to a row of size two.

### A kernel observation

Suppose $s=10$ or 11, $Dx=0$ and every $x_i$ is nonzero. Then
$\ker D$ over the reals is spanned by $x$. To see this, take
$u\in\ker D$ and partition the indices by $u_i/x_i$. A row of size
two can only join equal ratios. Thus (2) and all the cut bounds
through (3) apply to unions of ratio classes. Some ratio occurs
on all but at most two indices. Subtracting that multiple of $x$
from $u$ gives a null vector supported on at most two indices.
Such a vector vanishes, since its support can meet no row exactly
once and (2) is strictly positive for $k=1,2$.

If in addition $\mathbf1^tx=0$, then $DFx=0$ and $G^2x=49x/4$.
Consequently $2Gx=\varepsilon 7x$ for $\varepsilon=\pm1$.

For $s=11$ with one exception, $n=14$ and the exception rules out
$q=2$. Thus $7\mid q$. The sum of the $x_i$ is even of magnitude
at most 12 and must vanish by (4). Both sign totals in absolute
value are six, so $Dx=0$. The kernel observation and (4) now give
$\varepsilon 7\equiv14\alpha\bmod q$, impossible modulo seven since
$\alpha$ has reduced denominator 7 or 14.

### Ten rows in one class

It remains to consider $s=10$ with all $|x_i|=1$.

If $q=2$, all entries of $F$ are half integers with fractional
part $1/2$. Expanding $F^2+F$ with $F=H+J/2$ and $H$ integral shows
that all $d_i$ have the same parity. Indeed $(HJ+JH)/2$ is integral,
since $(10/4+1/2)J$ is integral. Also
```math
 d_i=2+G_{ii}^2+2h_i
```
for some nonnegative integer $h_i$, since each of the nine other
squares is $1/4$ plus an even integer. If all $d_i$ were odd, (1)
would require $60\le40$. Hence they are even and $G_{ii}$ is even.
A nonzero $G_{ii}$ would give $d_i\ge6$ and
$\sum d_j(d_j-1)\ge30+9\cdot2>40$. Thus $G$ has zero diagonal,
so $\mathop{\mathrm{tr}}F=-5$, contrary to divisibility by seven.

Otherwise $q=5$ or 10. The sum of the signs is even, divisible by
$q$, and cannot have magnitude ten because some pair cancels.
Thus $\mathbf1^t x=0$. Each entry of $Dx$ is $0$ or $\pm5$. Let
$r$ count the nonzero entries. Every such row costs at least 15
in (1), so $r\le2$. If $r>0$, necessarily $q=5$ as $Dx$ has
a nonzero entry divisible by $q$ of magnitude at most five. Thus
$\sum d_i(d_i-1)\le25$ and each $d_i\ge1$ because nine nonintegral
off-diagonal squares contribute at least $9/25>1/4$. We have
$|d^tx|<10$. Otherwise one group of five has total at least 15,
contributing at least 30 by Cauchy–Schwarz. Also $d^tx$ is even
and divisible by five, so it vanishes. Hence $r=2$ if positive.

To exclude $r=2$, put $z_i=2x_i(Gx)_i$. These are odd integers,
all congruent modulo ten by (4) and parity. Orthogonal projection
of row $i$ of $G$ onto the perpendicular vectors $\mathbf1,x$ gives
```math
 z_i^2\le4\big(10(d_i+1/4)-(d_i+1/2)^2\big)\le90.
```
Since $x^tG^2 x=490/4-25r$, we would have $\sum z_i^2=290$.
Up to an overall sign, a common odd residue with $|z_i|\le9$
allows only $`\{1,-9\}`$, $`\{3,-7\}`$ or $`\{5,-5\}`$. The first
would require $80\mid(290-10)$ and the last gives 250. Thus
there must be five 3s and five $-7$s, up to sign. Their sum
is divisible by four. Yet
```math
 \sum z_i=2x^tFx+10\equiv2\pmod4 .
```
Indeed $x^tKx\equiv\mathbf1^tK\mathbf1=\sum d_i\bmod2$ and
$100\alpha$ is even. This excludes $r=2$.

We now have $Dx=0$, so $2Gx=\varepsilon7x$ as above. Replace
```math
 F\quad\text{by}\quad F'=F-\varepsilon7xx^t/10 .
```
This reverses the sign of $G$ on $\mathbb R x$ and preserves $G^2$,
$DF$ and $d$. Thus the full symmetric matrix still satisfies both
graph equations and has trace divisible by seven. By (4),
$10\alpha-\varepsilon7$ is divisible by $q$, so $F'$ is integral
or has all its entries half integral with fractional part $1/2$.
The latter case was excluded for every such block above. Hence
$F'$ is integral. This completes the proof.

The resulting adjacency matrix gives the original 88 columns of
$J-I-2A$. Undoing all sign changes and permutations produces the
required 99 lines. In particular, even an upper bound of 98 for
$M$ would now imply an upper bound of 87. The argument gives no
family of 88 and no upper bound below 99.

### Integrality of the original rational completion

In fact the exceptional sign reversal in the proof cannot arise.
It would produce a graph with a balanced vector $x$ on ten vertices,
five entries of each sign and zero elsewhere, with eigenvalue 3 or
$-4$. Its reduction modulo seven is nonzero and belongs to the
[centered kernel](#a-restriction-on-the-dual-code), contradicting
the bound 12 there. Thus every rational symmetric solution of the
two graph equations with at least 88 integral rows is integral.

### Uniqueness for the prescribed lines

Orient and order the initial 88 columns as above. In any full
extension, orient the remaining columns to agree with the first.
All dot products are then positive. The full row sums have magnitude
70 by [the Gram identity](#recovering-a-graph-at-equality). Each is
positive because the partial sum is at least 59 and only 11 signs
are added. Thus the full sign matrix, with columns ordered by holes,
must equal $J-I-2A$ for a graph agreeing with the same 88 columns.

Write $C,D,F$ for its blocks, with $F$ of size 11. The space
$H=\ker D\cap\mathbf1^\perp$ on those 11 positions is invariant
under $F$ by $DF=2J-(C+I)D$ and $F\mathbf1=14\mathbf1-D^t\mathbf1$.
If nonzero, it gives a rational eigenvector of $A$ supported on
these 11 positions, since the restricted polynomial divides
$(t-3)(t+4)$. Clear denominators and divide by the common divisor
of the entries. Reduction modulo seven then contradicts the
[centered support bound](#a-restriction-on-the-dual-code).
Thus $H=0$. The difference of any two completions has each column
of its last block in $H$ by the same block identities. The graphs
coincide, proving uniqueness of the completing lines. This also
follows from [labelled row rigidity](archive/adjacency_rigidity.md)
after the sign normalization.

### The parity condition on a square factor

For comparison, one can ask for an integral matrix $R$ with
$R^tR=49I+8J$ of order 99 whose reduction modulo two is a permutation
matrix. These conditions alone suffice for a graph. To see this,
let $y=R\mathbf1$. Then
```math
 RR^t=49I+8yy^t/29^2,\qquad \|y\|^2=99\cdot29^2.
```
The diagonal implies $29\mid y_i$ and parity makes every $y_i$ odd.
Thus every $|y_i|=29$. Normalize row signs and permute rows to give
$y=29\mathbf1$ and $R\equiv I\bmod2$. The column sums are 29 by
$R^ty=29^2\mathbf1$. Each column of $R-J$ now has one even entry
and 98 odd entries and squared norm $57-58+99=98$. Consequently it
has one zero and 98 signs. The off-diagonal dot products are 49,
so [recovery at equality](#recovering-a-graph-at-equality) applies.
Conversely take $R=I+2A$ from a graph. This argument retains the
parity condition throughout.

## Short dependencies over seven

**Paper argument.** For a graph let $S=I+2A-J$ over $\mathbb F_7$.
For the full kernel and the kernel with coordinate sum zero respectively
the following hold.

* All nonzero words of weight at most 11 in $\ker S$ are precisely the
  nonzero scalar multiples of indicators of induced $3$ by $3$ rook
  graphs. In particular these words have weight nine.
* All nonzero centered words of weight at most 12 in $\ker S$ are
  precisely the nonzero scalar multiples of differences of indicators
  of two disjoint triangular prisms with no edge between them. These
  words have weight twelve.

Thus a set of at most 11 columns of $S$ is dependent exactly when it
contains a grid. For the matrix obtained by adjoining the all-ones
row, a set of at most 12 columns is dependent exactly when it contains
the two prisms above. These conclusions concern arbitrary coordinates.

### Nonzero coordinate sum

Normalize a noncentered word $x$ to have sum two. Then
$Ax=3x+\mathbf1$ in the field. Write $X$ for its support, $t=|X|\le11$,
$d_i$ for the degree in $X$ and $l_i$ for the number of neighbours
of $i$ of degree one in $X$. Call an index of $X$ ordinary if its
coefficient is one, and let $u$ count ordinary indices. Every exterior
vertex sees coefficients summing to one. Thus it has at least one
contact, and a single contact is ordinary. There are at least
```math
 2(99-t)-14t+\sum_{i\in X}d_i=198-16t+\sum_{i\in X}d_i
 \tag{5}
```
single contacts. This is at most $14u$, so $u\ge2$.

For a nonordinary index $i$ put $`r_i=|\{j\in X:x_j=1-x_i,\ j\ne i\}|`$.
An exterior neighbour of $i$ has at least two contacts and for
exactly two contacts the other coefficient is $1-x_i$. The same
count as in [the centered estimate](#a-restriction-on-the-dual-code)
therefore gives
```math
 2r_i\ge30-2t+\sum_{j\sim i,\ j\in X}(d_j-2)
       \ge8-l_i .
 \tag{6}
```
A degree-one vertex with coefficient $a$ has neighbour of coefficient
$1+3a$. In particular ordinary leaves are attached only to coefficient
four.

Consider a class $`\{a,1-a\}`$ of nonordinary coefficients with
$a\ne4$, of total size $k>0$. Its two sides are distinct. All leaves
attached to it are nonordinary, so summing (6) gives
$k^2\ge8k-(t-u)\ge8k-9$. This excludes $2\le k\le6$ by concavity.
A singleton needs eight nonordinary leaves. This costs at least 16
in the degree sum and leaves room for at most two ordinary vertices,
contrary to (5).

We have $k\le9$. If the smaller side has at most three members and
$k\ge7$, every member of the larger side needs at least two leaves.
There would be at least four such centres and eight distinct leaves,
impossible. Thus both sides have at least four members. There are
at least four indices in the class of positive degree since a vertex
of degree zero must have coefficient two. Two ordinary vertices
alone would now be insufficient. Indeed if $u=2$ then $t=11$ by
(5), with degree sum at most six. If a coefficient four occurs it
has positive degree, and both ordinary vertices have positive degree
as well. Otherwise both ordinary vertices have degree at least two.
Either way the sum exceeds six. Hence $u\ge3$, forcing $t=11$,
$k=8$ and four members of each side. The coefficient sum would be
$3+4=0$ in the field, impossible.

Only coefficients one and four remain. If $b=t-u$ coefficients
are four then $t+3b\equiv2\bmod7$. For $t\le9$, (5) gives $u\ge4$,
so $b\le5$. If $b>0$, (6) with $30-2t\ge12$ would require
$b(14-2b)>9-b$ ordinary leaves. At $t=10$ the congruence and $u\ge2$
give $b=2$, and at $t=11$ they give $b=4$. These require respectively
16 and eight ordinary leaves, exceeding $u$. Thus $b=0$ and $t=9$
since (5) implies $t\ge7$.

Every internal degree is now four and the $9\cdot10=90$ exterior
contacts meet the 90 outside vertices once each. The induced graph
inherits both common-neighbour numbers. It is the rook graph. At
a vertex the neighbours form two matched pairs. The four remaining
vertices correspond to the four choices of one from each pair. The
two choices sharing either specified neighbour must be adjacent
by the triangle condition on their edges to that neighbour. This
fills every degree. Conversely in a grid each pair already has all
its common neighbours inside, so the 90 contacts are distinct and
its indicator satisfies $Ax=3x+\mathbf1$ over the integers.

### Centered words of weight twelve

The [earlier estimate](#a-restriction-on-the-dual-code) leaves only
$t=12$. Now $Ax=3x$ in the field. For $r_i$ counting coefficients
opposite to $x_i$, the same argument gives
```math
 2r_i\ge6+\sum_{j\sim i,\ j\in X}(d_j-2)\ge6-l_i.
 \tag{7}
```
There are no isolated vertices. A leaf has neighbour of coefficient
three times its own. Its own number of opposite coefficients is at
least $(4+d_j)/2$ when the neighbour is $j$.

Suppose two or more classes up to sign occur. Let $k\le6$ be the
smallest class size. All leaves attached to that class lie outside
it. Thus $4\lfloor k^2/4\rfloor\ge7k-12$ by (7), ruling out $k=3$.

* For $k=1$ the unique member has at least six leaves of one
  coefficient $a$. They require at least five opposite coefficients.
  This accounts for all vertices and gives sum $3a+6a-5a\ne0$.
* For $k=2$ the two members must be opposite since otherwise each
  needs six leaves. They have values $3a,-3a$ and each needs four
  leaves. These leaves all belong to the same class up to sign.
  A third class would need both remaining vertices and at least
  eight more leaves, impossible. The sum condition therefore gives
  five entries each of $a,-a$. The two centres cannot be adjacent.
  Otherwise (7) for either gives at least $6-5+(5-2)=4$ on the
  right and two on the left. At the $3a$ centre the neighbour sum,
  divided by $a$, is now between three and five, whereas it must be
  $9\equiv2$.
* For $k=4$ the two sides each have size two, since three members
  with at most one opposite each need four leaves apiece. All eight
  other vertices are leaves, two per centre. The centres are
  $\pm3a$ and the leaves $\pm a$. No two centres are adjacent.
  Each centre already gets the required sum from its leaves, so
  any further neighbours among centres would have to balance in
  signs. This would give degree at least four at both ends of a
  centre edge, contradicting (7) at either end. Every centre has
  twelve exterior neighbours. At most four have two contacts and
  the total number of other contacts is $2(12-1)-2=20$.
  Hence exactly eight neighbours have three contacts. A triple
  summing to zero containing $3a$ must contain the other $3a$
  and an $a$. The centres with coefficient $3a$ would have at
  least eight common neighbours.
* For $k=5$ at least three members of one sign each need two
  leaves of the same coefficient. Each leaf needs at least three
  opposites. This requires nine vertices outside the class.
* For $k=6$ there are two classes. Scale them to $\pm1,\pm3$,
  possible since multiplying a sign class by three cycles the
  three classes. No leaf can be attached to a unit coefficient.
  Hence (7) forces three entries of each unit sign, with equality
  at every unit position. The sum condition gives three entries
  of each other sign as well. Every neighbour in $X$ of a unit
  position has degree two. Equality in the exterior count means
  that at a unit position there are six exterior neighbours with
  two contacts and $8-d_i$ with three. A triple through $+1$
  requires two $+3$s. There are at most six such triples by the
  common-neighbour bound on pairs of $+3$s. The same holds for
  negative signs. Thus the degree sum at the six unit positions
  is at least $6\cdot8-12=36$. Counting from the targets of these
  incidences gives at most $12\cdot2=24$.

There is just one class. Scale to signs. The sum condition gives
six of each sign and each internal degree is at least three. A
vertex meeting the opposite sign has degree at least four. If its
degree is four then all four neighbours have opposite sign, by the
equation modulo seven. All four therefore have degree at least four,
violating (7) since $2r_i=12$. If a cross edge remains, both ends
now have degree at least five. At either end its neighbour contributes
at least three to the sum in (7) and the other four contribute at
least one each, again impossible. The two sides are therefore
anticomplete and each is cubic. A cubic simple graph on six vertices
is the complement of a six-cycle or of two triangles. The latter
gives three common neighbours to a pair. The former is a triangular
prism.

Conversely, the difference of the two prism indicators is centered
and has adjacency Rayleigh quotient three when there are no edges
between them. Since three is the largest eigenvalue off the constants,
this difference is a real eigenvector, and reducing it gives the
claimed word.

### The row code has minimum distance at least fourteen

Let $W$ be the row span of $S$ over $\mathbb F_7$. In fact, any
nonzero $x\in\ker S$ with $\sum x_i=x^tx=0$ has weight at least
14. The assertion for $W$ follows from $S^2=49(I+J)$ and the row
sum $-70$ before reduction. In particular deleting any 13 columns
preserves the rank over $\mathbb F_7$. The two prism indicators
with opposite signs have squared norm 12, nonzero in the field,
so only weight 13 remains to exclude.

At weight 13 the inequality (7) holds with 4 in place of 6, by
the same count. In particular a leaf adjacent to a vertex of
degree $d$ needs at least $(d+2)/2$ opposites. There are three
possible nonzero classes up to sign. If all three occur at least
four times, their sizes are $4,4,5$. Four of each already contribute
$4(1+4+9)=0$ modulo seven, and the extra square cannot vanish.
Choose a smallest class, allowing empty classes, and scale it to
$`\{\pm3\}`$. Let $k\le3$ be its size and $a,b$ the sizes for
$`\{\pm1\},\{\pm2\}`$. Isotropy gives
```math
 a+b=13-k,\qquad 3b\equiv1-k\pmod7 .
```
Leaves attached to coefficients $\pm3$ have coefficients $\pm1$,
respectively.

If $k=1$, choose the sign of the sole centre to give coefficient 3.
It needs four positive unit leaves which in turn need at least three
negative units. Thus $b\le5$ and the congruence gives $b=0$.
Among the twelve units the number positive is at least four and
the sum condition forces it to be eight. The indicated integer lift
$z$ therefore has sum seven and squared norm 21. The integral vector
$Sz/7$ has squared norm $21+49=70$ but has odd entries at all 86
exterior coordinates, impossible.

If $k=2$, the two centres together need at least four leaves, so
$b\le7$ and the congruence gives $b=2$. Those two indices in turn
need four leaves of class $`\{\pm3\}`$, impossible.

If $k=3$, at least two of one sign need two leaves each, so $b=4$
and $a=6$. All three centres cannot have the same sign since each
would then need four leaves. With two positive centres the four
positive unit leaves need at least two negative units, filling
the class. The four coefficients of magnitude two must split evenly.
Otherwise at least three of one sign would need at least six leaves
of magnitude three. The resulting coefficient sum is $2+3$ modulo
seven, impossible.

For $k=0$ the congruence gives $b=5$ or 12. In the second case
rescale to make the twelve repeated magnitudes one. The other
magnitude then becomes three, already excluded by the argument for
one centre, which did not use minimality.
Hence $b=5$. No leaf can be attached to a vertex of magnitude two,
since such a leaf would have magnitude three. The five therefore
split three to two. Choose the sign with three positive twos. The
eight units split into three positive and five negative by the sum
condition. In particular the indicated integral lift $z$ is centered
over the integers, with squared norm 28.

### The two integral components at norm 28

Since $Sz=0$ modulo seven and $z$ is centered, the two orthogonal
eigencomponents
```math
 u=(A+4I)z/7,\qquad v=(3I-A)z/7
```
are integral and have eigenvalues 3 and $-4$, respectively.
If $z=u$, each of the three positive twos must see positive mass
at least six among the available seven. This requires the other two
twos and at least two positive units. The resulting triangle would
need six contacts with the three positive units. If $z=v$, each
positive two needs negative mass at least eight among the available
nine. Both negative twos must neighbour all three, again impossible.

Suppose both components are nonzero. The
[positive support bound](../lean/Conway99/SquareSyzygyPositiveDistance.lean#L41)
gives $|\mathop{\mathrm{supp}}u|\ge12$. For clarity, at a positive
maximum $u_i$ with $P$ its positive set,
```math
 9u_i\le3\sum_{j\sim i,\ j\in P}u_j
 \le u_i\sum_{j\sim i,\ j\in P}|N(j)\cap P|\le2(|P|-1)u_i .
```
The last inequality combines the contribution from $i$ and its
positive neighbours, using one common neighbour on an edge. Apply
this also to $-u$. For $v$ the [negative eigenvector estimate](archive/earlier_results.md#eigenvectors-and-lattices)
gives $`\|v\|^2\ge14`$ and, with $h=\sum v_i^+$,
$`\|v\|^2\le h^2-5h`$, by adding the two inequalities of Step 56.
The norms are even and sum to 28. Thus $`\|u\|^2\le14`$ and
$`\|v\|^2\le16`$. Both vectors have only entries $0,\pm1$. A larger
magnitude in $u$ would cost at least $12+3$. For $v$ it would give
$`2h\le\|v\|^2-2\le14`$, hence $`\|v\|^2\le14`$ and then $2h\le12$,
a contradiction. The supports overlap in exactly ten vertices since
their symmetric difference consists of the eight odd entries of $z$.

Both sign sets of $v$ are independent. Indeed each has size
$h=7$ or 8. Write $e_+,e_-$ for their internal edge counts and
$p_j$ for the number of positive neighbours. The adjacency equation
gives
```math
 2h(h-1)-2e_+=\sum_j p_j(p_j-1)\ge12h+16e_- .
```
For the inequality, on a negative vertex with $b$ negative neighbours
use $p_j=4+b$ and $(4+b)(3+b)\ge12+8b$. Interchanging signs gives
$18(e_++e_-)\le4h(h-7)\le32$. The two counts agree by counting
cross edges from both sides, hence vanish. When $h=7$ equality
also implies that every exterior vertex sees at most one member of
each sign set of $v$.

If $`\|u\|^2=12`$ then its sign sets are prisms by the centered
classification. Each meets an independent set in at most two
vertices. The total overlap is at most eight, impossible.

Otherwise $h=7$ and each sign set of $u$ has seven vertices and
minimum internal degree at least three. In such a set $U$ no
independent set has size four. Four would all have to see the three
remaining vertices. If $U$ meets one sign set of $v$ in a triple,
that independent triple needs at least nine contacts with the other
four points of $U$. The sum of the binomial coefficients
$\binom{c_j}{2}$ of their four contact counts is at most six by
the common-neighbour bound. At total at least nine, convexity
forces exactly $3,2,2,2$. Hence all four lie in the support of $v$,
because exterior points see at most one of the triple. They must
all belong to the opposite sign, giving an independent four.
Thus every sign intersection has size at most two, again contrary
to overlap ten. This finishes the distance estimate on paper.
