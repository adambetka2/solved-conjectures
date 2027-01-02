# Graphs related to Conway's 99-graph

## Questions and scope

The target is [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf),
the existence of a simple strongly regular graph with parameters
$(99,14,1,2)$. [Brouwer's table](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html)
still lists the case as undecided. This note considers construction.
It imposes no automorphism hypothesis on a putative solution.

1. For which graphs does the exchange of square diagonals lie outside
   the Jaeger algebra, even on symmetric arrays supported on nonedges?
   Compare the spectral projection test in [the pair calculation](face_complex.md#diagonal-exchange).
2. Can one choose seven of the eleven lines through a vertex of the
   243-vertex Golay graph and retain every edge of the resulting
   99-vertex induced subgraph in a Conway graph? The published
   parameter comparison does not address this particular extension.
   The test uses the matchings between disjoint pairs of lines.
3. If changes are allowed, what equation on the 84 vertices of the
   second neighbourhood is necessary and sufficient for an extension?
   An integral solution satisfying the adjacency conditions would give
   the graph itself.
4. Which two-valued symmetric matrices satisfy the Conway equations
   with the adjacency constraint relaxed? Compare the eigenspaces of
   the block graph of a Steiner design over the reals and the rationals.

The [Lean separation at 99](../PROOF.md#diagonal-exchange) is verified.
The deductions below are mathematical arguments on paper. The numerical
checks use fixed examples only. Neither implies a solution of Problem 2
or a claim of priority.

## The exact parameter family

The noncomplete graphs in question are the point graphs of partial
quadrangles $\mathrm{PQ}(2,a-1,2)$, where $a$ is the number of lines
through a point. Every line is a triple. Uniqueness of the triangle
on each edge ensures that a point outside a line is adjacent to at most
one point of the line. The neighbourhood of a vertex consists of $a$
disjoint edges. Put $d=2a$ to reserve $k$ for the edge kernel dimension.

[Berlekamp, van Lint and Seidel, pp. 26–28](https://pure.tue.nl/ws/files/2157517/593575.pdf#page=3)
already give the parameter list and construct the Golay example. For a
noncomplete connected graph the parameter equation is $v=1+d^2/2$.
The two restricted eigenvalues $r>s$ have sum $-1$ and difference
$q=\sqrt{4d-7}$. Their multiplicities $f,g$ satisfy
$q(f-g)=d(d-4)/2$. For $d=4$ we have $q=3$. Otherwise $q$ is a rational
algebraic integer, hence an integer. Substituting $4d=q^2+7$ gives
$q\mid63$ since $32q(f-g)=(q^2+7)(q^2-9)$. The value $q=1$
would give a complete triangle.

| $v$ | $d$ | $a$ | $r,s$ | $f,g$ | Status in the sources checked |
| ---: | ---: | ---: | ---: | ---: | --- |
| 9 | 4 | 2 | $1,-2$ | 4, 4 | $H(2,3)$, the $3\times3$ rook graph |
| 99 | 14 | 7 | $3,-4$ | 54, 44 | Open |
| 243 | 22 | 11 | $4,-5$ | 132, 110 | At least eight examples reported |
| 6,273 | 112 | 56 | $10,-11$ | 3,280, 2,992 | Open |
| 494,019 | 994 | 497 | $31,-32$ | 250,914, 243,104 | Open |

[Brouwer's table](https://aeb.win.tue.nl/graphs/srg/srgtab201-250.html)
records nonuniqueness at 243. [Djematene's December 2026 manuscript](https://github.com/amazing-source/strongly-regular-graphs-research/blob/364592cf3bcbd4359d95a850780006211b028a35/papers/srg243_eight/srg243_eight.tex)
gives explicit constructions. Its [repository](https://github.com/amazing-source/strongly-regular-graphs-research)
labels the work as awaiting independent review. The examples fall into three groups.

* $G_1$ is the ternary Golay coset graph. It and $G_2,G_3,G_4$ have a
  regular spread, a partition into triangles with zero or three edges
  between distinct parts. Removing the spread edges gives a cyclic
  threefold cover of the Brouwer–Haemers graph. Djematene's spread theorem
  restricts this mechanism to orders 9 and 243 in the exact family.
* $G_5$ is a Cayley graph of a nonabelian group of order 243. It has no
  regular spread. A Cayley realization at 99 is excluded already by the
  [automorphism restrictions](literature_status.md#existing-work-and-local-scope).
* $G_6,G_7,G_8$ have neither a regular spread nor vertex transitivity.
  In the author's construction one changes adjacencies within a prescribed
  part of the vertex set while keeping the incidences meeting its complement
  fixed. Their relevance here is the separation between prescribed incidences
  and a variable symmetric block. The published examples retain symmetry
  and require a graph to start from.

All eight are reported to admit bijections to $\mathrm{AG}(5,3)$ taking
triangles to affine lines. Such a bijection with an entire ternary affine
space cannot hold at order 99. The [ternary calculation](face_complex.md#ternary-labels-and-the-affine-question)
also distinguishes 99. It is the only order here with $3\nmid q$.

## The same valency and local intersection numbers

A different generalization keeps degree 14, one common neighbour on
every edge and two on every pair at distance two. Such graphs are
amply regular. At every root the first two layers have sizes 14 and
$14\cdot12/2=84$. Thus the ball of radius two always has size 99.
Only when it exhausts the graph do we obtain the Conway parameters.

* The [Hamming graph](https://aeb.win.tue.nl/drg/graphs/Hamming.html)
  $H(7,3)$ has 2,187 vertices. Quotienting by the line spanned by the
  all-ones vector gives 729. In a quotient by a ternary linear code of
  minimum distance at least five, sums of up to two coordinate steps
  have the same coincidences as in the original Hamming graph, since
  any new coincidence would give a word of weight at most four.
* In the Golay graph use seven of the eleven coordinate directions
  at **every** vertex. This gives degree 14 on 243 vertices. These
  directions span the five-dimensional quotient. Indeed any four
  generator images are independent. If six lay in a four-space, use
  four as a basis. The last two would have all coordinates nonzero
  and their coordinate ratios pairwise distinct, impossible over
  $\mathbb F_3$. The construction differs from restricting the vertex
  set to the ball of radius two in the next section.
* Let $D$ be the distance-two graph of the dodecahedron, and $D_i$
  the distance matrices of the original graph. Its
  [intersection array, row j](https://pure.uvt.nl/ws/files/1007107/2006-120.pdf#page=9)
  gives $D_2^2=6I+2D_1+D_2+2D_3+2D_4$. Thus $D$ has degree six
  with the same local common-neighbour numbers. The Cartesian product
  $D\mathbin{\square}D\mathbin{\square}K_3$ has degree 14 and 1,200
  vertices. Two changes in different factors can be made in exactly
  two orders, so the common-neighbour numbers persist in the product.
  This example has order different from a power of three.

These are already present in the [project's local comparison](boundary_turns.md).
[Davis's transport argument](https://itsdavis.com/solved-conjectures/results/conway-99-transport/holonomy/primitive/)
also encounters $H(3,3)$ in a specific subgraph argument. The local
rule alone does not force a global coordinate labelling.

## A common operator obstruction

### The relation in the cellular 2-extension

The [Steiner construction](#a-second-family-on-exactly-99-vertices)
compares spectra. The following condition compares relations on pairs.
It is a criterion suggested by the Conway calculation, with no assertion
that it completely characterizes graphs satisfying the other Conway
identities.

For a noncomplete strongly regular graph with adjacency matrix $A$, let
$`\mathcal A=\mathop{\mathrm{span}}\nolimits_{\mathbb C}\{I,A,J-I-A\}`$. On unordered
nonedges define a symmetric zero-one matrix $T$ by
```math
 T_{\{i,j\},\{u,v\}}=A_{iu}A_{iv}A_{ju}A_{jv}.
```
The corresponding operator on symmetric nonedge arrays is the restriction
of $C/2$ in [the cellular 2-extension](face_complex.md#the-cellular-closure).
The factor of two accounts for the two orders of the input pair. This
uses the [cylindric relation of Smith, Lemma 5](https://arxiv.org/pdf/1103.0262#page=4)
and masks for the two nonedges. Two conditions capture the particular
phenomenon used in the separation argument.

1. $T\mathbf1=\mathbf1$. Equivalently every nonedge is a diagonal of
   exactly one induced four-cycle, so $T$ is a fixed-point-free involution.
2. No element of $\mathcal J_4(\mathcal A)$ agrees with $T$ on all
   symmetric nonedge arrays.

For the first condition, a row sum is the number of unordered nonadjacent
pairs in the common neighbourhood. When $\mu=2$, the condition is
equivalent to the absence of an induced diamond ($K_4$ minus one edge).
This is automatic for $\lambda\le1$. In this case the two conditions
allow one to specify the domain of the signed equations by $(I-T)/2$
and guarantee that the projection requires an operation beyond the
Jaeger algebra. They do not specify the full cellular 2-extension up to
isomorphism.

### An infinite family and a comparison with the same parameters

Every [lattice graph](https://aeb.win.tue.nl/drg/graphs/Hamming.html) $`H(2,q)`$
with $q\ge4$ satisfies both conditions. Its vertices are the cells of
a $q\times q$ array, adjacent in a common row or column. The opposite
corners of a rectangle determine the other two corners uniquely.

For the second condition take $a=e_1-e_2$, $b=e_3-e_4$ in $\mathbb R^q$,
put $U_\pm=ab^t\pm ba^t$ and $X_\pm=U_\pm\otimes U_\pm$. Both $X_\pm$
are nonzero symmetric arrays supported on nonedges. The row and column
sums of $U_\pm$ vanish, so
```math
 A=(J_q-I_q)\otimes I_q+I_q\otimes(J_q-I_q),\qquad
 AX_\pm=X_\pm A=-2X_\pm .
```
Every Jaeger generator acts by the same scalar on both arrays. However
rectangle exchange transposes the second factor, so $TX_\pm=\pm X_\pm$.
This proves the separation on paper. For $q>3$ an edge belongs to
$q-2$ triangles, so this family tests the square operation alone.

The $4\times4$ lattice graph and the
[Shrikhande graph](https://aeb.win.tue.nl/drg/graphs/Shrikhande.html)
both have parameters $(16,6,2,2)$. In the Shrikhande graph there are
nonedges with adjacent common neighbours. Their rows of $T$ vanish,
so even the first condition fails. The comparison distinguishes the
two graphs despite identical strongly regular parameters.

### A dimension criterion

Let $\Gamma$ be a strongly regular graph with $\mu=2$ and $\lambda=0$
or $1$. Each nonedge is one diagonal of exactly one induced square. The
two common neighbours cannot be adjacent, because their edge would
have at least two common neighbours. Write $\mathcal F$ for the space of
symmetric matrices supported on nonedges, excluding the main diagonal.
Let $\sigma$ exchange the diagonals and let $S_\pm$ denote its two
eigenspaces on $\mathcal F$.

The [Jaeger algebra](https://www.math.uwaterloo.ca/~cgodsil/quagmire/linalg2/pdfs/LA2.pdf#page=255)
of the rank-three scheme acts on ordered pairs. As in
[the proof for 99](face_complex.md#diagonal-exchange), it acts by scalars on
$`W_r=\{X\in\mathcal F:AX=XA=rX\}`$. Assume $r\ne0$. Let
```math
 E=\frac{A-sI-(d-s)J/v}{r-s},\qquad
 \alpha=f/v,\quad \gamma=-\frac{d-s}{v(r-s)},\quad
 \beta=\gamma+\frac1{r-s}.
```
These are the spectral projection onto the $r$-eigenspace and its
diagonal, nonedge and edge entries, respectively. Define
```math
 L=\frac{f(f+1)}2-\frac{vd}2,\qquad
 T_\pm=\frac{v(v-1-d)}4\,(\alpha^2+\gamma^2\pm2\beta^2).
```
Then $\dim W_r\ge L$ and $\dim(W_r\cap S_\pm)\le\lfloor T_\pm\rfloor$.
Indeed the $vd/2$ edge conditions on symmetric forms on $\mathop{\mathrm{im}}E$
also force zero diagonal by $`rX_{ii}=(AX)_{ii}`$. For the upper bound,
put $`F_{ij}=(e_i e_j^t+e_j e_i^t)/\sqrt2`$. Take one unit vector
$(F_{ij}\pm F_{uv})/\sqrt2$ per square with diagonals $ij,uv$.
The squared norm of its orthogonal projection $X\mapsto EXE$ is
$\alpha^2+\gamma^2\pm2\beta^2$ by multiplication. Summing over this
orthonormal basis gives $T_\pm$. In an orthonormal basis starting with
the intersection, each vector of the intersection contributes one.

| $(v,d,\lambda,2)$ | $L$ | $\lfloor T_+\rfloor$ | $\lfloor T_-\rfloor$ |
| --- | ---: | ---: | ---: |
| $(56,10,0,2)$ | 350 | 266 | 227 |
| $(99,14,1,2)$ | 792 | 676 | 563 |
| $(243,22,1,2)$ | 6,105 | 4,206 | 3,685 |
| $(6273,112,1,2)$ | 5,029,552 | 2,683,268 | 2,599,048 |
| $(494019,994,1,2)$ | 31,233,515,712 | 15,738,314,069 | 15,677,202,306 |

In each row, $L>T_+\ge T_-$. Agreement with $\sigma$ on $W_r$ would
force the whole space into one sign since $\sigma^2=I$. Thus the same
separation holds on paper for every graph in these rows. The
[one-product formula](face_complex.md#recovering-the-sign-projection)
uses only the unique induced square through each nonedge and applies
to these rows too. This supplies examples where strict separation is
compatible with existence. The test is independent of prism counts.

The [Sims–Gewirtz graph](https://aeb.win.tue.nl/drg/graphs/Sims-Gewirtz.html)
is constructed on the 56 blocks of the Witt system $S(3,6,22)$ avoiding
one point, with adjacency by disjointness. It has no triangles, so its
square exchange is comparable but the triangle-based prism calculation
does not transfer. [Baker, introduction](https://arxiv.org/pdf/2610.22299#page=2)
already compares the two $\mu=2$ families. The analogous spectral
shift is $AX+XA+2X$ in the triangle-free case.

At order 9 the conclusion on $\mathcal F$ reverses. For edge and nonedge
masks $P_E,P_F$, set $U=P_F(L_A+R_A)P_E$, where $L_A,R_A$ multiply
by adjacency on the left and right. On symmetric edge weights the image
of $U$ is all of $S_+$. Indeed, for each fixed pair of columns the three
horizontal edge weights, one in each row, map to their three pairwise sums
on the three rectangles. This is invertible in characteristic zero.
The operator $`UU^*`$ preserves $\mathcal F$ and has image $S_+$ there.
A polynomial in $`UU^*`$ projects onto this image by interpolation at zero
and its nonzero eigenvalues. Twice that projection minus the identity
agrees with $\sigma$ on $\mathcal F$. This assertion concerns the
restricted action only.

### A distinction at 99 in characteristic three

Restrict the comparison to noncomplete strongly regular graphs with
$(\lambda,\mu)=(1,2)$. Work over $\mathbb F_3$ on all vertex matrices.
Let $P_-$ project onto symmetric nonedge arrays with opposite signs on
the two diagonals of each square. This means symmetrizing, masking to
nonedges and applying $(I-T)/2$. The denominators are powers of two.
Use the specified operators reduced modulo three, without assuming
that strict separation over $\mathbb C$ persists under reduction.
Write
```math
 D(X)=AX-XA,\qquad K(X)=AX+XA+X,\qquad
 R=P_-D^4P_- .
```
The following comparison is a paper deduction. It does not assume
nonconstant ternary labels or any automorphism.

* At each feasible order other than 99, $R=0$.
* At 99, $\dim_{\mathbb F_3}\ker(R-I)\ge m\ge290$.

Indeed the other degrees $4,22,112,994$ all equal one modulo three.
The adjacency equation implies $(A-I)^2=2J$ and $(A-I)^3=0$. Left
and right multiplication commute, so $D^3(X)=A^3X-XA^3=0$ identically.
At 99, [ternary_mixed_inverse](../lean/Conway99/TernaryMomentBridge.lean)
gives $D^2X=X$ whenever $KX=0$. Hence $R$ fixes the entire ternary
signed kernel. Its dimension is at least the rational dimension $m$
because the defining equations are integral and rank cannot increase
under reduction. Use [square_lower_eight](../lean/Conway99/EdgeEight.lean)
for the last inequality.

Consequently, a linear map $F$ from the pair space at 243 to the pair
space at 99 satisfying $FR_{243}=R_{99}F$ has image disjoint from the
ternary signed kernel at 99 except at zero. This applies in particular
if $F$ intertwines both $D$ and $P_-$. It only restricts transfers
preserving these operators over this field. The arithmetic distinction
comes from the restricted eigenvalue gap, whose square $4d-7$ is a
unit modulo three only at 99 in this list. The contribution of the
square projection is to locate the distinction on the space defining
$m$. The dichotomy alone gives no obstruction to a graph at 99.

## Fixed vectors outside the triangle parameters

The [construction on ordered pairs](cube_algebras.md) derives the
graphs from the pair centralizers and treats the binary calculations
in arbitrary dimension. For the simultaneous equations at the other
parameter set see [the realization attempt](diamond_realization.md).

The test is the same $R=P_-D^4P_-$ over $\mathbb F_3$. There are two
different comparisons involving an additional equation. Write
```math
 K_cX=AX+XA+cX,\qquad c=\mu-\lambda .
```
The two restricted eigenvalues sum to $-c$, so $K_c$ is the
[mixed equation](face_complex.md#two-endpoint-moves) of the graph.
Conway's equation is $K_1X=0$. All fixed vectors in the two constructions
below satisfy $D^2X=X$ and $K_cX=0$. No nonzero fixed vector in these
constructions satisfies $K_1X=0$. This last assertion is about simultaneous
solutions, with no assertion that $\ker K_1$ alone vanishes.

### The grid construction

Take two sets of $q$ symbols and the $q^2$ ordered pairs. Two distinct
pairs are adjacent if one coordinate agrees. Equivalently take the line
graph of $K_{q,q}$. Its rows and columns are its maximal cliques. Two
disjoint edges of $K_{q,q}$ determine a rectangle and hence the opposite
diagonal. The [parameters of the lattice graph](https://aeb.win.tue.nl/drg/graphs/Hamming.html)
are $(q^2,2(q-1),q-2,2)$. The
[separation argument above](#an-infinite-family-and-a-comparison-with-the-same-parameters)
applies for $q\ge4$.

For these graphs the fixed dimension is
```math
 \dim\ker(R-I)=
 \begin{cases}
 (q-1)^2(q-2)&3\nmid q,\\
 0&3\mid q.
 \end{cases}
```
Put $V=\mathbb F_3^q$ and identify $\bigwedge^2 V$ with skew matrices.
Symmetry of the pair array and a sign change on exchanging rectangle
diagonals mean skew symmetry in each coordinate separately. Thus
$\mathop{\mathrm{im}}P_-=\bigwedge^2 V\otimes\bigwedge^2 V$.
With $C(U)=JU-UJ$ on $q$ by $q$ matrices,
```math
 D=C\otimes I+I\otimes C,\qquad C^3=q^2 C,\qquad D^3=q^2D .
```
This gives $R=0$ when $3\mid q$. Otherwise $D^4=D^2$.
The term $2C\otimes C$ in $D^2$ is killed by $P_-$ since $C$ sends
skew matrices to symmetric ones. Write $V_0=\mathbf1^\perp$ and split
```math
 \bigwedge^2 V=U\oplus W,\quad U=\mathbf1\wedge V_0,\quad
 W=\bigwedge^2 V_0 .
```
The split is direct since $q$ is a unit. The map $C^2$ acts by $q^2=1$
on $U$ and by zero on $W$. Therefore the fixed space is precisely
```math
 (U\otimes W)\oplus(W\otimes U).
```
Its dimension is $2(q-1)\binom{q-1}{2}$. The cross term vanishes here
even before projection since $C(W)=0$, giving $D^2X=X$.
On the three summands with zero, one or two factors of type $U$, the
operator $K_{4-q}$ acts by $-q,0,q$ respectively. This follows by adding
the two endpoint actions of $J-I$ in each coordinate. On the fixed
space $K_1$ acts by $q-3\ne0$ in $\mathbb F_3$.

**Origin of the fixed vectors.** Orient a triangle in a row or column,
write $Z$ for its skew edge matrix with cyclic weights one, and take
$D(Z)$. For a row this gives
```math
 D(E_{ii}\otimes Z_0)=[J,E_{ii}]\otimes Z_0,
```
where $Z_0$ is the triangle matrix on the $q$ columns. It has zero row
and column sums. The matrices $[J,E_{ii}]$ span $U$. The triangle
matrices span $W$, since the triangles on a fixed symbol $q$ and two
other symbols are the wedges of the basis $e_i-e_q$ of $V_0$.
The analogous column construction gives the other summand. Thus all
fixed vectors come from triangles. In particular $H(2,8)$ has degree
14 and 294 fixed dimensions. In a Conway graph there are only 231
triangles. Even if their images are independent modulo three, at least
$290-231=59$ fixed dimensions must lie outside their span.

### The folded 5-cube

Identify antipodal vertices of the binary 5-cube. The vertex group is
$H=\mathbb F_2^5/\langle\mathbf1\rangle$ and the five steps $s_i$ are
the images of the coordinate vectors. Equivalently, on four bits use
the four individual flips and simultaneous reversal of all four bits.
Every nonzero difference has a unique representation by one or two
distinct steps. This gives parameters $(16,5,0,2)$ and unique diagonal
exchange. We use the [folded cube convention](https://aeb.win.tue.nl/drg/graphs/Clebsch.html)
to distinguish the two complementary graphs called Clebsch.

**Separation.** For even $`p\subseteq\{1,\ldots,5\}`$ put
$\chi_p(x)=(-1)^{\sum_{i\in p}x_i}$. Its adjacency eigenvalue is
$5-2|p|$. Write $`v_{ij}=\chi_{\{i,j\}}`$ and $B_{ij}=v_{ij}v_{ij}^t$.
Over the rationals let
```math
 Y=B_{12}+B_{34}-B_{13}-B_{24},\qquad
 Z=\mathop{\mathrm{diag}}(\chi_{\{1,2,3,4\}})Y .
```
The function giving $Y_{xy}$ depends on $x+y$ and vanishes at zero
and every single step. It is nonzero at $s_1+s_2$, and supported only
on pairs of steps from the first four indices. Hence $Z$ is symmetric.
On replacing $x,y$ by the opposite diagonal, $Y$ is unchanged while
$Z$ changes sign. Both matrices satisfy $AX=XA=X$, since multiplication
by the four-index character replaces each of these two-index characters
by its complement in the four indices. The Jaeger generators act by the
same scalars on both matrices. Thus the folded 5-cube also satisfies
both defining conditions.

**Fixed space.** The same characters form a basis over $\mathbb F_3$
since 16 is invertible. In translation component $p$, write
$X_{xy}=\chi_p(x)f(x+y)$. For a signed array, only differences
$s_i+s_j$ with $i,j\in p$ can occur. Indeed changing the diagonal
translates both endpoints by $s_i$ or by $s_j$ and must negate the
value. The projection retains precisely those coordinates in this
component. Let $\tau_i$ translate the argument of $f$ by $s_i$. Then
```math
 D=-2\sum_{i\in p}\tau_i,\qquad
 K_2=2I+2\sum_{i\notin p}\tau_i .
```
Here $D^3=D$ by commutativity and $\tau_i^2=I$. Thus $R$ compresses
$D^2=4|p|I+8\sum_{i<j\in p}\tau_i\tau_j$ to the retained coordinates.
The empty component is absent. For $|p|=2$, the one retained coordinate
has eigenvalue $8=2$ modulo three.

For $|p|=4$, the six coordinates are the two-subsets of $p$.
Let $M$ exchange complementary two-subsets. On these six coordinates
```math
 R=16I+8(J-I-M).
```
Indeed translation by a pair stays in the six coordinates precisely
when the two pairs share one index. The kernel of $J-I-M$ consists
exactly of $Mf=-f$. On the plus space its matrix is $2(J_3-I_3)$,
which is invertible modulo three. On the minus space the omitted
outputs of $D^2$ also vanish, since they occur at zero and the missing
single step and are proportional to $\sum f=0$. Hence $D^2X=X$.
Translation by the missing step acts as $M$ because $\sum_i s_i=0$.
Consequently $K_2X=0$ and $K_1X=-X$. There are five choices of the
missing step and three free opposite-pair weights, giving **15**
fixed dimensions. The graph has no triangles.

The defining relation of length five is essential to this construction.
It allows the third step to replace a two-subset by its complementary
two-subset. The graph itself cannot occur as an induced subgraph of a
Conway graph. Its 16 vertices would send $16(14-5)=144$ edges outside.
An outside vertex could see at most two of them, since nonadjacent pairs
already have two common neighbours inside and the cube quotient has
no triangles. Exactly 40 outside vertices would each see an adjacent
pair, one per internal edge. This requires $144-40=104$ outside vertices
when only 83 are available.

### What a simultaneous solution would require

For an arbitrary strongly regular graph, assume $X$ is symmetric with
zero diagonal, $K_1X=0$ and $D^2X=X$ over $\mathbb F_3$. A nonzero
solution requires $\mu-\lambda\equiv1\pmod3$. Indeed
```math
 (c-1)DX=\mu[J,X].
```
If $c-1$ is a unit, applying $D$ expresses $X$ as a scalar multiple
of $\mathbf1 z^t+z\mathbf1^t$, where $z=(dI-A)X\mathbf1$. Its zero
diagonal forces $X=0$. This explains the failure of the original
equation in both constructions when $R$ has a nonzero fixed space.
It is a condition for $D^2X=X$ together with $K_1X=0$, not a necessary
condition for $R$ alone.

For the graphs here with $\mu=2$ one can say more. Let $G$ be any
noncomplete strongly regular graph with $\mu=2$ in which every nonedge
is a diagonal of exactly one induced square. The following three
statements are equivalent over $\mathbb F_3$.

1. Some nonzero signed $X$ satisfies $K_1X=0$ and $RX=X$.
2. Some nonzero signed $X$ satisfies $K_1X=0$ and $D^2X=X$.
3. $\lambda\equiv1$ and $d\equiv2\pmod3$.

**Necessity for the compressed test.** Suppose (1) holds. Put
$r=X\mathbf1$, $N_r=\mathbf1r^t+r\mathbf1^t$. The signed condition
gives $\mathbf1^tr=0$, and $K_1X=0$ gives $Ar=-(d+1)r$.
The [two endpoint identities](face_complex.md#two-endpoint-moves) yield
```math
 D^2X=(\Delta-(c-1)^2)X+4N_r=(d-c)X+4N_r,\qquad
 \Delta=c^2+4(d-2)
```
over this field. If $c\ne1$, the commutator formula above gives
$D^2X\in\mathop{\mathrm{span}}(N_r)$, since $z=(2d+1)r$.
When $r=0$ this contradicts $RX=X$. Otherwise $N_r$ has nonzero
diagonal, so comparing diagonals forces $d=c$. Therefore $d=0$ or $2$
in the field and $\lambda=2-d$. The parameter identity
$n=1+d+d(d-\lambda-1)/2$ gives $n=1$ in the field.

We also have $D^2N_r=(2d+1)^2N_r$, so $X$ is a multiple of $P_-N_r$.
The row sums of this projection are
```math
 (P_-N_r)\mathbf1
 =\tfrac12\big((n-d-2)I-(d-\lambda)A\big)r
 =\tfrac12(n-d-2+(d-\lambda)(d+1))r=0 .
```
For the first equality sum over nonedges from a point. Each incident
edge is on $d-\lambda-1$ squares, and the total sum of $r$ vanishes.
The last equality uses $d(d+1)=0$ in the field. This contradicts
$r\ne0$.

Thus $c=1$ in the field. Now $[J,X]=0$, so $r$ is constant and $P_-N_r=0$.
Consequently $RX=\Delta^2X$, which requires $\Delta\ne0$.
The integer discriminant $\Delta$ is a square. Otherwise the restricted
eigenvalues have equal multiplicities, so $2d=(n-1)(2-\lambda)$ over
the integers. Then $0<2-\lambda<2$ forces $\lambda=1$, $d=4$ and
$\Delta=9$, a contradiction. Hence $\Delta=1$ modulo three, giving
$d=2$ in the field. This proves (3). In this case $(2d+1)r=0$ forces
$r=0$, so every signed solution of $K_1X=0$ has $D^2X=X$.

**Construction under (3).** The absence of diamonds makes each
neighbourhood a disjoint union of cliques of size $\lambda+1$.
Take an oriented triangle and its skew edge matrix $Z$, with entries
$1$ along the orientation, $-1$ in reverse, zero elsewhere. Such
a triangle exists since $\lambda\ge1$. Then $X=DZ$ is symmetric.
On the maximal clique containing the triangle it vanishes, since
$Z$ has zero row and column sums. Outside that clique a point sees at
most one clique vertex. Each nonzero entry $X_{xj}$ therefore comes,
up to symmetry, from a point $x$ adjacent to a triangle vertex $i$
and a different triangle vertex $j$. It equals $Z_{ij}$ and the
opposite diagonal has value $-Z_{ij}$. There is an outside neighbour
of $i$ because the graph is noncomplete and connected. This gives
a nonzero signed $X$. Since $K_cDZ=2[J,Z]=0$ and $c=1$ in the field,
the preceding calculation gives (2). Finally (2) implies (1) directly.

For example, the unresolved parameters
$`(1176,50,4,2)`$ ([source](https://aeb.win.tue.nl/graphs/srg/srgtab1151-1200.html))
pass (3). A diamond-free realization would also pass the Jaeger
separation test above with eigenvalue $-6$ of multiplicity 675.
This is conditional on existence and absence of diamonds.

### Checks on the constructions

From the experiments directory run

~~~sh
uv run --no-project --with python-flint --with numpy --with scipy python -B pair_moments.py --fixed
~~~

The [calculation](../experiments/pair_moments.py) uses one column of
$B$ per square, with both orders of one diagonal positive and both
orders of the other negative. Thus $B^tB=4I$. Since $D$ is self-adjoint
on arrays, the fixed equation in these coordinates is
$((D^2B)^t(D^2B)-4I)w=0$. The program checks $D^2X=X$ and $K_cX=0$
on a basis of the resulting nullspace and computes the dimensions below.
All ranks in the table are over $\mathbb F_3$ and are checks outside Lean.

| Graph | Squares | Fixed by $R$ | Signed kernel of $K_c$ | Fixed and in $\ker K_1$ |
| --- | ---: | ---: | ---: | ---: |
| Folded 5-cube | 40 | 15 | 15 | 0 |
| $H(2,4)$ | 36 | 18 | 18 | 0 |
| $H(2,5)$ | 100 | 48 | 48 | 0 |
| $H(2,6)$ | 225 | 0 | 137 | 0 |
| $H(2,7)$ | 441 | 180 | 180 | 0 |
| $H(2,8)$ | 784 | 294 | 294 | 0 |

## A 99-vertex restriction of each graph of order 243

Fix a root $o$ and choose seven of the eleven triangles through it.
Call the chosen triangles axes and write $U$ for their fourteen other
points. Each point of the second neighbourhood of $o$ is determined
by its two neighbours in the first. They lie on distinct axes, and
every such pair occurs because $\mu=2$. Retain precisely those second
neighbours whose two labels are in $U$. This gives
```math
 1+14+4\binom72=99
```
points. Write $F$ for the 84 retained second neighbours and $B_{ij}$
for the four choices of signs on the pair of axes $`\{i,j\}`$.

Let $H$ be the adjacency matrix induced on these 99 points and $R$
the incidence matrix from them to the 144 omitted points. The principal
block of the original adjacency identity gives
```math
 H^2+H+RR^t=20I+2J .
```
The 14 edges from $o$, the seven edges within $U$, and the 168 edges
between $U$ and $F$ give exactly the 189 edges in the rooted construction
of [Natal and Al-saadi](https://arxiv.org/pdf/2610.16266#page=2).
Every vertex in $`\{o\}\cup U`$ already has degree 14. Consequently any
completion retaining these prescribed rows is equivalent to a symmetric
matrix $D$ supported on $F\times F$ satisfying
```math
 \boxed{HD+DH+D+D^2=RR^t-8I,\qquad
 H+D\text{ is hollow and has entries in }\{0,1\}.}
```
This is necessary by expansion and sufficient since the diagonal of
the resulting equation gives degree 14 and all off-diagonal entries
give the common-neighbour counts. The linear term is exactly the sum of
the two endpoint moves plus identity. A construction must account for
$D^2$ as well. If deletion is allowed this formulation is equivalent
to the original rooted problem. It gives no reduction in the number
of completions without further constraints.

### Fixed examples

The choice below is independent of the output. Use vertex 0 and the
first seven of the lexicographically ordered pairs of neighbours on
triangles through 0 in the [construction library](../experiments/sister_graphs.py).
An edge of $F$ is classified by the intersection size of the two
two-element supports. In the disjoint column, a pair of vertices is
reversed by changing both signs at each end. The unpaired column counts
edges in that column whose reversals are absent. The deficit is
$693-|E(H)|$. It is a net increase, not a count of sufficient edits.

| Graph | Edges | Triangles | Same support | One shared axis | Disjoint | Unpaired | Deficit |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $G_1$ | 483 | 101 | 84 | 0 | 210 | 0 | 210 |
| $G_2$ | 483 | 101 | 84 | 0 | 210 | 0 | 210 |
| $G_3$ | 475 | 87 | 42 | 43 | 201 | 115 | 218 |
| $G_4$ | 479 | 95 | 60 | 22 | 208 | 124 | 214 |
| $G_5$ | 483 | 87 | 48 | 44 | 202 | 124 | 210 |
| $G_6$ | 477 | 84 | 46 | 39 | 203 | 145 | 216 |
| $G_7$ | 477 | 84 | 44 | 40 | 204 | 152 | 216 |
| $G_8$ | 477 | 84 | 49 | 33 | 206 | 150 | 216 |

These are integer matrix checks outside Lean. Reproduce from
[the experiments directory](../experiments/pair_moments.py) with

```sh
uv run --no-project --with python-flint --with numpy --with scipy python -B pair_moments.py --sections
```

No other root or subset of lines was tested. The entries are properties
of the specified restrictions, not isomorphism invariants of the parent
graphs. [IRSI's October note](https://irsi.ai/notes/frontiermath-open/)
already used a 99-vertex induced subgraph of $G_1$ with 545 edges and
169 triangles to test an extremal conjecture. That selection differs
from prescribing the complete incidence at one root.

### What the Golay restriction preserves

For $G_1$ the count of 483 edges holds for **every** choice of root
and seven axes. Translate the root to zero. Write $s_i$ for the images
of the coordinate vectors modulo the perfect ternary Golay code of
length 11 and minimum distance 5. The vertices in $B_{ij}$ are
$\pm s_i\pm s_j$. Within each $B_{ij}$ there is a four-cycle. Together
with the root and the four first neighbours on the two axes it gives
a $3\times3$ grid. Two distinct supports meeting in one axis cannot
give an edge, because it would give a nonzero codeword of weight
at most four.

For two disjoint supports the difference of their vertices has four
nonzero coordinates before reduction modulo the code. Adjacency is
equivalent to this difference being congruent to a signed unit vector
on a fifth coordinate. The weight-five supports form the
[Witt design](https://aeb.win.tue.nl/2WF02/Witt.pdf#page=2) $`S(4,5,11)`$.
The four coordinates determine the fifth. The codeword on this support
is unique up to sign, since one can cancel a coordinate of any two
nonproportional words and violate minimum distance. Thus exactly two
edges occur. They are exchanged by simultaneous negation, and in
each block their endpoints are opposite corners. There are
$3\binom74=105$ unordered pairs of disjoint supports. Altogether
```math
 |E(H)|=189+21\cdot4+105\cdot2=483 .
```

### A restriction on the matchings

This argument applies to a hypothetical Conway graph in which **all
21 pairs of root axes span grids**. It does not impose that condition
on the unrestricted problem. Each grid point has ten neighbours outside
the grid. Each exterior point has at most one neighbour inside, since
every pair of grid points already has all its common neighbours in
the grid. Counting $9\cdot10=99-9$ gives exactly one such neighbour.

For two distinct supports $a,b$ meeting in one axis no edges can run
from $B_a$ to $B_b$. A vertex of $B_a$ already has its contact with
the grid of $b$ at their common axis. For disjoint supports there must
be a perfect matching $f_{ab}:B_a\to B_b$, with $f_{ba}=f_{ab}^{-1}$.
Write $\bar x$ for the opposite corner within a block. Call a matching
opposition-preserving if $f_{ab}(\bar x)=\overline{f_{ab}(x)}$.
Equivalently it induces a bijection on the two opposite pairs of
vertices of each four-cycle.

Suppose $a,c,d$ are pairwise disjoint and $f_{cd}$ preserves opposition.
For any $x\in B_a$, put $z=f_{ac}(x)$ and $w=f_{ad}(x)$. Then
```math
 w\in\{f_{cd}(z),\overline{f_{cd}(z)}\}.
```
Otherwise $w$ is adjacent to $f_{cd}(z)$ in the four-cycle, and
$z$ is adjacent to $f_{dc}(w)$. The nonadjacent points $z,w$ would
have three distinct common neighbours, namely $x,f_{cd}(z),f_{dc}(w)$.
In particular $f_{ac}$ preserves opposition if and only if $f_{ad}$ does.

Now split the seven axes into a triple $T$ and its four-element
complement $U'$. The six two-element supports in $U'$ form three
complementary pairs $c,d$. Suppose all three corresponding matchings
preserve opposition. For each of the three supports $b$ in $T$, at
least two of the six matchings from $b$ to these six supports must fail
to preserve opposition.

Indeed, failures come in complementary pairs by the preceding argument.
If there were none, choose another support $a$ in $T$, a vertex $x\in B_a$
and opposite vertices $y,\bar y\in B_b$. Count common neighbours of
$x,y$ and of $x,\bar y$ with multiplicity. Both pairs are nonadjacent,
so the total must be four. The first neighbourhood contributes one,
because $a,b$ share one axis. Only the six blocks indexed by $U'$ can
contribute further. In $B_c$ the contribution is one precisely when
$f_{ac}(x)$ and $f_{bc}(y)$ belong to the same opposite pair, and zero
otherwise. The implication above for $a,c,d$ and $b,c,d$ makes this
test identical in $B_c$ and $B_d$. The six contributions have even sum,
whereas they have to sum to three.

Let $b_0$ count matchings failing to preserve opposition among the 105.
There are 35 triples $T$. At most $b_0$ have a failure among their three
complementary pairs, since each disjoint pair determines a unique
complementary triple. Each remaining triple requires at least six failures
between supports of $T$ and supports of $U'$. Each failure occurs in
exactly six such incidences over all triples, by choosing which endpoint
is contained in $T$ and choosing the third axis in three ways. Hence
```math
 6(35-b_0)\le 6b_0,\qquad b_0\ge18 .
```

In the Golay restriction each matching already has two edges between
opposite pairs. Any extension of these two edges to a bijection between
the four-cycles preserves opposition. Thus keeping all 483 edges and
adding 210 cannot work. If one keeps the prescribed 189 edges and the
21 grids, at least 18 of the 210 disjoint-support edges have to be
removed, and at least 228 inserted. This conclusion uses no exclusion
of automorphisms. It neither rules out more general changes nor asserts
that any of the other seven restrictions admits a completion.

## A second family on exactly 99 vertices

There is another construction preserving the matrix equation instead
of some of the edges. Let $N$ be the $45\times99$ point by block
incidence matrix of a Steiner design $S(2,5,45)$. Each block contains
five points and each pair of points lies in one block. The replication
number is $44/4=11$, so the number of blocks is $45\cdot11/5=99$.
[Krčadinac's catalogue](https://web.math.pmf.unizg.hr/~krcko/results/steiner.html)
reports at least 1,072 nonisomorphic designs. This counts designs, with
no assertion that the corresponding graphs are pairwise nonisomorphic.

Write $B$ for the disjointness graph on the blocks. The identities
```math
 NN^t=10I+J,\qquad B=4I+J-N^tN
```
give degree 48 and restricted eigenvalues $4,-6$ with multiplicities
$54,44$. This is an existing $\mathop{\mathrm{srg}}(99,48,22,24)$, the
complement of the Steiner block graph recorded in
[Brouwer's table](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html).
Set
```math
 Y=\frac7{10}B+\frac15(I-J)
   =3I+\frac12J-\frac7{10}N^tN .
```
Then $Y$ is symmetric, $Y_{ii}=0$, and
```math
 Y\mathbf1=14\mathbf1,\qquad Y^2+Y=12I+2J .
```
This follows by computing the eigenvalues on the constants, $\ker N$
and $N^t\mathbf1^\perp$, respectively $14,3,-4$. Its off-diagonal
entries are $1/2$ on disjoint blocks and $-1/5$ on intersecting blocks.
The adjacency condition fails on both types. The same formula works
for any graph with the parameters of $B$.

The connection with the pair equations is exact. On arrays $X$ with
$XJ=JX=0$,
```math
 YX+XY+X=\tfrac7{10}(BX+XB+2X),\qquad
 YX-XY=\tfrac7{10}(BX-XB).
```
Thus the two kernels of the sum and difference equations are preserved
under this rescaling. The two off-diagonal level sets of $Y$ are exactly
those of $B$. In particular $`\mathop{\mathrm{span}}\{I,J,Y\}`$ is the same
algebra as $`\mathop{\mathrm{span}}\{I,J,B\}`$, so their cellular 2-extensions
coincide. The rescaling does not supply the Conway square relation.

Indeed, for two intersecting blocks their union has size nine. The 24
blocks disjoint from both lie on the remaining 36 points. If $r_x$ of
these 24 blocks contain point $x$, then $\sum r_x=120$. Each pair of
intersecting blocks is counted once at its unique common point. The row
sum of $T$ for the original nonedge is therefore
```math
 \sum_x\binom{r_x}{2}\ \ge\ 24\binom32+12\binom42=144,
```
by balancing the 36 integer counts. Each of these intersections supplies
a distinct opposite diagonal. This excludes the Steiner disjointness
graph from the [class defined by the two conditions](#the-relation-in-the-cellular-2-extension).

### Why there are exactly two parameter choices for this construction

Consider **all** real symmetric hollow matrices $Y$ satisfying the displayed
Conway equations, with two distinct values $u>w$ off the diagonal.
Declare $B_{ij}=1$ at the larger value and zero elsewhere, with zero
diagonal. Then $Y=(u-w)B+w(J-I)$, so $B$ is a regular graph of degree
$0<d<98$. On $\mathbf1^\perp$, $Y$ has eigenvalues $3,-4$ of
multiplicities $54,44$ by trace. Thus $B$ has two restricted eigenvalues
$\rho>\tau$ with those same multiplicities. Such a regular graph is
strongly regular since $(B-\rho I)(B-\tau I)$ is a multiple of $J$.
Both eigenvalues are integers, since nonrational conjugate eigenvalues
of an integral matrix have equal multiplicity. Also $\rho\ge0$ by
testing $e_i-e_j$ at a nonadjacent pair.

Put $g=\rho-\tau$. The traces of $B$ and $B^2$ give
```math
 d=44g-98\rho,\qquad d(98-d)=24g^2 .
```
Consequently $z=|10g-11(2\rho+1)|$ satisfies
```math
 z^2=121-6\rho(\rho+1)\equiv1\pmod {12}.
```
Hence $1\le z\le11$ and $z\equiv\pm1\pmod6$. The value 5 would require
$\rho(\rho+1)=16$ and 11 would force $\rho=0$ and $10g=0$ or $22$.
It follows that $z=7$ or $1$. These give $(\rho,g,d)=(3,7,14)$
or $(4,10,48)$ respectively by integrality of $g$. Recovering the weights
from $u-w=7/g$ and $w=(u-w)\rho-3$ yields
```math
\begin{array}{c|c|c}
 B & u & w\\ \hline
 \mathop{\mathrm{srg}}(99,14,1,2) & 1&0\\
 \mathop{\mathrm{srg}}(99,48,22,24) & 1/2&-1/5
\end{array}
```
A single off-diagonal value cannot give both restricted eigenvalues.
This classifies the possible **values and parameters**, not the graphs.
It also shows that varying just the two weights continuously cannot
produce a Conway graph.

### An exact existence criterion

Fix any one design above. There is a Conway graph if and only if there
is a real orthogonal $Q$ fixing $\mathbf1$ such that $Q^tYQ$ has zero
diagonal and all entries in $[0,1]$. Necessity follows by matching
orthonormal eigenbases, including the normalized constant vector.
Conversely each row of $Z=Q^tYQ$ has sum 14 and squared norm 14.
Thus $\sum_j Z_{ij}(1-Z_{ij})=0$ forces every entry to be zero or one.
Equivalently the columns of $NQ$ must have squared norm 5 and distinct
columns must have inner products in $[-5/7,5/7]$, by the formula for $Y$.
At a solution the inner products are all endpoints of that interval.

The orthogonal change of basis is over the reals. It can change the
off-diagonal level sets and need not preserve the design automorphisms.
The existence of such a $Q$ is exactly the missing step. The design
settles the spectral equations but the entrywise constraints retain
the full difficulty of the problem.

### A rational obstruction

For the design above there can be **no rational orthogonal** $Q$ with
$Q^tYQ$ a Conway adjacency matrix. The obstruction is the square class
of a Gram determinant. In a rational subspace of Euclidean space, a
change of rational basis multiplies the Gram determinant by a rational
square. In particular its valuation at 5 has invariant parity.

The $-4$ eigenspace of $Y$ has rational basis $N^t(e_i-e_{45})$ for
$1\le i\le44$. Since $NN^t=10I+J$, the Gram matrix and determinant are
```math
 10(I_{44}+J_{44}),\qquad 10^{44}\cdot45 .
```
The valuation at 5 is 45. For a Conway adjacency matrix $A$, the
orthogonal projection onto the $-4$ eigenspace is
```math
 E_-=\frac{3I-A+J/9}{7}.
```
Every entry has denominator prime to 5. The sum of its principal minors
of order 44 is 1, the coefficient of $t^{44}$ in
$\det(I+tE_-)=(1+t)^{44}$. At least one such minor is therefore a unit
at 5. Since $E_-^tE_-=E_-$, it is the Gram determinant of 44 columns
forming a rational basis of the eigenspace. Its valuation is zero.
An orthogonal conjugacy over the rationals would identify these spaces
isometrically, a contradiction.

This rules out every finite sequence of rational orthogonal conjugations
starting from this design matrix, even if intermediate matrices have more
than two off-diagonal values. It gives no obstruction over the reals.
For another use of discriminants in the Conway problem, see the
[order-three automorphism argument](literature_status.md#existing-work-and-local-scope).

### A fixed design and a reflection

On the first four blocks through point 1 in the catalogue order, put
$u=(1,1,-1,-1)$, extended by zero. The reflection $Q=I-uu^t/2$ fixes
the constants. On these four blocks the principal submatrix of $Y$ is
$(I_4-J_4)/5$, so the reflection preserves the zero diagonal. The
following integer checks use the first design in the catalogue. The
counts refer to unordered pairs of distinct columns.

| Matrix | Value and multiplicity |
| --- | --- |
| $10Y$ | $-2$ occurs 2,475 times, $5$ occurs 2,376 times |
| $40Q^tYQ$ | $-22$ occurs 18 times, $-8$ occurs 2,383 times, $6$ occurs 168 times, $20$ occurs 2,244 times, $34$ occurs 38 times |

The number of entries outside the target interval falls from 2,475 to
2,401, while the minimum decreases from $-1/5$ to $-11/20$. This gives
no monotonicity principle. To reproduce the check from the experiments
directory, pipe the first design as data to the same program.

~~~sh
curl --fail --silent --show-error --location --max-filesize 12000000 \
  https://web.math.pmf.unizg.hr/~krcko/results/steiner/2-45-5-1.des.gz |
  gzip -dc | sed -n '1,25p' |
  uv run --no-project --with python-flint --with numpy --with scipy python -B pair_moments.py --steiner
~~~

### Centered spherical embeddings

Subtract $\mathbf1_{45}/9$ from each column of $NQ$ and normalize to unit
length. The new vectors span $\mathbf1_{45}^\perp$, sum to zero, and have
frame operator $(99/44)I$ there. The inner product of columns with original
inner product $b$ becomes $(9b-5)/40$. The resulting configurations have
the following two possibilities when the off-diagonal entries take two
values.

| Configuration of 99 unit vectors in $\mathbb R^{44}$ | Inner products |
| --- | --- |
| Steiner design at $Q=I$ | $-1/8,\ 1/10$ |
| Required for a Conway graph | $-2/7,\ 1/28$ |

This is a common **centered unit-norm tight frame** problem. The
correspondence between two-distance tight frames and strongly regular
graphs is classical. See [Barg, Glazyrin, Okoudjou and Yu, Section 3](https://arxiv.org/pdf/1402.3521#page=6).
The calculation specializes the correspondence to a concrete incidence
matrix, with a specific change of inner products. There is no reason to
assume that every intermediate frame is two-distance.

## The comparison on 100 vectors

There is a direct precedent for comparing the two constructions.
[Greaves, Iverson, Jasper and Mixon, Example 5.5](https://arxiv.org/pdf/2012.13642#page=21)
deduce a finite-field equiangular tight frame from a Conway graph and
compare its parameters with reduction of a known real frame of size 100
in dimension 45. They explicitly distinguish the two reductions. The
following calculation identifies a realization of their real parameters
from the Steiner design and gives an additional condition for the converse.

For an adjacency matrix $C$ of order 99 put
```math
 S(C)=\begin{pmatrix}
 0&\mathbf1^t\\
 \mathbf1&J-I-2C
 \end{pmatrix}.
```
For the Steiner disjointness graph $B$, the two restricted eigenvalues
of the lower block are $-9,11$. On the span of the first coordinate and
the normalized constant vector of the other 99 coordinates, $S(B)$ has
matrix $`\left(\begin{smallmatrix}0&\sqrt{99}\\\sqrt{99}&2\end{smallmatrix}\right)`$,
with the same two eigenvalues. Hence
```math
 G_B=9I+S(B),\qquad G_B^2=20G_B,\qquad
 \mathop{\mathrm{rank}}\nolimits_{\mathbb R}G_B=45 .
```
It is a positive semidefinite Gram matrix with diagonal 9 and all other
entries $\pm1$. Modulo 5 its square vanishes.

For a Conway graph $A$, direct multiplication gives
```math
 S(A)^2-49I=
 \begin{pmatrix}
 50&70\mathbf1^t\\
 70\mathbf1&50J
 \end{pmatrix}.
```
Thus over $\mathbb F_5$ the matrix $G_A=2I+S(A)$ satisfies
$G_A^2=4G_A$. It has rank 45 there. Indeed on the 98-dimensional
zero-sum space in the lower block the eigenvalues of $S(A)$ are $-7,7$
with multiplicities $54,44$, distinct modulo 5. The remaining two
dimensions contribute rank one to $G_A$. The parameters of this frame
are therefore different from those obtained by reducing $G_B$.

### A converse with a bound on negative triples

Let $S$ be a symmetric integral matrix of order 100 with zero diagonal
and entries $\pm1$ elsewhere. A triple $i,j,k$ is negative if
$S_{ij}S_{jk}S_{ki}=-1$. This condition is invariant under simultaneously
changing the signs of a row and its corresponding column.

A Conway graph exists if and only if there is such an $S$ satisfying
```math
 S^2\equiv4I\pmod5
```
and a point $o$ such that **each pair** $`\{o,i\}`$ belongs to at most
14 negative triples. No rank condition is required.

For necessity take $S(A)$ with its distinguished first point. For
sufficiency, change signs to make every off-diagonal entry in row $o$
positive, and write the resulting matrix as $S(C)$. The number of
negative triples on $`\{o,i\}`$ is the degree $d_i$ in $C$. The top row
of the square gives $98-2d_i\equiv0\pmod5$, hence $d_i\equiv4$.
Expanding the lower block using these congruences gives
$C^2+C\equiv12I+2J\pmod5$. Thus the number of common neighbours of
distinct $i,j$ is at least $2-C_{ij}$, since it is nonnegative and
congruent to this value modulo 5. Counting paths from $i$ gives
```math
 196-d_i\ \le\ \sum_{j\ne i}(C^2)_{ij}
 =\sum_{k\sim i}(d_k-1)\ \le\ 13d_i .
```
This forces $d_i=14$ and equality at every pair. In particular any
failure of the graph condition in this modular construction requires
at least one pair through **each** point to lie in at least 19 negative
triples. The paper's finite-field condition by itself does not provide
the distinguished point with the required bound.

## Scope of the prior-work comparison

The first question is whether the graphs were previously compared to
Conway's parameters. The second asks whether the specific mathematical
relation used here was previously established. An absence of matches is
evidence about the search only.

| Comparison | Earlier relation checked | What this note tests |
| --- | --- | --- |
| Rook, Golay and the remaining feasible parameter sets | Berlekamp, van Lint and Seidel already give the list. Djematene gives the extensions at 243. | A single dimension criterion for strict separation at every admissible order above nine and an explicit recovery on the rook graph. |
| Golay to 99 vertices | Natal and Al-saadi give the 189 required edges at a root. IRSI tests a different 99-vertex subgraph of the Golay graph. | Restricting seven axes gives both the 189 edges and prescribed partial matchings. The parity condition obstructs retaining them all. |
| Sims–Gewirtz | Baker explicitly discusses both families with $\mu=2$. [Earlier project notes](few_grids.md) already used the triangle-free example. | The same Jaeger separation criterion holds at 56, independently of the triangle operators. |
| Steiner designs on 45 points | Brouwer and Haemers [list the two parameter sets, p. 144](https://aeb.win.tue.nl/2WF02/spectra.pdf#page=154). The general spectral embedding theory applies to both. | The affine formula for $Y$, the two centered pair equations, the two possible off-diagonal value sets and the obstruction at 5 to rational orthogonal conjugacy. |
| Equiangular tight frames on 100 vectors | Greaves et al. explicitly contrast the Conway implication and the reduction of real frames of size 100 in dimension 45. | The Steiner realization of the real parameters and the converse under the bound on negative triples. |

Searches included parameter strings, graph names, Steiner designs, tight
frames, Jaeger algebras, seven lines of the Golay graph and the
opposite-pair condition in arXiv, journal, repository and preprint
searches. The GitHub comparison included the Conway projects of Davis,
Buchanan and YesterdaysLemon, Djematene's constructions, this repository
and openai/math. No source was located explicitly carrying out the
seven-axis parity argument or the two-value calculation as a Conway
construction. The latter follows from established spectral methods.
No claim of a previously unknown family is made.
