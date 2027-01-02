# Pairs, squares and the integral face complex

## What the different counts measure

Start with two distinguishable vertices. Move either endpoint along an edge.
Keep track of whether the two vertices agree, are adjacent or are opposite
corners of a square. Also keep the operation exchanging the two diagonals of
each square. The resulting object is an integral representation on pairs,
with coordinate projections onto the different kinds of pairs. The
sum and difference of the two moves factor the adjacency polynomial.
The two moves and the three projections generate the [Jaeger algebra](#the-jaeger-algebra) $`\mathcal J_4`$ over $\mathbb C$. For the parameters
$(99,14,1,2)$ the [prism trace](#the-prism-trace-in-the-jaeger-algebra)
belongs to this description. [Exchanging diagonals](#diagonal-exchange)
requires a larger algebra. A single entrywise product of two matrices
indexed by ordered pairs supplies the missing operation.

A particularly useful part is [the map](#an-integral-test-for-all-three-primes) $`\Psi`$.
Give every square a weight that changes sign on exchanging diagonals.
Record the sum of endpoint moves plus the weight itself, and record
the difference of the moves up to vertex gradients on nonedges. Over
the rationals the two records together determine the weights. At 99
the ambiguity modulo three is exactly a vertex labeling with triangle
sums zero, modulo constant labels. This identifies a problem about
affine geometry inside the square equations. The [first lift modulo nine](#a-test-modulo-nine)
gives an obstruction and explains how much the prism traces retain.

The graph in [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) is
still marked undecided in [Brouwer's table](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html).
Use every finite simple graph with parameters $(n,d,1,2)$, including asymmetric
graphs. The goal here is to identify which measurements depend on the same
linear maps. A second question is how much information disappears when we
reduce those maps modulo a prime. At 99 the scalar
[prism profile](prism_profile.md) by itself leaves a wide interval.

| Measurement | Where to read it |
| --- | --- |
| Rational edge dimension $k$ | Nullity of the square perimeter map on edge weights with triangle sums zero |
| Signed dimension $m$ | Nullity of the sum of endpoint moves plus identity on differences of opposite diagonals |
| Period dimension $p$ | Second rational cohomology after removing one constant direction |
| Partial nullity $h$ | Keep selected output coordinates of the signed equations around one triangle |
| Restricted periods $q$ | Classes with representatives vanishing at two incident triangles |
| Root dimension $w_x$ | Agreement of square exchange and spectral reflection on a prescribed support |
| Binary $h^1,h^2$ | The characteristic-two complex, with the vertex cuts and the full zero-commutator test |
| Opposite-edge operator $h$ | Edge perimeter Gram matrix after removing the vertex and triangle contributions |
| Prisms $P$ | Fourth moment between the triangle and square subspaces, also a fixed-point count for triangle transport |
| Grids $g$ | Pairs of directions carried as a matched pair all the way around a triangle |
| Ternary labels | Signed failure of each transported difference to agree across the square |
| Rank at seven | Number of pairs of eigenlines joined in the integral vertex lattice at the eigenvalue gap |

The statements with Lean links below give the formal scope. The other
derivations are research notes, including the comparison at every power of
two, the character formula, the lattice calculation and the proposed tests.
None establishes an exact $m$, nonexistence or priority.

For the direct connection follow [the two incidence matrices](#two-measurements-of-the-same-four-lines)
to [the vertex trace](#which-vertex-directions-carry-the-prism-count)
and [the ternary equations](#the-converse-test).
For the dimensions see [the rational index](#why-p-occurs-and-what-the-index-counts)
and the calculations at [two](#what-the-lattice-remembers-at-two),
[three](#ternary-labels-and-the-affine-question) and [seven](#the-eigenvalue-gap-at-seven).
[One integral map](#an-integral-test-for-all-three-primes) explains the three exceptional primes on signed squares.

## The Jaeger algebra

For the separation test at other parameter sets and two constructions
on 99 points see [related graphs](graph_families.md).

The basic operator algebra has a name. See
[Godsil, Section 23.3](https://www.math.uwaterloo.ca/~cgodsil/quagmire/linalg2/pdfs/LA2.pdf#page=255),
[Guo, Section 5.3.2](https://euclides.ugent.be/fgaf/resources2023/notes/FGaF2023-complete-lecture-notes.pdf#page=40)
and [Smith, Chapter 5](https://dspacemainprd01.lib.uwaterloo.ca/server/api/core/bitstreams/0cf7c8db-05e5-4c54-bb18-b10d8cacbde0/content#page=95).
Smith describes the two-particle interpretation and reproduces
[Jaeger's 1993 lecture notes](https://dspacemainprd01.lib.uwaterloo.ca/server/api/core/bitstreams/0cf7c8db-05e5-4c54-bb18-b10d8cacbde0/content#page=116).

For a nontrivial strongly regular graph with parameters $(n,d,1,2)$
the three relation matrices are $I,A,F_0=J-I-A$.
For each such $B$ the Jaeger algebra $\mathcal J_4$ acts on all
ordered-pair arrays by the generators
```math
 X\longmapsto BX,\qquad X\longmapsto XB,\qquad
 X\longmapsto B\circ X ,
```
where $\circ$ denotes entrywise multiplication. The last three operators
as $B$ varies select the diagonal, edges and nonedges. The first two for
$B=A$ are the endpoint moves $L,R$. Over $\mathbb C$ these five operators
generate exactly $\mathcal J_4$, since $2J=A^2+A-(d-2)I$ recovers both
multiplications by $J$. This generation argument divides by two. We keep
the actual integral matrices when considering reductions.

### Diagonal exchange

Suppose $G$ has parameters $(99,14,1,2)$. Let $\mathcal F$ consist of
symmetric arrays supported on nonedges, excluding the diagonal. Each
nonedge $ij$ has two common neighbours $u,v$. These are nonadjacent
since an edge has only one common neighbour. Thus $ij$ and $uv$ are the
diagonals of a unique square. Write $`(\sigma X)_{ij}=X_{uv}`$ on $\mathcal F$.
Let $S_\pm$ be its two eigenspaces and $P_-$ the orthogonal projection
from all arrays onto $S_-$. On $\mathcal F$ we have $2P_-=I-\sigma$.

All ordered-pair arrays form the natural $\mathcal J_4$-module.
The signed arrays alone do not form a submodule. Take one square with
$X_{ij}=X_{ji}=1$, $X_{uv}=X_{vu}=-1$ and all other entries zero.
Then $(AX)_{uj}=1$ is an edge entry. If the input is already signed,
exchange acts by $-I$. The issue is selecting this subspace from the
pair arrays in the first place.

**Separation.** No element of $\mathcal J_4$ agrees with $\sigma$ on
$\mathcal F$. The same holds for $P_-$. It suffices to test on
```math
 W_3=\{X\in\mathcal F: AX=XA=3X\}.
```
Each endpoint move acts there by $3$, and the three masks act by
$0,0,1$. Hence every element of $\mathcal J_4$ acts by a single scalar
on all of $W_3$. This remains true if we adjoin transposition of arrays.
[`positive_far_rank`](../lean/Conway99/BalancedPositive.lean) gives
$\dim W_3=792+k$. The equations are rational, so extending scalars
to $\mathbb C$ preserves the dimension.

**Lean argument.** By [`sign_scalar_bound`](../lean/Conway99/SquareScalar.lean),
any rational subspace of $W_3$ on which $P_-$ acts by a single
scalar has dimension at most $783$. The zero case uses the
[dual dimension](../lean/Conway99/BalancedMargins.lean)
$m+67$ and [`tip_ceiling`](../lean/Conway99/TipCeiling.lean).
On a nonzero subspace the only other scalar allowed by idempotence is
one. In that case `sign_fixed_bound` gives the upper bound $582$ by a
second moment.
[`jaeger_sign_separation_over` and `jaeger_exchange_separation_over`](../lean/Conway99/JaegerAlgebra.lean)
exclude agreement on these rational inputs embedded in any field of
characteristic zero, including $\mathbb C$.

There is a consequence for descriptions by equations over $\mathbb C$.
Even within $\mathcal F$, no system $T_i X=0$ with $T_i\in\mathcal J_4$
cuts out exactly $S_-$. Indeed the algebra is closed under adjoints,
so both $W_3$ and its orthogonal complement are invariant. If every
$T_i$ vanishes on $W_3$, the common kernel contains $W_3$. Otherwise
one $T_i$ acts there by a nonzero scalar and the common kernel is
orthogonal to $W_3$. These alternatives would force $P_-$ to equal
the identity or zero on $W_3$. The same argument applied to the
adjoint excludes describing $S_-$ as the image of a Jaeger operator.

Here is an independent dimension argument on paper. The adjacency
eigenvalues are $14,3,-4$, with multiplicities $1,54,44$ by the
adjacency equation and trace. The projection $E$ onto the $3$-eigenspace
and its action on matrices are
```math
 E=\frac{A+4I-(2/11)J}{7},\qquad \Pi(X)=EXE .
```
The symmetric matrices in the image of $\Pi$ have dimension
$54\cdot55/2=1485$. Vanishing on edges costs at most $693$ dimensions
and then $3X_{ii}=(AX)_{ii}=0$. This recovers $\dim W_3\ge792$ directly.

For an unordered pair write $F_{ij}=(e_i e_j^t+e_j e_i^t)/\sqrt2$.
For each sign the $2079$ squares give an orthonormal basis
$b^\pm=(F_{ij}\pm F_{uv})/\sqrt2$ of $S_\pm$. The diagonal, edge and
nonedge entries of $77E$ are $42,9,-2$. All four cross pairs are edges,
so the Frobenius inner product gives
```math
 \langle b^\pm,\Pi b^\pm\rangle
 =\frac{42^2+2^2\ \pm\ 2\cdot9^2}{77^2}.
```
Sum over the squares. The sum is independent of the orthonormal basis
of $S_\pm$. Starting that basis with $W_3\cap S_\pm$ shows that each
such direction contributes one, with all remaining terms nonnegative.
Consequently
```math
 \dim(W_3\cap S_+)\le\left\lfloor\frac{52110}{77}\right\rfloor=676,
 \qquad
 \dim(W_3\cap S_-)\le\left\lfloor\frac{43362}{77}\right\rfloor=563.
```
If $\sigma$ acted by one scalar on $W_3$, its square being the identity
would force $W_3$ into one of these two spaces. Both are too small.
Equivalently the two sign projections have ranks at least $116+k$
and $229+k$ on $W_3$, for the minus and plus signs respectively.
This proof does not use a bound on $m$.

### Recovering the sign projection

Write $P_E,P_F$ for the edge and nonedge masks, and form
```math
 B=P_F L P_E R P_F,\qquad B^t=P_F R P_E L P_F,\qquad C=B\circ B^t.
```
Here the transpose and the entrywise product act on the **operator
matrices**, with rows and columns indexed by ordered pairs. This product
differs from masking an input array by a relation matrix. For ordered
nonedges $ij,uv$ the two entries are $A_{iu}A_{uj}A_{jv}$ and
$A_{iu}A_{iv}A_{jv}$. Thus
```math
 C_{ij,uv}=A_{iu}A_{iv}A_{ju}A_{jv}
```
on these indices and zero elsewhere. Both orders of the two moves
must pass through an edge. It follows that $`(CX)_{ij}=X_{uv}+X_{vu}`$
for the opposite diagonal $uv$, and $`(C^2 X)_{ij}=2(X_{ij}+X_{ji})`$.
Hence on **all** arrays
```math
 \boxed{P_-=(C^2-2C)/8}.
```
Over $\mathbb Q$, [`square_words`, `square_schur_transpose` and
`square_schur_projection`](../lean/Conway99/SquareSchur.lean) give
these identities. The [closure statement](../lean/Conway99/SquareSchur.lean)
places both $P_-$ and the extension $I-2P_-$ of $\sigma$ in the unital
algebra generated by $C$.

Both factors of $C$ belong to $\mathcal J_4$. Their entrywise product
lies outside it, since $C/2$ agrees with $\sigma$ on $\mathcal F$.
A single such product suffices. For $K=L+R+I$, the space defining
$m$ is $\ker K\cap\mathop{\mathrm{im}}P_-$. The nonmembership result
concerns the operation specifying its domain. It leaves open whether
the number $m$ can be recovered indirectly from ordinary Jaeger traces.

### The cellular closure

For $`\mathcal A=\mathop{\mathrm{span}}\nolimits_{\mathbb C}\{I,A,J-I-A\}`$ the
placement of the pair operators is
```math
 \mathcal J_4(\mathcal A)
 \ \subsetneq\ \mathop{\mathrm{alg}}(\mathcal J_4(\mathcal A), P_-)
 \ \subseteq\ \mathop{\mathrm{alg}}(\mathcal J_4(\mathcal A), C)
 \ \subseteq\ \widehat{\mathcal A}^{(2)} .
```
The last algebra is the cellular 2-extension in
[Smith, Section 2.3, Definition 6 and Lemmas 5–6](https://arxiv.org/pdf/1103.0262#page=4).
It contains $\mathcal A\otimes\mathcal A$, hence both endpoint moves,
as well as the masks for pair types. It is closed under entrywise
products. In particular $C$ is a cylindric relation restricted to nonedges.

The cellular closure of $\mathcal J_4$ equals this 2-extension.
[Godsil, Sections 31.4–31.5](https://www.math.uwaterloo.ca/~cgodsil/quagmire/algebras/working/coherent.pdf#page=9)
gives the coherent generation by $\mathcal A\otimes\mathcal A$ and
the diagonal mask, both already in $\mathcal J_4$.
For a direct comparison with Smith's definition, products of left and right
multiplications supply $\mathcal A\otimes\mathcal A$. Write
$U=I\otimes J$, $V'=J\otimes I$ and $P_\Delta$ for the diagonal mask.
On the four indices $i,j,u,v$, the matrices $U,V'$ test $i=u,j=v$
respectively. The products $U P_\Delta V'$ and $V' P_\Delta U$ test
$i=v$ and $j=u$. Multiplying $P_\Delta$ on either side by $J\otimes J$
tests $i=j$ and $u=v$. Entrywise products and complements now give
every equality pattern. These are precisely the orbits of simultaneous
vertex permutations on four indices. Their indicators span the other
generator of the 2-extension, the centralizer of the symmetric group
on ordered pairs. This identifies the cellular closure without assuming
that adjoining $C$ alone gives that whole closure.

## Two endpoint moves

On ordered pairs use the free integral module of matrices, with
$L(X)=AX$, $R(X)=XA$, transpose and the coordinate restrictions just described.
Even for a general strongly regular graph $(n,d,\lambda,\mu)$, put
$c=\mu-\lambda$, $f(t)=t^2+ct-(d-\mu)$ and
```math
 D=L-R,\qquad K=L+R+cI,\qquad \Delta=c^2+4(d-\mu).
```
Since $f(A)=\mu J$ and the moves commute,
```math
 DK=KD=\mu[J,\,\cdot\,],\qquad
 D^2+K^2=\Delta I+2\mu(J\,\cdot+\cdot\, J).
```
On matrices with all row and column sums zero these become $DK=KD=0$
and $D^2+K^2=\Delta I$. Thus the alternating sequence of $D$ and $K$
is exact where $\Delta$ is invertible. For instance $KX=0$ implies
$X=D(DX/\Delta)$. Over the integers $\Delta$ kills its homology.
Transpose commutes with $K$ and anticommutes with $D$.

This part is classical algebra. The difference $u-v$ and divided difference
$(f(u)-f(v))/(u-v)$ give the two maps in the
[periodic resolution for a monogenic algebra, Section 2](https://arxiv.org/pdf/math/0702390#page=5).
For a regular graph the same construction works for any polynomial
annihilating adjacency on vectors of sum zero. The divided difference then
contains longer walks. For repeated roots in a residue field the splitting
can fail.

The useful extra datum here is **support in the vertex basis**. A
matrix solving $KX=0$ may have many preimages under $D$ with none of the
required support. Cutting down to edges and squares before taking kernels
retains that information. The coordinate projections need not commute with
the differentials, so arbitrary restrictions do not give a subcomplex.

## One matrix for the two scalar problems

For this section it suffices that $G$ is $d$-regular, each edge lies in
one triangle, and every pair at distance two has two common neighbours.
Write $\mathcal E,\mathcal T,\mathcal S$ for the edges, triangles and
induced squares, with sizes $e,t,s$. A two-token move changes one member
of an unordered pair to an unoccupied neighbour. Let $C$ be identity
plus the adjacency of this graph of pairs. On symmetric hollow matrices it
takes $KX$ with $c=1$ and discards the diagonal.

Let $F$ be the distance-two pairs. Use the three incidence matrices
```math
 U_{e,T}=[e\subset T],\qquad V_{f,S}=[f\text{ is a diagonal of }S],
 \qquad B_{S,e}=[e\text{ is a side of }S].
```
Then $U^tU=3I$, $V^tV=2I$. The edge columns of $C$ are exactly
```math
 C_{\mathcal E,\mathcal E}=UU^t,\qquad C_{F,\mathcal E}=VB .
```
Each edge can move to the other two sides of its triangle. Each square
through it contributes its two diagonals. No other pair is reached.

In diameter two the edge mask and the square partition can actually be
recovered from the two-token graph. Its degrees are $2d-2$ at edges
and $2d$ at nonedges. Two nonedge rows have identical edge neighbourhoods
exactly when they are diagonals of the same square, since those four
neighbours are the sides of that square. The triangle partition is given by
the edge block. This recovery uses the entries of the matrix.

Over the reals split the edge coordinates into $\ker U^t$ and
$\mathop{\mathrm{im}}U$, and the square coordinates into $\mathop{\mathrm{im}}V$
and $\ker V^t$. Using orthonormal coordinates in the four spaces in this order,
the diameter-two matrix has the form
```math
 C=\begin{pmatrix}
 0&0&L_0&0\\
 0&3I&Z&0\\
 L_0^t&Z^t&H_{++}&H_{+-}\\
 0&0&H_{-+}&H_{--}
 \end{pmatrix},\qquad
 Z=\sqrt{2/3}\,(BU)^t .
```
Thus $k=\dim\ker L_0^t$ and
$m=\dim(\ker H_{+-}\cap\ker H_{--})$. For $m$ the missing diagonal
equations hold because the input vanishes on edges. For $k$ a zero
perimeter on every face gives $KW=2\mathop{\mathrm{diag}}(W\mathbf1)$.
Apply $D$ and compare at nonedges to see that $W\mathbf1$ is constant
when the complement is connected. The triangle sums make that constant
zero over $\mathbb Q$. This applies to the noncomplete parameters here.
The normalized splitting requires care at two and three.

If $N$ is unsigned vertex-edge incidence and $h$ sums the opposite edges
in squares, the integral edge Gram identity is
```math
 UU^t+B^tB=(d-3)I+N^tN+h .
```
Distinct edges sharing a vertex are in one triangle or in one square.
Disjoint edges contribute exactly through $h$. This recovers the
[thin edge calculation](archive/flag_moves.md) at eigenvalue $-(d-3)$.
The binary and integral tests use the unnormalized columns.

### Restrictions of the same operators

The letter $h$ occurs in several conventions. In the
[39-vertex test](derivations/fringe_equations.md#testing-the-equations-on-39-vertices)
it is a nullity. Write $\pi$ for the selected columns and entries in
(O2), including the entries after applying $A+4I$. Then
```math
 h=\dim\ker(\pi K|_{S^-}),\qquad h-m=\dim(\mathop{\mathrm{im}}(K|_{S^-})\cap\ker\pi),
 \qquad S^-=\ker V^t .
```
The second formula is rank-nullity on the partial kernel. With $c$ the number of components on the 36 neighbours of the
triangle, taking the extra $c-1$ columns gives the paper bound
$h-m\le15$ on the space of missed outputs. This $h$ differs from the opposite-edge operator above
and from binary cohomology. The dual restriction keeps the equations
but asks for a representative with prescribed input columns zero. It
gives [the dimension](derivations/restricted_periods.md#removing-columns-of-periods) $`q`$
with $p-3\le q\le p$ for two triangles sharing a vertex on paper.

At 99 one can also see both signs at once. Let $\sigma$ exchange the
diagonals, and on centered matrices put
$\mathcal R(Y)=(2A+I)Y(2A+I)/49$. The latter involution is positive
on the two pure spectral blocks and negative on the mixed block.
On centered symmetric matrices supported on nonedges,
$\mathcal R(Y)=\sigma Y$ implies that $\sigma Y$ is centered too.
Now $(Y-\sigma Y)/2$ is a signed mixed solution, and $(Y+\sigma Y)/2$
is a commuting equal-diagonal solution. Conversely their sum satisfies
the equation. This separates the two signs only after allowing
division by two. With the rows and columns on a closed neighbourhood
forced to vanish, the [root calculation](derivations/commuting_pairs.md#comparing-the-two-spaces-on-the-same-columns)
gives $2m\le1011+w_x$ by [`commuting_bound`](../lean/Conway99/CommutingPairs.lean).
The individual summands need not respect all the prescribed zeros.

### Reading prisms without finding any prisms

Put $R_0=(BU)^t(BU)$. Its diagonal is $3(d-2)$. Lines meeting at a
vertex have four common squares, one for each choice of their other
endpoints. Disjoint lines have $\binom j2$ common squares if there are
$j$ edges between them. The joins form a matching by uniqueness of a
triangle on an edge. Conversely opposite sides have disjoint carrier
triangles, since an intersection would give another triangle at a cross edge.
Each square contributes two opposite pairs, whence $N_2+3P=2s$.

There are $3(d/2-1)$ lines meeting any one line. Sum the squares of the
Gram entries to obtain
```math
 \boxed{\quad \frac94\mathop{\mathrm{tr}}((ZZ^t)^2)=
 \mathop{\mathrm{tr}}(R_0^2)=
 9t(d-2)^2+48t(d/2-1)+4s+12P .\quad}
```
At 99 the right side is $374220+12P$. Equivalently, with
$Q=C_{\mathcal E,\mathcal E}$ and $W_0=C_{\mathcal E,F}C_{F,\mathcal E}$,
$\mathop{\mathrm{tr}}(QW_0QW_0)=4\mathop{\mathrm{tr}}(R_0^2)$.
This last expression needs only the two-token adjacency and the degree mask.
[`incidence_moment`](../lean/Conway99/PairMoment.lean) uses one row per
square at 99. In `incidence_gram` the factor four accounts for the two
diagonals and both orders of each diagonal.

[Audenaert, Godsil, Royle and Rudolph](https://arxiv.org/pdf/math/0507251#page=9)
show that the ordinary symmetric squares of strongly regular graphs with
the same parameters are cospectral. The displayed trace retains the degree
mask between moves. Different $P$ therefore distinguish such graphs by
a trace even when their ordinary pair spectra agree. A fourth moment of
$Z$ alone does not give the nullity of the last block column.

### The prism trace in the Jaeger algebra

Here is a paper translation of the preceding moment into ordered-pair
operators. Let $P_E,P_F$ mask edges and nonedges. Write $M=L+R$,
$Q_o=P_E(I+M)P_E$, and let $I$ in the next formula denote the identity
on all pair arrays. Put
```math
 \Pi_T=Q_o(Q_o-2I)(Q_o+I)/12,\qquad B_o=P_F M\Pi_T .
```
On ordered edges the allowed moves within one triangle form a six-cycle.
There are no moves to other triangles within the edge block. Hence $Q_o$
has eigenvalues $3,2,0,-1$ there and vanishes off the block. The polynomial
projects onto the constant vector of each six-cycle. For each triangle take
its indicator on the six ordered edges divided by $\sqrt6$. The image under
$B_o$ has value $1/\sqrt6$ on an ordered nonedge precisely when its square
uses a side of the triangle. Each square occurs in four orders, giving
$B_o^* B_o$ on this basis equal to $\tfrac23 R_0$. It is zero on the
orthogonal complement. Thus at 99
```math
 \tfrac94\mathop{\mathrm{tr}}((B_o^* B_o)^2)=374220+12P.
```
This calculation uses only $\mathcal J_4$ and its given action on
ordered pairs. It requires neither an extra exchange operator nor the
choice of one orientation for each square. The projection formula uses
division by 12, so reducing it modulo two or three would be invalid.

### Two measurements of the same four lines

For the rest of the discussion take diameter two. Write $H$ for the
triangle by vertex incidence matrix and $I_s=BU$ for square by triangle
incidence. On a nonedge $ij$ the corresponding square marks **four**
triangles, two through each endpoint. Keep a second matrix $W$ of the
other triangles through those same endpoints. In symbols
```math
 S=V I_s,\qquad
 W_{ij,L}=H_{L,i}+H_{L,j}-S_{ij,L}.
```
Equivalently $W$ marks a line through one endpoint when the other
endpoint has no neighbour on it. Its row sum is $d-4$.

Set $a=d/2$, $R_0=I_s^t I_s$ and $R_1=W^t W$. Their entries are

| Lines | $R_0$ | $R_1$ |
| --- | ---: | ---: |
| Equal | $3(d-2)$ | $3(n-3d+3)$ |
| Meeting at a point | $4$ | $4\binom{a-2}2$ |
| Disjoint with $j$ joins | $\binom j2$ | $(3-j)^2$ |

For the middle entry of $R_1$, the common point is one endpoint. The
other has as its two common neighbours with that point a choice of two
vertices on distinct remaining lines. For the last entry choose one
unmatched vertex on each line. Thus the difference has a simple form.
```math
 R_1-2R_0=9J-5HAH^t+\left(4\binom{a-2}2+3\right)HH^t .
```
Here $n=2a^2+1$ by counting two-step paths. In particular the difference
factors through the vertex space over the rationals. At 99 the coefficient
on $HH^t$ is 43. The two forms agree up to scale on $\ker H^t$ because
there $W=-V I_s$.

To sum the last row put $\rho=3(a-1)$, $D_0=t(t-1-\rho)/2$ and
$X_0=e(a-1)^2$. These count meetings per line, disjoint pairs, and joins
between disjoint pairs respectively. For a join choose a line at each
end other than its own. They are disjoint by uniqueness of the triangle
on the join. The identity
$(3-j)^4=81-65j+50\binom j2-36\binom j3$ for $0\le j\le3$ gives
```math
 \mathop{\mathrm{tr}}(R_1^2)=
 t\left(9(n-3d+3)^2+\rho\left(4\binom{a-2}2\right)^2\right)
 +2(81D_0-65X_0+100s)-72P .
```
At 99 [`nonedge_values`, `nonedge_moment` and `nonedge_joint`](../lean/Conway99/ComplementMoment.lean)
use one row per unordered nonedge. They give the entries above and
```math
 \boxed{\mathop{\mathrm{tr}}(R_1^2)=15276492-72P,\qquad
 \mathop{\mathrm{tr}}(R_1^2)+6\mathop{\mathrm{tr}}(R_0^2)=17521812.}
```
This explains why the two counts alone cannot improve a prism bound by
eliminating $P$. The matrices retain information beyond their traces.
In particular, reducing **the very same** $`W`$ modulo three tests a
[vertex labeling](#the-converse-test).

### Which vertex directions carry the prism count

Put $T=I_s H$. In a row for a square each corner has weight two and
each third vertex on a side has weight one. The four third vertices
are distinct by uniqueness of triangles and the two common neighbours
of each diagonal. No third vertex meets another corner. Two such
vertices on consecutive sides cannot be adjacent. Two on opposite
sides are adjacent precisely when they complete a prism. Hence
```math
 \mathop{\mathrm{tr}}(T^t T)=20s,\qquad
 \mathop{\mathrm{tr}}(A T^t T)=64s+6P.
```
Indeed the corners and the eight edges from corners to third vertices
each contribute 32 to the second trace per square. Each prism is counted
on three squares in two orders.
[`vertex_trace` and `vertex_adjacency`](../lean/Conway99/VertexMoment.lean)
give both identities at 99, with $T$ formed by matrix multiplication.

There is a useful way to read this on the 99 vertices. For adjacency
eigenvalue $b$, let $`u_b=\|T E_b\|_F^2`$ for the orthogonal spectral
projection $E_b$. Since every row sums to 12,
```math
 u_{14}=3024,\qquad u_3+u_{-4}=38556,\qquad
 3u_3-4u_{-4}=90720+6P .
```
In particular each unit increase in $P$ transfers $6/7$ of squared
norm from the $-4$ eigenspace to the $3$ eigenspace. These are aggregate
norms. Deciding whether a particular direction survives reduction
modulo three requires more information.

## Transport, curvature and groups

Take [Davis's cyclic transport](https://itsdavis.com/solved-conjectures/results/conway-99-transport/holonomy/primitive/).
On an edge $xy$ with third vertex $z$, it sends $y$ to $z$ and $z$ to $x$.
For any other $u\sim x$ it sends $u$ to the opposite point $v$ in
$x,y,v,u$. Write $T_{xy}:N(x)\to N(y)$ for the resulting bijection,
$J_x$ for the involution matching the other two vertices on each triangle
through $x$, and $H_{xyz}=T_{zx}T_{yz}T_{xy}$. View permutations as matrices.

There are two ways to count the same failure of transport to preserve
the local picture. Choose one orientation for each triangle and edge.
```math
 \sum_{xyz\in\mathcal T}(\mathop{\mathrm{tr}}H_{xyz}-2)=2P,\qquad
 \sum_{xy\in\mathcal E}(\mathop{\mathrm{tr}}(J_xT_{yx}J_yT_{xy})-2)=6P .
```
The two base directions return. Each extra fixed point around a triangle
is a partner triangle, and the two ends of the prism exchange roles.
Across an edge each preserved exterior pair makes a prism in which this
edge is a cross edge. It contributes two directions on each of three cross
edges. In particular
```math
 \sum_{xy\in\mathcal E}\|J_yT_{xy}-T_{xy}J_x\|_F^2
       =2(d-2)e-12P .
```
The fixed-point calculation refines the [three wing matchings](derivations/triangle_columns.md#counting-the-longer-links-by-comparing-three-matchings).
Two exterior directions paired at the base, paired at both intermediate
vertices and returning individually form the two other rows of a grid.
The nine vertices are distinct by the unique attachment to the base
triangle. Each already has its two common neighbours for every nonadjacent
pair of grid positions, so no extra edge is possible. There are six base
triangles per grid. Higher powers of the permutations record the longer
cycles discarded by these three counts.

### When transport has no holonomy

Let $G$ be connected with the local rules above and $d=2a$.
If transport around every closed walk is the identity, choose labels
$\pm 1,\ldots,\pm a$ at a base vertex and carry them everywhere.
It is necessary to know that **mates** transport to mates. Trivial
triangle holonomy gives $2P=t(d-2)$, so the nonnegative energy above
is zero. Hence the mate rule is global.

Following direction $i$ three times returns along a triangle. Its inverse
is direction $-i$. Different axes commute by the square rule. These
moves give a transitive action of $\mathbb F_3^a$. The stabilizer is a
linear code $C_0$ and the graph is a Cayley graph of $\mathbb F_3^a/C_0$
with the images of the signed coordinate directions. Distinct signed
unit steps and distinct two-axis sums represent distinct vertices of the
radius-two ball, by the local rules. Thus $C_0$ has no nonzero word of
weight at most four. Conversely such a quotient has exactly this transport
by translation. This is stronger than carrying just the matched axes.
For example it forces the vertex count to be a power of three.
Trivial graph automorphisms would not make transport trivial.

A weaker hypothesis also has a consequence. If the holonomies of every
triangle and square are trivial, attach these faces and pass to the
universal cover. On the finite base the triangle count already forces
mate preservation, and this local property lifts. The face relations now
give path independence on the cover. The action of the finite ternary
group above is transitive. The cover therefore has a power of three
vertices, and its order is a multiple of the order of the finite base. In a graph of
order 99 there must be curvature on some elementary face. The triangle
count already forces it on triangles under the current prism bounds.

### A dimension test on the translation examples

Let $H=\mathbb F_3^a/C_0$, with generator images $s_i$ as above. Write
$\chi_p$ for the complex character associated with $p\in C_0^\perp$,
and $\lambda(p)=2a-3\mathop{\mathrm{wt}}(p)$. In the character component
$p$ a symmetric square weight has the form
```math
 X_{xy}=\chi_p((x+y)/2)\,F((x-y)/2),\qquad
 F(\epsilon s_i+\eta s_j)=\epsilon\eta\,z_{ij}\quad(i<j),
```
with $F$ zero elsewhere and $\epsilon,\eta=\pm1$.
This uses the signed rule on opposite diagonals. Translation is free on
squares with a fixed pair of axes. Taking the second Fourier transform
in the difference variable gives a scalar test on $\binom a2$ columns.
Write $`\tilde q_i\in\{0,1,-1\}`$ for the integer representative of $q_i$.
Then the block consists precisely of the $z$ satisfying
```math
 \sum_{i<j}\tilde q_i\tilde q_j z_{ij}=0
 \quad\text{for all }q\in C_0^\perp\text{ with }
 1+\lambda(p+q)+\lambda(p-q)\ne0 .
```
Indeed the transform of $F$ is the displayed quadratic times $-3$ with
the unnormalized Fourier convention. The two endpoint eigenvalues
supply the scalar preceding it. Division by two in the group changes
only a sign of the character index. This gives a family of quadratic
evaluation problems in varying dimensions, including quotients with
diameter greater than two. The latter use weights supported at distance
two and impose $KX=0$ everywhere.

For the full Hamming graph $H(a,3)$ with $a\ge3$ the signed space so
defined is zero. At a difference supported on three coordinates $i,j,k$
the equation is the sum of three independent sign characters on those
coordinates. The coefficient of $\epsilon_i\epsilon_j$ is
$(\chi_p(s_k)+\chi_p(-s_k))z_{ij}$, and the factor is $2$ or $-1$.
The same reasoning works if the code has minimum nonzero weight at
least seven, when such a triple has no other representation of weight
at most three. For $a=2$ the equation on the two-coordinate support
requires exactly one active character coordinate and gives $m=4$.

For edge weights in component $p$ use the same midpoint and a coefficient
$w_i$ on edges of direction $i$. With $c_i=\chi_p(s_i)+\chi_p(-s_i)$,
triangle and perimeter sums say $(1+c_i)w_i=0$ and
$c_jw_i+c_iw_j=0$. Hence $k=0$ for every such quotient with $a\ge3$.
If all coordinates are active, three indices force all coefficients
zero. Any inactive index forces its own coefficient and then the others
zero. For the rook graph $a=2$ this gives $k=4$.

In the 243-vertex Golay example, $a=11$ and the code has weight-five
relations. The triple argument no longer isolates the three coefficients.
The Hamming graph and this quotient have identical local transport and
the same $P/e=(a-1)/3$. What differs is which sums of directions coincide
globally. This is why a local curvature calculation alone misses a large
part of the signed dimension.

## The integral face complex

Return to $(n,d,1,2)$ with connected complement. Write $r(X)=X\mathbf1$,
$\nabla f_{ij}=f_j-f_i$, $\nabla_F f$ for its restriction to nonedges
extended by zero, and $E(f)=A\mathop{\mathrm{diag}}f+\mathop{\mathrm{diag}}f A$.
Use symmetric hollow face matrices $Y$, constant on each triangle's edges
and on each square's two diagonals. Consider
```math
 R^{\mathcal E}\ \xrightarrow{\ B_1\ }\ R^{\mathcal T}\oplus R^{\mathcal S}\
 \xrightarrow{\ B_2\ }\ \mathop{\mathrm{Alt}}(F)/\nabla_F R^V ,
```
```math
 B_1W=KW-2\mathop{\mathrm{diag}}r(W),\qquad B_2Y=[A,Y]\pmod{\nabla_F}.
```
Here $\mathop{\mathrm{Alt}}(F)$ means alternating matrices supported on
nonedges, also in characteristic two. Its quotient is free over $\mathbb Z$
by choosing a spanning tree of the complement. On an edge the two external
sums in the commutator cancel in pairs by matching across squares. The last
two terms are the difference of the other sides of its triangle. Thus for
paired square entries, vanishing on the edges is equivalent to triangle
constancy.

[`face_complex`](../lean/Conway99/FaceComplex.lean) gives face membership and
$[A,B_1W]=\nabla_F(2r(W))$ over any commutative ring.
The unsigned boundary appears automatically from the first move.
The second differential keeps track of the gradients that were lost on
deleting the diagonal. This extends the [rational gradient test](triple_defects.md)
and [binary face calculations](archive/surface_cohomology.md).

### Exactly which gradients occur

For vertex weights $z$, let $Y_z$ assign to each face the sum of its
vertex weights. Set $T=dI+A$.
[`face_lift_commute` and `face_obstruction`](../lean/Conway99/FaceGradient.lean)
give
```math
 [A,Y_z]=\nabla_F(Tz),\qquad
 [A,Y]=\nabla_F g\ \Longrightarrow\
 \nabla((T-I)g)=2\nabla r(Y)
```
for symmetric $Y$ in the second formula.
[`face_gradient_iff`](../lean/Conway99/FaceComplex.lean) makes the second
test sufficient for **some** face matrix if the right side is replaced
by $2\nabla s$ for some vertex vector $s$ and the coefficient ring contains
$b$ satisfying $b((d-1)^2+1)=2$. The explicit choice is
$z=g+b(A-(d-1)I)s$. The scalar hypothesis works at all powers of two
for even $d$, since $((d-1)^2+1)/2$ is odd. Over $\mathbb Z$ it need
not hold. The unconditional perimeter and commutator identities still do.

Over $\mathbb F_2$ with $d$ even the test becomes $Ag=g$ modulo constants.
Here $A^2=A$ and $A\mathbf1=0$. Each such class has the unique
representative $Ag$ in $\mathop{\mathrm{im}}A$. At 99 this gives exactly
[54](../lean/Conway99/BinaryImage.lean) extra gradient directions compared
with the zero-commutator test. In the notation of
[`surface_identity`](../lean/Conway99/SurfaceIdentity.lean),
```math
 \dim\ker B_1=98+h^1,\quad
 \dim(\ker B_2/\mathop{\mathrm{im}}B_1)=54+h^2,\quad
 m_2+h^1=253+h^2 .
```
Here the $h^i$ use the repository's original binary differentials.
The old and new second cohomology groups differ.

### Why $p$ occurs, and what the index counts

Over $\mathbb Q$ the two cohomology dimensions are $k$ and $1+p$.
For the second, given a closed face matrix with $[A,Y]=\nabla_F g$, subtract
a perimeter with the same triangle sums and row sums $g/2+c\mathbf1$.
Choose $c$ so the total row sum is twice the total triangle sum.
After fixing the triangles, changes with triangle sum zero realize all
centered rows. On one triangle the difference of two sides gives the
difference of two point masses on vertices, and the graph is connected.
The remainder vanishes on edges and commutes with $A$. Two such
representatives differ by a perimeter of a thin edge weighting, since the
difference has zero triangle sums and constant, hence zero, row sums.
The quotient consists of the nonedge unit and
[the periods](../lean/Conway99/BalancedPeriods.lean).

There is also a dual description. Let $U_\theta,U_\tau$ be the two
nonconstant rational eigenspaces, of ranks $f,g$, and
$M$ the signed square space. On their tensor product take the map
```math
 \rho(u\otimes v)=(X|_{\mathcal E},\ (X_{ij}+X_{ab})_{ij,ab\text{ opposite}}),
 \qquad X=uv^t+vu^t .
```
Read one value per square. Its kernel is $M$. A functional on the target
is a symmetric hollow matrix $Y$ with paired square entries and free
edges. Its pairing with $\rho(u\otimes v)$ is $u^tYv$ using **unordered**
pairs. It vanishes identically precisely when the compression of $Y$
to centered vectors commutes with $A$, equivalently
$[A,Y]=\nabla z$ on all pairs. Indeed the commutator is alternating and
its centered block vanishes exactly for gradients.

The integral change of variables
[`face_shift_iff`](../lean/Conway99/FaceGradient.lean) reads
```math
 [A,Y]=\nabla z \quad\Longleftrightarrow\quad
 [A,Y-E(z)]=-\nabla_F z.
```
It follows from $`[A,E(z)]_{ij}=(A^2)_{ij}(z_j-z_i)`$ and changes no
nonedge entry. Normalize $z$ to have sum zero when $n$ is invertible.
Over the rationals, and over the split rings at two used below,
this gives an equivariant isomorphism $\ker\rho^t\simeq\ker B_2$.
Over arbitrary rings retain $z$ as part of the data or fix its value at
one vertex. Subtracting $E(z)$ without normalizing $z$ can change the
answer by a constant edge weight.

Taking dimensions cancels the entire edge term. In the rational
representation ring of any automorphism group $\Gamma$ we obtain
```math
 \boxed{[M]+[\ker B_1]-[\mathrm{periodSpace}]
       =[U_\theta\otimes U_\tau]-[\mathbb Q^{\mathcal S}]+[\mathbf1].}
```
This uses semisimplicity in characteristic zero and invariant pairings.
The square representation on the right is the ordinary permutation
representation. It measures **sums** of diagonals. A difference of
diagonals on the left changes sign when the diagonals are exchanged.
For any $\gamma\in\Gamma$ the right side has character
$`\chi_\theta(\gamma)\chi_\tau(\gamma)-\#\mathcal S^\gamma+1`$.
For example at the identity it gives $m+k-p=fg-s+1$.

| $(n,d)$ | $(\theta,\tau)$ | $(f,g)$ | $s$ | $fg-s+1$ |
| --- | --- | --- | ---: | ---: |
| $(9,4)$ | $(1,-2)$ | $(4,4)$ | 9 | 8 |
| $(99,14)$ | $(3,-4)$ | $(54,44)$ | 2,079 | 298 |
| $(243,22)$ | $(4,-5)$ | $(132,110)$ | 13,365 | 1,156 |

At 99 the numerical identity is [`period_rank`](../lean/Conway99/BalancedPeriods.lean).
The measured grid rank and its remaining kernel split $p$ further by
[`grid_decomposition`](../lean/Conway99/PrismRemainder.lean).
The additional balanced dimension satisfies
$b+2k=67+p+p_0+\kappa$ by [`balanced_periods`](../lean/Conway99/BalancedPeriods.lean),
where $p_0$ measures the period radical and $\kappa$ the silent space.
There is an obstruction to equating $p$ and $k$ by pairing.
[`period_pair_vanish`](period_pairing.md#a-pairing-obstruction)
annihilates every pairing from the eight listed operators. Any pairing
of that form is perfect only if both spaces vanish.
A nontrivial automorphism is unnecessary for the dimension statement.
Even if the automorphism group is trivial the local transport group remains
meaningful.

## What the lattice remembers at two

### The 44 extra binary directions

Write $M_j$ for all signed solutions over $R_j=\mathbb Z/2^j$ with
$KX=0$, $C_j$ for all commuting equal-diagonal square solutions with
zero edges, and $C_j^0$ for the latter with row sums zero. Here $j\ge1$.
Write $m_2$ for the **binary** signed dimension and
$b_j=\dim_{\mathbb F_2}\mathop{\mathrm{red}}\nolimits_2 M_j$, so $b_1=m_2$.
The subscript on $m_2$ denotes the field, not the lifting level.

At 99 the uncentered binary commuting space has dimension
$`m_2+111`$ ([Lean](../lean/Conway99/BoundaryTurnTriangles.lean)).
[`face_balance_section`, `face_row_rank` and `face_centered_rank`](../lean/Conway99/FaceBalance.lean)
identify its row image with
```math
 W_2=\ker_{\mathbb F_2} A\cap\mathbf1^\perp,\qquad
 \dim W_2=44,\qquad \dim C_1^0=m_2+67.
```
The section starts with $Y_z$ for $z\in W_2$ and removes the perimeter
of the restriction of $Y_z$ to edges. This preserves its row sums.
[`face_rows_power`](../lean/Conway99/FaceReduction.lean) gives exactly
```math
 r(C_j)=4R_j\,\mathbf1+2^{j-1}W_2 .
```
Thus the 44 directions from $W_2$ disappear on reducing any lift modulo
four back to binary. [`face_four_centered`](../lean/Conway99/FaceReduction.lean) also gives a
centered representative for every surviving class at modulus four.
The constant row has a different origin. Each
square contributes four times its label to the total, while the nonedge
unit has row sum $84=4\cdot21$. The two terms in the formula are
independent since 99 is odd.

### Comparing the two lifting sequences

The following argument is on paper. It addresses the first question
under [compare global lifts](derivations/commuting_pairs.md#exact-lifting-criterion).
The additional cost of imposing the root conditions remains open.

1. At all levels the signed equations force $X\mathbf1=0$.
   For clarity let $z=X\mathbf1$. The sum of $X$ on unordered distinct
   pairs in $N(i)$ is $-z_i$ by matching the opposite diagonals. Thus
   $`(AXA)_{ii}=-2z_i`$. On those pairs the sum of $AX+XA$ is
   $`(A^2XA)_{ii}=2z_i+2(Az)_i`$, since $`(XA)_{ii}=0`$.
   Hence $(I+2A)z=0$, and $I+2A$ is invertible over $R_j$.
   This avoids cancelling two in the [row calculation](archive/parity_defect.md#row-sums-over-arbitrary-coefficients).
2. The two centered eigenspaces over $R_j$ are free of ranks 54 and 44,
   by the projectors with denominators 99 and 7 over the local integers
   at two. Their forms are perfect by orthogonal direct sum. On the two
   pure blocks $K$ acts by $7,-7$. The centered symmetric kernel of $K$
   consists exactly of the mixed block and its transpose, even at two.
   Consequently $\ker\rho=M_j$. Conversely zero edge entries force the
   diagonal zero by the diagonal equation. The transpose-kernel argument
   above works over $R_j$ as well. An alternating matrix with zero
   centered block is a gradient, by testing $e_i-e_o,e_j-e_o$.
   The unordered pairing introduces no factor of two.
3. For any rectangular matrix over $R_j$, the ratios of the kernel sizes
   of the matrix and its transpose depend only on the two free ranks.
   Diagonalize over the local ring, or lift to an integer matrix and
   take Smith form. It follows that
   $|\ker B_2|=|R_j|^{693+2079-2376}|M_j|=|R_j|^{396}|M_j|$.
4. Removing arbitrary triangle values costs a factor $|R_j|^{231}$.
   In fact put the desired value on one edge in each triangle. Adjust
   the rows to be constant by triangle-sum-zero weightings. These realize
   all centered rows by vertex differences, and centering uses the unit 99.
   Subtracting the resulting perimeter erases the triangle values without
   changing the gradient. Also every even gradient is attainable on
   squares alone, using a triangle-sum-zero weighting with prescribed
   centered rows.
5. The gradient test has image of size $|R_j|^{98}/2^{44}$, since a
   gradient modulo two has 54 available dimensions out of 98 and all
   even gradients occur. Dividing by this and the triangle factor gives
   $|C_j|=2^{44}|R_j|^{67}|M_j|$. Dividing once more by the exact row
   image gives $|C_j^0|=2^{\min(j,2)}|R_j|^{66}|M_j|$.

For a fixed integral system multiplication by two identifies its solutions
at level $j-1$ with the kernel of reduction modulo two at level $j$.
The size at level zero is one. Taking successive ratios yields the
following **candidate comparison at all levels**.
```math
 \boxed{\quad\dim\mathop{\mathrm{red}}\nolimits_2 C_j=b_j+67+44[\,j=1\,],\qquad
 \dim\mathop{\mathrm{red}}\nolimits_2 C_j^0=b_j+66+[\,j\le2\,].\quad}
```
In Smith form the uncentered commuting system would have the same
nonunit 2-primary elementary divisors as the signed system plus 44
copies of 2. Centering replaces those extras by one copy of 4. This
explains why subtracting only the characteristic-zero dimension gap
at every lifting level gives the wrong first step.

[`face_residue_losses`](../lean/Conway99/FaceReduction.lean) covers the
first loss inequality and the total remaining loss. The two all-level
equalities above have a larger scope. In particular neither implies a
numerical bound on the final lifting depth.
[`period_two_losses`](../lean/Conway99/SquareReduction.lean) gives
```math
 p+(m_2-m)+(98+h^1-k)=53+h^2 .
```
The two parentheses measure different failures to lift. The target $p=k$
amounts to $h^2-h^1=45+(m_2-m)$. The equations alone leave this open.

## Ternary labels and the affine question

[Djematene's paper, questions at the end](https://github.com/amazing-source/strongly-regular-graphs-research/blob/main/papers/srg243_eight/srg243_eight.tex)
asks whether every strongly regular graph with $\lambda=1,\mu=2$ admits
a bijection to a ternary affine space carrying every triangle to an affine
line. A first question there is whether the ternary vertex-line incidence
kernel always contains a nonconstant label. The two questions differ.
A bijection onto a ternary affine space requires a power of three vertices.
For example it would rule out 99. A single label would not do that.

For a vertex function $z$ let $\partial z$ assign to a square with diagonals
$ij,uv$ the signed difference
```math
 (\partial z)_{ij}=z_i+z_j-z_u-z_v.
```
This is also the change $(z_j-z_u)-(z_v-z_i)$ of a directed difference
under square transport. At each vertex $i$ there are $n-d-1$ squares,
at an adjacent pair there are $d-2$, and a nonadjacent pair occurs once.
With one signed coordinate per square this gives
```math
 \partial^t\partial=(n-d-2)I+J-(d-1)A.
```
The transpose takes a signed matrix to its vector of row sums.
At 99 the three Gram eigenvalues are $0,44,135$. The factors 2 and 3
therefore enter even before imposing $KX=0$.

### A map from the line equations to the square equations

Let $a=d/2$, and assume $z_i+z_j+z_k=0$ on every triangle over
$\mathbb F_3$. Then $Az=-az$. Put $B_z=\mathop{\mathrm{diag}} z$,
$N_z=(z_i+z_j)_{ij}$ and $E_z=AB_z+B_zA$. The hollow symmetric
matrix for $\partial z$ is
```math
 X=N_z-AB_zA-2E_z-(a+2)B_z .
```
The diagonal vanishes by the equation on $Az$. On an edge the single
common neighbour makes the entry zero by the triangle equation. On
nonedges the two common neighbours give the opposite diagonal.
Using $A^2=(d-2)I-A+2J$ and $Az=-az$ gives
```math
 KX=3\big((a-1)N_z-AB_zA-aE_z-(3a-2)B_z\big)=0 .
```
Taking the difference of the moves instead gives
```math
 \boxed{D X=(d-4)\nabla_F z\quad\text{over }\mathbb F_3.}
```
Indeed $D(AB_z A)=-(d-2)D B_z+2\nabla(Az)$ and
$D E_z=2\nabla z-D B_z$, so the coefficient on $\nabla z$ is
$d-4$ and that on $D B_z$ is $a-2$, its negative modulo three.

Thus the failure of a square to be an affine parallelogram is itself
a solution of the signed equations over $\mathbb F_3$. This calculation does
not establish that there is a rational lift. In the ternary translation examples all linear
coordinate functions give zero square defect.

The factor $d-4$ is important. At degree 14 it is a unit. The commutator
recovers every difference of the original labels on nonedges and hence,
by connectivity of the complement, the labels up to a constant. At
degree 22 the factor vanishes. The defect then commutes with $A$ and
$AX=XA=X$ over $\mathbb F_3$. The defect can still be nonzero.
The change occurs exactly when the eigenvalue gap squared $4d-7$ vanishes
modulo three.
[`ternary_transport`](../lean/Conway99/TernaryTransport.lean) gives
both endpoint identities for every parameter set under discussion.

This singles out 99 in the parameter list of Berlekamp, van Lint and
Seidel as given in [Djematene's introduction](https://github.com/amazing-source/strongly-regular-graphs-research/blob/main/papers/srg243_eight/srg243_eight.tex).
The last column describes what is recovered **from a line label**.
It does not assume existence of a graph or of a nonconstant label.

| $n$ | $d$ | $\sqrt{4d-7}$ | $D\partial z$ modulo three |
| ---: | ---: | ---: | --- |
| 9 | 4 | 3 | $0$ |
| 99 | 14 | 7 | $\nabla_F z$ |
| 243 | 22 | 9 | $0$ |
| 6,273 | 112 | 21 | $0$ |
| 494,019 | 994 | 63 | $0$ |

For the arithmetic, let $q=\sqrt{4d-7}$. The multiplicities of
$(-1\pm q)/2$ differ by $(n-1-2d)/q=d(d-4)/(2q)$, using trace zero.
This makes $q$ integral unless $d=4$, where $q=3$ anyway.
Substitute $4d=q^2+7$ to get $q\mid63$.
The nontrivial case has $q>1$. Thus every admissible gap except seven
is divisible by three.

At 99, if $\partial z=0$, the directed differences are invariant under
opposite-side moves. One explanation uses the
[ordered transport theorem of Davis and Codex](https://itsdavis.com/solved-conjectures/results/conway-99-transport/holonomy/primitive/).
The differences would be constant on all directed edges. Reversal negates
the value, so $z$ is constant by connectivity.

The [Lean statements for 99](../lean/Conway99/TernarySquares.lean)
use the full vertex map $z\mapsto N_z-AB_zA+E_z$, which contains the
negated triangle sum on edges. Under the triangle hypothesis it agrees
with the signed matrix above. `ternary_square_entries`,
`ternary_square_value` and `ternary_square_equation` give the support,
the diagonals and the mixed equation. `ternary_square_injective` says that
two full matrices agree if and only if their vertex labels differ by
a constant, with no external transport hypothesis. Consequently the line
kernel modulo constants injects into the ternary signed kernel.
[`ternary_square_gradient` and `ternary_square_recovery`](../lean/Conway99/TernarySquares.lean)
give the commutator and the recovery formula at 99.

### The converse test

There are two distinct questions. When does an arbitrary vertex function
produce a signed solution? Which signed solutions come from line labels?

For the first question keep $z$ arbitrary. Write $\partial z$ as a hollow
symmetric matrix supported only on nonedges. Set $b=Hz$ and
$\ell=H^t b=(aI+A)z$. At 99
[`ternary_complement_bridge` and `ternary_complement_iff`](../lean/Conway99/TernaryMomentBridge.lean)
give an identity on every pair. On nonedges it reads
```math
 \boxed{(K\partial z)_{ij}=(S b)_{ij}-\ell_i-\ell_j=-(WHz)_{ij}.}
```
Both sides are zero elsewhere when $W$ is extended by zero. To see the
cancellation, set $Y=N_z-AB_z A+E_z$. At 99 in characteristic three,
$\partial z=Y+H^t\mathop{\mathrm{diag}}(b)H$. The second summand
cancels the edge values and diagonal. Applying $K$ to $Y$ gives
$-N_\ell$. Applying $K$ to the second summand gives $N_\ell-Wb$.
This is the same incidence matrix $W$ whose **rational** fourth moment
counts prisms.

The row sums of $\partial z$ are $(J-A-I)z$ by the vertex Gram identity.
A solution of $KX=0$ has zero row sums over $\mathbb F_3$ at 99.
Hence $\ker WH$ lies in the image of the [rank 45 projector](../lean/Conway99/TernaryPlane.lean)
$J-A$. The formal statements are
[`ternary_mixed_plane` and `ternary_complement_rank`](../lean/Conway99/TernaryMomentBridge.lean),
including $\mathop{\mathrm{rank}}(WH)\ge54$. Inside that plane, put
$\gamma=\sum_i z_i$. Then $\ell=\gamma\mathbf1$, so the remaining
test is exactly $T z=2\gamma\mathbf1$ on squares. This uses the same
$T$ as the vertex trace.

In particular $\ker(K\partial)=\ker H$ holds precisely if
$\ker W\cap\mathop{\mathrm{im}}H=0$. A full column rank test on $W$ would
be sufficient but is stronger. This is a question about rejecting
spurious labels. Even equality would leave the size of $\ker H$ open.

For the second question there is an exact test.
[`ternary_recovery`](../lean/Conway99/TernaryMomentBridge.lean)
states that over $\mathbb F_3$ at 99, for any matrix $X$ and any vertex
function $z$,
```math
 \boxed{X|_{\mathcal E}=0,\quad KX=0,\quad DX=\nabla_F z
       \quad\Longleftrightarrow\quad
       Hz=0,\quad X=N_z-AB_zA+E_z.}
```
In particular testing the commutator modulo the **same gradients used
for the periods** selects the line labels among signed solutions.
Here is the algebra behind the stronger forward implication. The mixed
equation implies $JX=XJ=0$ and $D^2X=X$. The gradient equation gives
$(I+A)z=\gamma\mathbf1$, since $K\nabla_F z=\nabla(((d-1)I+A)z)=0$
and $(I+A)^2=I+A-J$ in this field. Expand $D\nabla_F z$ to get
$X=N_z-AB_zA+E_z-2\gamma J$. Reading the zero edge entries gives
$(Hz)_L=\gamma$ on every line. Summing over the 231 lines gives
$0=7\sum z_i=\gamma$. This removes the constant and proves the test.

Write $r$ for the dimension of this space of matrices. By
[`ternary_square_rank`](../lean/Conway99/TernarySquares.lean),
```math
 r+1=\dim\ker H,\qquad
 r+\mathop{\mathrm{rank}}H=98,\qquad
 2r+\mathop{\mathrm{rank}}(J-HAH^t)=44.
```
The [lower bound 26 on the last rank](../lean/Conway99/LabelDimension.lean)
gives $0\le r\le9$. A nonconstant ternary label is equivalent to
$r>0$, or equivalently to the last rank being at most 42. A lower
bound on the dimension of the entire mixed kernel would have to be
supplemented by control of its image under the commutator test.

One numerical consequence on paper shows how selective this test is.
The rational kernel on signed squares has a saturated integral lattice
of rank $m$. Its reduction has dimension $m$ and is contained in the
ternary mixed kernel. By the [lower bound on](../lean/Conway99/EdgeEight.lean) $`m`$
and $r\le9$, the map $X\mapsto[DX]$ on that reduction has rank at
least $m-r\ge290-9=281$. Even restricting to solutions that lift
integrally, at least 281 independent directions remain visible after
quotienting the commutator by gradients.

### Where a nonconstant label could land

At 99 the image is in the radical of the ternary signed kernel with
the square-coordinate dot product. Indeed every signed solution $X$ has
$2[J,X]=DKX=0$, hence constant row sum. The row equation then forces that
constant to be zero since $2d+1=29$ is a unit modulo three. Pairing with
$\partial z$ gives zero by the transpose formula.

Let $\Lambda$ be the saturated integral signed kernel in one coordinate
per square, $`\Lambda^\#`$ its dual lattice, $M(3)$ the full ternary kernel
and $\bar\Lambda$ its integral reduction. For the ternary line kernel
$K_{\rm line}$ this suggests the following more refined test, on paper.
```math
 \dim K_{\rm line}-1\ \le\
 \underbrace{\dim M(3)-m}_{\text{failure to lift at three}}
 +\underbrace{\dim_{\mathbb F_3}(\Lambda^\#/\Lambda)[3]}_{\text{radical of the integral reduction}} .
```
Project the injected image to $M(3)/\bar\Lambda$. Its kernel lies in
$\bar\Lambda\cap\bar\Lambda^\perp$. In an integral basis of the saturated
kernel this intersection is the nullspace of its Gram matrix modulo
three, which measures precisely the displayed discriminant term. A label
must survive in at least one of the two places. No lower bound on
$\dim K_{\rm line}$ is supplied by this inequality. The commutator test above
separates the label subspace within the radical. The remaining question is whether it is nonzero.
The [ternary rank bound](archive/ternary_rank.md) addresses the size of
the source, independently of these targets.

At 99 the stronger formal trace statement
[`ternary_square_radical`](../lean/Conway99/TernarySquares.lean)
pairs the image with **every** $Y$ satisfying $KY=0$ and zero edge entries,
without a symmetry or sign hypothesis on $Y$. For symmetric signed $Y$
the matrix trace equals four times the square-coordinate pairing, and
four is a unit at three.

## An integral test for all three primes

The signed support used for $m$ and the gradient quotient used for
$p$ fit in one integral map. The two scalar identities below are in
Lean. Their interpretation by Smith factors is a paper deduction. Let $S^-$ be the free module of symmetric matrices supported on
nonedges with opposite signs on opposite diagonals. Put
```math
 \Psi:S^-\longrightarrow \mathop{\mathrm{Sym}}(V)
     \oplus\left(\mathop{\mathrm{Alt}}(V)/\nabla_F\mathbb Z^V\right),
 \qquad X\longmapsto (KX,[DX]).
```
The second target includes **all** edges, with gradients extended by
zero there. It is free by a spanning forest of the complement. This
distinction is needed for the recovery theorem. The construction
commutes with graph isomorphisms, with the sign on $S^-$ retained
under a swap of diagonals.

Suppose $d>2$. The map is injective over the rationals. The torsion
subgroup of its integral cokernel has exponent dividing
```math
                    2(d-2)(4d-7).
```
Here is a direct argument using arbitrary coefficient rings. Write a
kernel element as $KX=0$, $DX=\nabla_F z$. Then
$0=KDX=K\nabla_F z=\nabla(((d-1)I+A)z)$.
Write $((d-1)I+A)z=c\mathbf1$. Since $(2A+I)X=DX$ and
$KDX=0$, we have
```math
 (4d-7)X+8JX=(2A+I)^2X=D\nabla_F z.
```
The right hand side has zero diagonal because $\nabla_F z$ vanishes
on edges. Hence $8JX=0$ by constancy down each column. Expand the
right hand side to get
```math
 (4d-7)X=(d-2)N_z-N_{Az}-2(d-2)B_z+E_z+2AB_z A .
```
On an edge $ij$ with third vertex $u$ this reduces to
$2(d-2)(z_i+z_j)+2(z_i+z_j+z_u)-2c=0$.
Subtract the equation at another edge of the triangle. Connectivity
makes $2(d-2)z$ constant, so $2(d-2)D\nabla_F z=0$. This gives the
claimed annihilator on every kernel, without dividing by two.
[`signed_gradient_annihilator`](../lean/Conway99/SignedGradient.lean)
gives this scalar identity for every commutative ring, even without
symmetry or the opposite signs, assuming zero diagonal and edge entries
and the two equations.
Over $\mathbb Q$ the kernel is zero. For each nontrivial Smith factor
reduce modulo that factor, where its basis vector belongs to the kernel
and has additive order equal to the factor.

The **signed** condition sharpens the exponent. Let $b=2(d-2)z_i$,
independent of $i$. The edge equation says that twice the vertex sum
on any triangle is $2c-2b$. At a nonedge $ij$ with opposite diagonal
$uv$, the expansion gives
```math
 (4d-7)X_{ij}=(2d-3)(z_i+z_j)+2(z_u+z_v)-2c.
```
Add the equation on the other diagonal. The signs cancel, so
$(2d-1)(z_i+z_j+z_u+z_v)=4c$. Subtract $4b$ to see that three times
the vertex sum on any square is $4c-4b$. Consequently $Y_{6z}$ is
constant on edges and constant on nonedges. It is a linear combination
of $A,J,I$ and commutes with $A$. The face lift identity now gives
```math
 0=[A,Y_{6z}]=6\nabla_F((dI+A)z)=6\nabla_F z .
```
Apply $D$ to obtain $6(4d-7)X=0$. This is
[`signed_exponent`](../lean/Conway99/SignedExponent.lean) over every
commutative ring, including rings with zero divisors. Combine it with
`signed_gradient_annihilator` by Bézout. The resulting paper bound on
the exponent of the torsion subgroup is
```math
 \boxed{2\gcd(3,d-2)(4d-7).}
```
This eliminates every prime except 2, 3 and 7 throughout the parameter
list, since the eigenvalue gap divides 63. At 99 the bound is
$294=2\cdot3\cdot7^2$. For the 99-vertex case the three tests are
as follows.

* At two $D=K+I$. Thus $X=\nabla_F z$, and the square condition is
  zero sum of the four vertex labels. Conversely that condition gives
  $(I+A)z=Jz$ by the vertex Gram identity, so $K\nabla_F z=0$.
  If one uses the ordered transport connectivity of Davis and Codex,
  the directed differences are constant. Their sum around a triangle
  then makes them zero. This last step uses the external result and
  would reduce the exponent bound at 99 to 147.
* At three the exact recovery test identifies the kernel with
  $\ker H/\langle\mathbf1\rangle$. All Smith factors divisible by
  three are divisible only once. Thus the 3-primary torsion of
  $\mathop{\mathrm{coker}}\Psi$ is a vector space of dimension $r$.
  Equivalently a nonconstant line label exists precisely when the
  integral image fails to be saturated at three. This uses the
  elementary divisor argument above in addition to the Lean theorem.
* At seven $2(d-2)$ is invertible, so $z$ is constant. The kernel
  consists precisely of the signed matrices with $AX=XA=3X$ in
  characteristic seven. This condition includes the support constraints
  missing in the ambient lattice calculation below.

The 3-primary question can be posed without a choice of basis. Given a
class represented by an integral $X$ with $\Psi X\equiv0\bmod3$, send
it to the class of $\Psi X/3$ in the cokernel. This is well defined,
injective by rational injectivity, and onto the subgroup killed by
three. In particular it respects the action of the automorphism group.
The missing result is to force or exclude this torsion for a hypothetical
99-vertex graph. Torsion in just one coordinate of $\Psi$ does not
settle the question.

### A test modulo nine

For the two equations together, lifting from three to nine has a
particularly simple outcome. By `signed_exponent` any solution
modulo nine satisfies $294X=0$, so $3X=0$ and $X$ reduces to zero
modulo three. A nonconstant ternary line label therefore gives a
signed matrix which cannot be lifted with **both** equations intact.
A lift of the mixed equation by itself remains possible on this evidence.

The same modulus is the first power of three at which two of the
prism traces detect $P$ at all. The integral formulas at 99 give
```math
 \mathop{\mathrm{tr}}(R_0^2)\equiv3P,\qquad
 \mathop{\mathrm{tr}}(AT^tT)\equiv6P\pmod9 .
```
Here $R_0=I_s^t I_s$ and $T=I_s H$. In particular reducing either
trace only modulo three erases all dependence on $P$.

For a concrete next comparison, lift a ternary class to an integral
signed array $\widetilde X$ and form
```math
 \left(K\widetilde X/3,\quad
       (D\widetilde X-\nabla_F\widetilde z)/3\right)
```
using any integral lift $\widetilde z$ of its label. This represents
the class of $\Psi\widetilde X/3$ above. Reducing the pair modulo
three and quotienting by the image of $\Psi$ modulo three makes the
answer independent of both choices. It gives an injective map from
the label quotient, since zero in this last quotient would allow a
correction by three times an integral signed array and a gradient,
producing a lift modulo nine. The unresolved comparison is whether
the first or second component separately can vanish after correction,
and how the corresponding subspaces interact with $I_s H$.
Being visible at the same modulus supplies no implication by itself.

## The eigenvalue gap at seven

The following calculation concerns the **ambient** lattice, before
imposing edge or square support. It separates one arithmetic obstruction
from all the geometric ones. Work over the 7-adic integers $R$ at 99.
The sum-zero vertex lattice $L_0$ splits off because 99 is a unit. Put
```math
 O=R[t]/((t-3)(t+4)),\qquad
 r=\mathop{\mathrm{rank}}\nolimits_{\mathbb F_7}(A-3I)|_{\mathbf1^\perp}.
```
The reduction of $I+2A-J$ kills constants and equals $2(A-3I)$ on
the centered part. Thus $r$ is the [Seidel rank](archive/square_residues.md)
with the convention there. The repository gives
$`r\le42`$ ([Lean](../lean/Conway99/ResidueLattice.lean)).

Let $R_b$ denote an eigenline for $t=b$. As $O$-modules the proposed
description is
```math
 L_0\simeq O^r\oplus R_3^{54-r}\oplus R_{-4}^{44-r}.
```
To see the gluing, let $E,F$ be the full integral eigenlattices.
The projectors have denominator seven, so
$E\oplus F\subset L_0\subset (E\oplus F)/7$ where the last term denotes
the lattice of vectors divided by seven. The image of $L_0/(E\oplus F)$
in $E/7E\oplus F/7F$ intersects neither factor, by saturation. It is
the graph of an isomorphism between two subspaces. Lift adapted bases.
Each paired block is generated by $e,f,(e+f)/7$ and is a copy of $O$,
since applying $A+4$ and $3-A$ to the third generator recovers $e,f$.
Reduction of $A-3$ has rank one on this block and zero on an unpaired
line. This proves the claimed count as an argument over $R$.

On $L_0\otimes_R L_0$ set $a_0=54-r$ and $b_0=44-r$. The ordinary
ordered-pair complex predicts
```math
 \ker D/\mathop{\mathrm{im}}K\simeq\mathbb F_7^{a_0^2+b_0^2},
 \qquad
 \ker K/\mathop{\mathrm{im}}D\simeq\mathbb F_7^{2a_0b_0}.
```
Indeed any tensor block with an $O$ factor is exact. On $O\otimes_R W$
write a vector as $u+t v$ with $A$ acting on $W$. The equation
$(t-A)(u+t v)=0$ forces $u=(A+1)v$, so it is in the image of
$t+A+1$. The reverse equation forces $u=-Av$. On unpaired eigenlines
one differential vanishes and the other is multiplication by $7$ or
$-7$. Same eigenvalues contribute to the first group and different
ones to the second. Transpose splits the latter into two parts of
dimension $a_0 b_0$, since two is invertible.

Thus a symmetric centered $K$-cycle faces at most $(54-r)(44-r)$
independent obstructions to being an **integral** commutator of a
centered skew matrix over $R$. At $r=42$ this is 24, at $r=40$ it is
56 and at $r=38$ it is 96. These are illustrative substitutions.
No lower rank assumption is needed. This calculation gives no control
of where an integral preimage is supported. That is exactly the issue
when one tries to replace the full commutator image by the triangle
rotations or other sparse moves. Compare the earlier
[homology test](archive/period_carriers.md#what-was-tried-for-a-proof).

The analogous lattice at 243 has eigenvalue gap nine and the vertex
count is divisible by three. Both the single-layer gluing calculation
and the splitting off of constants require modification there.

## Fixed examples and a separation of the questions

[`pair_moments.py`](../experiments/pair_moments.py) uses the rook graph
and the eight fixed graphs of [Djematene](https://github.com/amazing-source/strongly-regular-graphs-research/blob/main/papers/srg243_eight/srg243_eight.tex).
The input is the existing [construction library](../experiments/sister_graphs.py).
In the two plane constructions the program obtains the oriented dependence
by taking the kernel of four columns over $\mathbb F_3$.
From `conway-99/experiments` run

```sh
uv run --no-project --with python-flint --with numpy --with scipy python -B pair_moments.py
```

These diagnostics are outside Lean. The program checks the adjacency
polynomial, then compares the two moments, their difference at the Gram
level, the two vertex traces, triangle transport and mate transport.
It tests both ternary equations on a basis of triangle labels.
Here $E_2$ counts directions returning after two turns around a triangle
but not after one, summed once per triangle. The last three columns count
dimensions over $\mathbb F_3$ of line labels, labels with zero square defect
and the image of the defect, respectively. Constants are included in both
label columns.

| Graph | $\mathop{\mathrm{tr}}(R_0^2)$ | $P$ | $E_2$ | Labels | Zero defect | Image |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Rook | 612 | 6 | 0 | 4 | 3 | 1 |
| G1 | 3,795,660 | 8,910 | 0 | 12 | 6 | 6 |
| G2 | 3,717,900 | 2,430 | 0 | 8 | 1 | 7 |
| G3 | 3,738,636 | 4,158 | 0 | 7 | 1 | 6 |
| G4 | 3,756,780 | 5,670 | 2,592 | 8 | 2 | 6 |
| G5 | 3,743,172 | 4,536 | 6,804 | 6 | 2 | 4 |
| G6 | 3,727,620 | 3,240 | 2,052 | 6 | 1 | 5 |
| G7 | 3,726,972 | 3,186 | 3,402 | 6 | 1 | 5 |
| G8 | 3,734,748 | 3,834 | 1,080 | 6 | 1 | 5 |

Four comparisons matter.

* All eight share the strongly regular parameters and hence their
  two-token spectra. Here the fourth moment with the mask separates all
  eight because the prism counts in the paper are distinct.
* G5 has 378 more prisms than G3. The earlier
  [numerical estimates of](archive/observation_budget.md#test-on-eight-graphs-with-243-vertices) $`m`$
  put G5 at 1536 and G3 at 1580. G6 and G7 have the same number of
  grids, 459, and the same three label dimensions, but quite different
  second turns and different estimates of $m$. Neither comparison is
  a theorem about a hypothetical 99-vertex graph.
* Djematene gives affine embeddings for **all eight**. In G2, G3, G6,
  G7 and G8 the only labels with zero square defect in this test are
  constants. Affineness of the triangles therefore has to be studied
  with nonzero square defects allowed. Even in G1 the full line kernel
  contains six more dimensions than the labels arising from translations.
* In all eight larger graphs the observed ternary $\ker W$ has dimension
  one. The row sum 18 explains the constant direction. In all eight,
  $\dim\ker(WH)=\dim\ker H$, so this direction has no nonzero preimage
  under $H$. For the rook graph $W=0$ and the three dimensions
  $\dim\ker W,\dim\ker(WH),\dim\ker H$ are $6,9,4$. At 99 the row sum
  of $W$ is ten, so the constant obstruction disappears.

There is a useful group interpretation of the zero-defect column.
Evaluate a basis modulo constants at every vertex, with one base value
subtracted. Say the result lies in $\mathbb F_3^b$. The multiset of
increments at a vertex is independent of the vertex, because square
transport and cyclic triangle transport preserve each increment.
It is symmetric under negation by the mate involution. Its span is the
whole target by connectedness and linear independence modulo constants.
The image is closed under each increment, and counting edges in both
directions shows that fibres separated by an increment have equal size.
Thus the map is onto with equal fibres, so $3^b\mid n$.
This also gives a dimension restriction without a global group action.

## Further questions

* **An open question from the literature.** Does every graph in the
  $(n,d,1,2)$ family have a ternary affine realization in Djematene's
  sense? The first scalar target is a nonconstant line label. At 99 the
  test is to decide whether the integral image of $\Psi$ is saturated
  at three. Equivalently, is there a nonzero ternary signed solution
  whose commutator is a nonedge gradient? The condition on the
  commutator cannot simply be dropped.
* **A question about the pair representation.** For a fixed parameter set,
  which joint moments of the two-token adjacency and the degree mask
  control the two different nullities? The fourth moment above recovers
  $P$. The next test is a mixed product involving the signed diagonal
  subspace and the triangle subspace, retaining the intervening equal
  diagonals. Any claimed inequality should survive the examples above.
* **An integral question.** Can one compare the two all-level lifting
  sequences with a specified list of vertex columns held zero?
  The global change of variables subtracts $E(z)$ and can violate those
  conditions. The extra cost is the open step for the
  [root argument](derivations/commuting_pairs.md#exact-lifting-criterion).

The last two are questions raised by this calculation. No priority claim
is made for their formulations.
