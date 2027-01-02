# Diamond-free realization at 1,176 vertices

## Statement

Does a finite simple graph on 1,176 vertices exist with degree 50,
four common neighbours on every edge, two common neighbours on every
nonedge, and no induced $K_4$ minus an edge? The unrestricted
[parameter set in Brouwer's table](https://aeb.win.tue.nl/graphs/srg/srgtab1151-1200.html)
has unknown status. The diamond-free requirement gives the point graph
of a partial quadrangle $\mathrm{PQ}(5,9,2)$ by the
[partial quadrangle correspondence](https://arxiv.org/pdf/1303.0473#page=3).
It would provide a second realization of the [simultaneous ternary
conditions](graph_families.md#what-a-simultaneous-solution-would-require)
if Conway's graph also exists. The two existence problems are independent
targets here. No implication between them is assumed.

The target remains open in this work. The results below are paper
arguments, with separate diagnostics on a fixed construction. We obtain
an induced subgraph candidate on 276 vertices, a hollow real completion
with the exact adjacency polynomial, and restrictions on constructions
using a transitive group. A binary completion has not been obtained.

## From squares to lines

In the absence of diamonds every neighbourhood is a disjoint union
of cliques, since a path of length two induced in a neighbourhood
would yield a diamond. The four common neighbours on an edge therefore
give ten copies of $K_5$ at every point. Every edge determines one
maximal clique of size six, called a line. No outside point can have
two neighbours on a line. There must be $1176\cdot10/6=1960$ lines.
The adjacency matrix must satisfy
```math
 A^2=48I+2A+2J,\quad A\mathbf1=50\mathbf1.
```
The two restricted eigenvalues are $8,-6$ with multiplicities $500,675$,
respectively, by the trace. The nonedges have unique induced squares.

The [coordinate construction](cube_algebras.md) suggests ten
coordinates with six symbols each. It produces the right neighbourhoods
in $H(10,6)$, and
$1+10\cdot5+\binom{10}{2}5^2=1176$ points in a radius-two ball.
But a covering from this connected finite graph would have constant
fibre size, by lifting across each edge. This requires
$1176=2^3\cdot3\cdot7^2$ to divide $6^{10}$. It also precludes a
perfect packing by these balls. A quotient of a binary cube by a
linear code has order a power of two. Neither construction gives the
requested graph. This does not exclude other quotients or arbitrary
partial quadrangles.

## Prescribing a whole line neighbourhood

Fix a line $L$ of six points. For $i\in L$ let $U_i$ be the neighbours
of $i$ outside $L$. These six sets are disjoint, each consisting of
nine copies of $K_5$. Every point of $U_i$ has exactly one neighbour
in $U_j$ for $j\ne i$, since it and $j$ already have $i$ in common.
Thus each pair of sets is joined by a perfect matching. The remaining
set $W$ has 900 points with no neighbour on $L$. Each point of $W$
sees two vertices in each $U_i$ and 38 in $W$. Every point of $U_i$
has 40 neighbours in $W$.

### A construction over the field of nine elements

Take $F=\mathbb F_3[\iota]/(\iota^2+1)$ and index $L$ by
$`S=\{0,1,2,\iota,1+\iota,2+\iota\}`$. Write
```math
 v_i=(i,i^2),\qquad \delta_{ij}=\det(v_i,v_j)=ij^2-i^2j .
```
Construct 276 vertices and all their mutual adjacencies as follows.

1. Make $L$ a clique. Join $i$ to its own 45 points $(i,g,b)$ with
   $g\in F$ and $`b\in\{1,\ldots,5\}`$.
2. Inside $U_i$, join distinct points with the same $g$.
3. Between $U_i,U_j$ use the bijection
   $(i,g,b)\mapsto(j,g+\delta_{ij},b)$.

The last rule is symmetric because $\delta_{ji}=-\delta_{ij}$.
Let $H$ be the resulting adjacency matrix. It has
$15+270+54\cdot10+15\cdot45=1500$ edges. Each of the 825 edges
inside a specified six-point line has its four common neighbours in
that line. A matching edge has no common neighbour yet.

To see why no count is exceeded, a path through $U_k$ between distinct
$U_i,U_j$ shifts $g$ by $\delta_{ik}+\delta_{kj}$. Its difference
from the direct shift is
```math
 \delta_{ik}+\delta_{kj}-\delta_{ij}=(k-i)(j-i)(j-k)\ne0
```
for $k\ne i,j$. This follows by expanding the determinant.
The shift is quadratic in $k$, so a prescribed difference can occur
for at most two intermediate indices. For the direct shift, unequal
last symbols give two paths through $U_i,U_j$ themselves, and equal
symbols give an edge. For any other shift, neither endpoint set
contributes a path. Two points of one $U_i$ in different cliques
have just $i$ in common in this subgraph. Pairs meeting $L$ have
exactly their required common neighbours. This accounts for all
pair types and shows that $H$ is diamond-free.

## The real completion

Write $U=\bigcup U_i$ and $B=H[U,U]$. A symmetric completion has the form
```math
 A=\begin{pmatrix}H&\widetilde N\\ \widetilde N^t&Z\end{pmatrix},
 \qquad \widetilde N=\binom{0_{6\times900}}{N}.
```
Writing $G=(48I+2H+2J-H^2)[U,U]$, the upper block of the equation
requires $NN^t=G$. The other rows and columns of this defect are zero.
Its row sums on $U$ are 480, and the diagonal there is 40.

### Spectrum needed for the factorization

Let $M$ be the adjacency matrix on $(i,g)$ given by the translations
$g\mapsto g+\delta_{ij}$. Thus
```math
 B=M\otimes I_5+I_{54}\otimes(J_5-I_5).
```
Let $V$ be the 264-dimensional space of vectors summing to zero
separately on each of the six $U_i$. It is invariant under $B$.
We claim that all eigenvalues of $B|_V$ lie strictly between $-6$
and $8$ and have even multiplicity.

Translation in $F$ splits $M$ into matrices of order six. For
$\chi_{uv}(a+b\iota)=\exp(2\pi\mathrm i(ua+vb)/3)$ the matrix is
$M_{uv}=(\chi_{uv}(\delta_{ij}))_{i,j\in S}-I_6$. The trivial character
gives $J_6-I_6$ and contributes to $V$ only on the four-dimensional
zero-sum space of the last symbol. This gives eigenvalues $4,-2$.
Nontrivial characters occur in conjugate pairs with the same real
spectrum. Here are the characteristic polynomials for one of each
pair. Put $a=x^3-3x^2+1$, $b=x^3+3x^2-6x$, $c=x^2+2x-2$.

| $(u,v)$ | $\det(xI-M_{uv})$ | Traces of powers one through six |
| --- | --- | --- |
| $(1,0)$ | $a(b+1)$ | $0,30,-60,450,-1470,7944$ |
| $(0,1)$ | $(x^2-4x+1)c^2$ | $0,30,12,306,420,3534$ |
| $(1,1),(1,-1)$ | $a(b-17)$ | $0,30,-6,234,-120,2004$ |

These are finite algebraic calculations. To reproduce them start at
$T_0=I_6$ and use
$`(T_{r+1})_{ij}=\sum_{\ell\ne j}(T_r)_{i\ell}\chi_{uv}(\delta_{\ell j})`$
with $\omega^2=-1-\omega$ for the primitive cube root. Newton's identity
$j a_j=-\sum_{r=1}^j a_{j-r}\mathop{\mathrm{tr}}T_r$, $a_0=1$, gives the
coefficient of $x^{6-j}$. All factors have roots in $(-5,4)$.
For the cubics this follows from their signs at the two endpoints
and positivity of the derivative outside the interval. The quadratics
follow directly. The resulting eigenvalues on $V$ add either four or
minus one to these roots, proving the claim.

On $V$ the Gram matrix $G$ is $(8I-B)(B+6I)$, positive definite by
the preceding calculation. On vectors constant on each $U_i$ it has
eigenvalue 480 on the constants and zero on their five-dimensional
orthogonal complement. Indeed each row sums to 80 over each $U_j$,
as follows by summing $48I+2H+2J-H^2$ over that set.
Thus its rank is 265.

### Construction of the missing real blocks

Choose an orthonormal eigenbasis $u_1,\ldots,u_{264}$ of $`B|_V`$
with eigenvalues $\beta_j$ ordered in equal pairs. On 900 positions
use the orthonormal real Fourier basis consisting of the constant,
449 sine and cosine pairs and the alternating direction. Use the first
132 pairs as $`w_1,\ldots,w_{264}`$. Let $P$ project onto the next 115
pairs. Set
```math
 \begin{aligned}
 N&=\frac{2}{45}J_{270,900}
    +\sum_{j=1}^{264}\sqrt{(8-\beta_j)(\beta_j+6)}\,u_jw_j^t,\\
 Z&=-6I+\frac{44}{900}J_{900}
    +\sum_{j=1}^{264}(8-\beta_j)w_jw_j^t+14P .
 \end{aligned}
```
The row and column sums of $N$ are 40 and 12, respectively, and $Z$
has row sum 38. On each plane spanned by $u_j,w_j$ the completed
matrix has the block
```math
 \begin{pmatrix}\beta_j&\sqrt{(8-\beta_j)(\beta_j+6)}\\
 \sqrt{(8-\beta_j)(\beta_j+6)}&2-\beta_j\end{pmatrix}
```
with eigenvalues $8,-6$. On each of the five contrasts of the six
points and the corresponding normalized sets $U_i$, the block is
$`\left(\begin{smallmatrix}-1&\sqrt{45}\\\sqrt{45}&3\end{smallmatrix}\right)`$
with the same eigenvalues. On the three sets $L,U,W$ the row-sum
quotient is
```math
 \begin{pmatrix}5&45&0\\1&9&40\\0&12&38\end{pmatrix}
```
with eigenvalues $50,8,-6$. The unused nonconstant Fourier space
contributes 230 eigenvalues $8$ and 405 eigenvalues $-6$. Thus the
full spectrum is $50^1,8^{500},(-6)^{675}$. The 50-eigenvector is
constant, which gives the exact polynomial $A^2=48I+2A+2J$.
Each Fourier pair contributes constant diagonal to $Z$ because
its two coefficients coincide. The total trace is zero and $H$ is
hollow, hence $Z$ has zero diagonal too.

This is a real symmetric completion. It does not show that the
remaining entries are binary. For any hollow completion with the above
polynomial and row sums, $\sum_j A_{ij}(1-A_{ij})=0$. Requiring every
entry in $[0,1]$ therefore forces binary entries. The additional
diamond-free condition still has to be imposed.

## What remains for a graph

For this particular $H$, a completion exists if and only if the
following choices can be made.

1. Choose a binary $270$ by $900$ matrix $N$ with $NN^t=G$.
2. Set $w_j=N^t u_j/\sqrt{(8-\beta_j)(\beta_j+6)}$. Choose a rank-230
   orthogonal projection $P$ perpendicular to these $w_j$ and the
   constants so that the formula for $Z$ gives a hollow binary matrix.
3. Require the two common neighbours of every nonedge of the completed
   matrix to be nonadjacent. This is precisely the diamond test.

For necessity in step 1, each row has 40 ones from the diagonal
of $G$. The column sums have total 10,800 and sum of squares
$270\cdot480=129600$, forcing every one to be 12. The five contrasts
of the $U_i$ lie in $\ker G$, so each column selects two vertices
in each $U_i$. They lie in different five-point cliques since the
corresponding off-diagonal entries of $G$ within a clique vanish.
The vectors $w_j$ are orthonormal by the Gram equation. The cross
block equation $BN+NZ=2N+2J$ determines $Zw_j=(2-\beta_j)w_j$.
The remaining restricted space has only the two allowed eigenvalues
and their multiplicities force rank 230 for $P$. Conversely the
block proof above works for any such choices. The incidence condition
in step 1 and the binary and diamond conditions in steps 2 and 3 are
unresolved. Failure for this particular $H$ would leave the original
question open.

There is a further combinatorial requirement on step 1. Each of the
675 matching edges must have four common neighbours in $W$ and these
must form a clique. A point of $W$ cannot be assigned to two matching
edges with a common endpoint. Those two edges would lie on the same
line through that endpoint and the point of $W$, contradicting the
absence of triangles of matching edges. Its 12 selected neighbours
in $U$ thus induce a matching together with isolated vertices.
There are only ten lines through the point, so this matching has
size at least two. Its average size is $675\cdot4/900=3$.

## A restriction on the group construction

The pair centralizer construction for the cubes uses a transitive
group. For the 1,176-vertex parameters **no transitive automorphism
group can preserve an equitable partition into 24 blocks of size 49**. In
particular this rules out every Cayley graph whose group has a normal
Sylow 7-subgroup, including the abelian construction. This restriction
does not require diamond-freeness.

*Proof.* First assume the partition is equitable and its quotient is
transitive. Its quotient matrix $Q$ is symmetric, regular of degree
50 with constant diagonal $b$, and
```math
 Q^2=48I+2Q+98J .
```
The diagonal $b$ is even by the handshake identity on 49 vertices.
On the orthogonal complement of
the constants the eigenvalues are $8,-6$. If $f$ is the multiplicity
of 8 then $24b=14f-88$. In particular $b\equiv1\pmod7$.
The bound $Q\preceq8I+42J/24$ gives $b\le9$. Hence $b=8$ and $f=20$.

The positive semidefinite matrix
```math
 C=32I+7J-4Q
```
is 56 times the orthogonal projection to the $-6$ eigenspace.
It has diagonal seven, so $|C_{ij}|\le7$ and the off-diagonal entries
of $Q$ are in $`\{0,1,2,3\}`$. In the Gram representation of $C$, points
coincide exactly at off-diagonal zeros of $Q$. By transitivity their
common multiplicity is $m$. Let $n_j$ count entries of value $j$ off
the diagonal in a row of $Q$ for $j=1,2,3$. These counts are multiples
of $m$ because inner products are constant on each coincidence class.
The row sum, squared norm and size give
```math
 n_1+2n_2+3n_3=42,\quad n_1+4n_2+9n_3=98,\quad
 n_1+n_2+n_3=24-m .
```
Thus $n_3=10-m$, $n_2=3m-2$, $n_1=16-3m$. In particular $m$ divides
two. Cubing the Gram entries gives the Gram matrix of tensor cubes,
whose total sum must be nonnegative. But each row sum is
```math
 343m+27n_1-n_2-125n_3=384m-816<0 .
```
This is a contradiction.

For a transitive action preserving an arbitrary block system the
setwise stabilizer of a block acts transitively on that block, but
may permute the other blocks. Equitability therefore requires a
separate argument or hypothesis. A normal subgroup acting transitively
on each block suffices, as its elements preserve all blocks setwise.
For a regular action of a group with a normal Sylow 7-subgroup, the
orbits of that subgroup have size 49 and the induced group on the
24 orbits is transitive. The preceding contradiction applies.

## Reproduction

Run the [fixed construction](../experiments/diamond_realization.py)
from the experiments directory.

~~~sh
uv run --no-project --with python-flint --with numpy --with scipy python -B diamond_realization.py
~~~

The adjacency, defect and character polynomial checks use integers.
The final Fourier completion uses floating point to check the formulas
numerically. Its entries include negative values. There is no search
over graphs or matching systems and no Lean verification of this note.
