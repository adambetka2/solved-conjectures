# Hamming graphs and the cellular 2-extension

## What is constructed

Start with an alphabet, a number of coordinates and a permutation
action on words. Construct a cellular algebra on ordered pairs,
recover a simple graph on the diagonal, and check its distance relations.
The graph is obtained from a concrete representation. A list of abstract
intersection numbers would leave the existence of that representation
undecided.

The examples under discussion are all $H(2,q)$, the ordinary cubes
$Q_n=H(n,2)$ and the folded cubes $F_n$ for $n\ge5$. The construction
below also treats $H(n,q)$ for arbitrary $n\ge1,\ q\ge2$.
The [lattice graphs](https://aeb.win.tue.nl/drg/graphs/Hamming.html) and
[folded 5-cube](https://aeb.win.tue.nl/drg/graphs/Clebsch.html) have
classical combinatorial constructions. Here the algebra on pairs gives
a second derivation. No priority claim is intended. All deductions in
this note are on paper.

The 2-extension is an algebra. The group in the comparison acts
simultaneously on the two words of a pair. We work over $\mathbb C$
for the algebras and over $\mathbb F_3$ for the explicitly specified
signed operators. Equality of algebras in characteristic zero is not
used to assert equality of their reductions.

## Construction from coordinate equality

**1. Construct the pair algebra.** Put $\Omega=[q]^n$ and
$G=S_q^n\rtimes S_n$. Independently permute the alphabet in each
coordinate, and permute the coordinates. On $\Omega^2$ take
```math
 \mathcal C=\mathop{\mathrm{End}}\nolimits_G(\mathbb C^{\Omega^2}).
```
It has a zero-one basis, the indicators of orbits on four words.
Indeed a commuting matrix is constant on each orbit. Transposition
permutes these relations, their entrywise products are zero or
themselves, and ordinary products remain invariant. This is a concrete
cellular algebra.

**2. Recover the vertices and adjacency.** The subset
$`\Delta=\{(x,x):x\in\Omega\}`$ is invariant. On this diagonal the orbits
of pairs of vertices are indexed by the number $h$ of coordinates
where the two symbols differ. Denote their matrices by $A_h$.
Take $A=A_1$. It is symmetric and hollow. Equivalently, writing
$L=J_q-I_q$, this is
```math
 A=\sum_{i=1}^n I^{\otimes(i-1)}\otimes L\otimes I^{\otimes(n-i)} .
```
Every row has $n(q-1)$ ones. Each move changes one coordinate, and
correcting each differing coordinate in turn realizes distance $h$.
This proves existence of the Hamming graph on the diagonal.

**3. Verify the parameters.** From a pair at distance $h$, changing
one symbol decreases the distance in $h$ ways, preserves it in
$h(q-2)$ ways and increases it in $(n-h)(q-1)$ ways. In particular
```math
 A^2=n(q-1)I+(q-2)A+2A_2 .
```
For $n=2$ this gives every parameter set
$(q^2,2(q-1),q-2,2)$. In order $q=4,5,6,7,8$ these are respectively
$(16,6,2,2)$, $(25,8,3,2)$, $(36,10,4,2)$, $(49,12,5,2)$
and $(64,14,6,2)$. When $n>2$ the graph has diameter greater than two.
The comparison to Conway then uses the distance-two relation only.

**4. Recover the square operation.** If the differing coordinates
are $i,j$, the two common neighbours correct $i$ and $j$ in opposite
orders. They differ in those same two coordinates. Thus the other
diagonal is unique. In ordered-pair coordinates the required operator
has coefficients
```math
 C_{xy,uv}=(A_2)_{xy}(A_2)_{uv}A_{xu}A_{xv}A_{yu}A_{yv}.
```
This is the masked [cylindric relation](https://arxiv.org/pdf/1103.0262#page=4).
On symmetric distance-two arrays $T=C/2$ exchanges the two diagonals.
The extension by zero of the negative projection is
$P_-=(C^2-2C)/8$. These formulas include both orientations of a pair.

## Equality with the pair centralizer

**Bridge theorem.** For the Hamming scheme
$`\mathcal A=\mathop{\mathrm{span}}\nolimits_{\mathbb C}\{A_0,\ldots,A_n\}`$,
```math
 \boxed{\widehat{\mathcal A}^{(2)}
 =\mathop{\mathrm{End}}\nolimits_{S_q^n\rtimes S_n}(\mathbb C^{\Omega^2}).}
```
This proves that the algebra used in step 1 is exactly the cellular
2-extension of the scheme recovered in steps 2 and 3. For background
see [Smith, Section 2.3](https://arxiv.org/pdf/1103.0262#page=4) and
[Godsil, Sections 31.4–31.5](https://www.math.uwaterloo.ca/~cgodsil/quagmire/algebras/working/coherent.pdf#page=9).
The binary pair centralizer is studied by
[Gijswijt, Mittelmann and Schrijver](https://arxiv.org/pdf/1005.4959#page=4).

*Proof.* Every generator of the 2-extension is invariant, so it remains
to recover the four-word orbits. For words $x_1,\ldots,x_4$, write
$m(x,z)=n-d(x,z)$ and form
```math
 F(t_1,\ldots,t_4)=
 \sum_{z\in\Omega}\prod_{i=1}^4 t_i^{m(x_i,z)} .
```
Each coefficient is an entry of a matrix in the 2-extension. For
specified distances $a,b,c,d$ take
$(A_a\otimes A_b)P_\Delta(A_c\otimes A_d)$, where $P_\Delta$ is the
diagonal mask in the pair space. Its entry from $(x_1,x_2)$ to
$(x_3,x_4)$ counts exactly the possible intermediate $(z,z)$.

In one coordinate the four symbols define a partition $\pi$ of
$`\{1,2,3,4\}`$ by equality. If this partition occurs $n_\pi$ times,
independence of coordinates gives
```math
 F=\prod_{\pi}
 \left(q-|\pi|+\sum_{B\in\pi}\prod_{i\in B}t_i\right)^{n_\pi}.
```
Each factor in parentheses is irreducible over $\mathbb Q$. In any
factorization of this multiaffine polynomial the variable sets must
be disjoint. Two variables from different blocks cannot lie in
different factors, since their product would occur in a monomial.
If there are at least two blocks this puts all variables together.
For a single block the polynomial is a nonzero constant plus a
squarefree monomial, and a split would produce a proper nonconstant
submonomial. Distinct partitions give nonassociate factors.

Unique factorization recovers every $n_\pi$. These numbers classify
the orbit, since one can reorder coordinates of each type and then
match the symbols by independent permutations. The coefficient matrices
therefore separate the finitely many orbits. Entrywise interpolation
using the all-ones matrix recovers their indicators. This proves
the reverse inclusion. In particular the dimension is
$\binom{n+b_q-1}{b_q-1}$ with $b_2=8$, $b_3=14$, $b_q=15$ for $q\ge4$,
by counting partitions into at most $q$ blocks.

## Antipodal folding

**1. Take a quotient in the algebra.** On binary words let $U=A_n$
take each word to its complement. It is an involution. Averaging
by $E=(I+U)/2$ selects functions constant on antipodal pairs.
On the pair space use $E\otimes E$. Identify each quotient vertex
with its normalized orbit indicator. The compressed vertex operator
is the restriction of $A$ to this subspace.

**2. Check simplicity and distances.** Equivalently the points are
$\mathbb F_2^n/\langle\mathbf1\rangle$ and the steps are the images
$s_i$ of the unit vectors. For $n\ge5$ these steps are distinct and
nonzero, so each row of the compression has $n$ ones and no loops.
Distance is $\min(h,n-h)$ for representative distance $h$. A
two-step sum of distinct steps determines its two indices, since the
only nonempty dependence uses all $n$ steps. It has exactly two
intermediate neighbours and their difference is that same two-step
sum. This proves unique square exchange at distance two. The restriction
$n\ge5$ is needed here. In the folded 4-cube complementary pairs
give the same difference.

**3. Specialize to five.** The $1+5+\binom52=16$ distinct sums of
weight at most two exhaust the quotient. A step is never a sum of
two steps. It follows that
```math
 A_F^2=5I+2(J-I-A_F),
```
which proves the existence of the diamond-free graph with parameters
$(16,5,0,2)$. This is the degree-five member of the complementary
pair sometimes called the Clebsch graph.

**4. Identify the quotient pair algebra.** The group
$\bar G=(\mathbb F_2^n/\langle\mathbf1\rangle)\rtimes S_n$
acts on the quotient words. Compression of the full binary pair
centralizer by $E\otimes E$ is its pair centralizer, since a commuting
operator on the invariant summand extends by zero on the invariant
orthogonal complement. All folded distance matrices are invariant.
Their 2-extension is therefore contained in this compressed centralizer.

For **odd** $n$ including five, equality follows directly. Translate
the first of four classes to zero. Represent each of the other three by
its unique subset $B_i$ of size at most $(n-1)/2$. For the neighbour
$s_j$ of zero the distance to class $i$ is $|B_i|-1$ precisely when
$j\in B_i$. This remains true at the maximum radius. As above, the
2-extension counts intermediate $(z,z)$ at any four specified
distances. Taking the first distance one gives the counts of the
eight possible membership patterns of $j$ in the three sets. These
classify the orbit under $S_n$. Entrywise interpolation finishes the
proof.

### Even folds and the middle distance

For **even** $n\ge6$ the same equality holds. The only ambiguity in
choosing a shortest representative is at distance $n/2$. Here is an
orbit reconstruction that accounts for that ambiguity.

Represent the four classes by sign words $`x_i\in\{\pm1\}^n`$. Put
```math
 g_{ij}=\sum_a x_i(a)x_j(a),\qquad
 t=\sum_a x_1(a)x_2(a)x_3(a)x_4(a).
```
The six $g_{ij}$ and $t$ determine the four-word orbit up to changing
the four representative signs. Indeed for any sign column $v$ the
number of columns equal to $v$ or $-v$ is
```math
 \frac18\left(n+\sum_{i<j}g_{ij}v_iv_j+t v_1v_2v_3v_4\right).
```
This is the expansion of the indicator of the two opposite columns.
Coordinates can be permuted and individually complemented.

We explain how the cellular relations recover these data. All six
$|g_{ij}|=n-2d(x_i,x_j)$ are available. Counts of intermediate words
at prescribed distances to a triple are available for any three
positions by leaving the fourth distance unrestricted. Thus indicators
of properties recovered from those counts are in the algebra by
entrywise interpolation. In addition, the distribution of such
indicators after changing one word by a step is available by left or
right multiplication by $A_F\otimes I$ or $I\otimes A_F$. Products of
indicators before this multiplication impose simultaneous tests.
There is an identical operation using the distance-two matrix.

Join indices $i,j$ when $g_{ij}\ne0$. At an index 1 orient its
neighbours $j$ so that $g_{1j}>0$. If $z$ is obtained by flipping bit
$a$ of $x_1$, its folded distance to $x_j$ determines
$s_j(a)=x_1(a)x_j(a)$, since $|g_{1j}-2s_j(a)|$ takes distinct values.
For two such neighbours $j,k$, summing $s_j(a)s_k(a)$ recovers
$g_{jk}$ in this orientation. In particular every nonzero triangle
product has known sign. If some index is joined to all others then
the three bit signs are all observed jointly, and their product sums
to $t$.

Suppose first there is an isolated index, say 1. The triangle data
determine the signs on the other three vertices up to reversal of
representatives, by orienting a spanning forest positively. The sign
of $t$ can be freely reversed at index 1. To obtain $t^2$, flip two bits
$a,b$ of $x_1$. Since $g_{1j}=0$, the resulting absolute inner product
is $2|s_j(a)+s_j(b)|$. Thus one recovers each $s_j(a)s_j(b)$.
Their product summed over the distinct unordered bit pairs is
$(t^2-n)/2$. There is one distance-two neighbour for each such pair
because $n\ge6$.

Otherwise, with no isolated or dominating index, the graph of nonzero
entries is a path on four vertices, two disjoint edges, or a four-cycle.
In the first two cases label a leaf 1 with neighbour 2 and the
opposite edge $34$. Orient $g_{12},g_{34}$ positively, and any
remaining tree edge positively. For each single flip at 1 the
observable triangle product on $z,3,4$ has sign $s_3(a)s_4(a)$,
since $g_{13}=g_{14}=0$. Multiplying by the observed $s_2(a)$
and summing recovers $t$.

In the four-cycle $12341$, orient $g_{12},g_{14},g_{23}$ positively.
Both $s_2(a)$ and $s_4(a)$ are observed. There is a flip for which
both new inner products with 2 and 4 are nonzero. The only exclusions
come from an initial inner product 2 and a corresponding bit sign $+1$.
Even if both are 2, the number of positions with both bit signs $-1$
is $(n-4)/4>0$ since $g_{24}=0$. For such a flip the two nonzero
triangle products on $z,2,3$ and $z,3,4$ determine the sign of
$g_{34}$ upon multiplication. For every flip with at least one of
the two products nonzero the corresponding product now determines
$s_3(a)$, since the inner product with 3 is $-2s_3(a)$. On any
unresolved flips $s_2(a)s_4(a)=1$ and the missing sum of $s_3(a)$
is determined by $\sum_a s_3(a)=0$. This recovers $t$ in all cases.

Consequently the folded 2-extension separates all four-word orbits.
Entrywise interpolation gives the full centralizer of $\bar G$ for
every $n\ge5$. In particular it is exactly the compression of the
ordinary cube's 2-extension on functions constant on both antipodal
fibres. This statement concerns the generated algebras. Individual
operators such as distance-two masks need not preserve that subspace
before compression.

There is a closed dimension formula. The eight column types up to
complement form the group $\mathbb F_2^4/\langle\mathbf1\rangle$.
Changing the four word representatives acts by translation on this
group, so a four-word orbit in the folded cube is an orbit of a
multiset of $n$ column types. A nonidentity translation has four
two-cycles. Averaging the fixed multiset counts gives
```math
 \dim\widehat{\mathcal A(F_n)}^{(2)}
 =\frac18\left(\binom{n+7}{7}
       +7[2\mid n]\binom{\lfloor n/2\rfloor+3}{3}\right).
```
At $n=5,6,7$ the dimensions are $99,232,429$ respectively. At five
there are 99 basis relations on the $16^2$ ordered pairs. This number
is a dimension, with no identification of these relations as the
vertices of a Conway graph.

See also [Hou et al.](https://arxiv.org/abs/1801.06971) for folded
cube distance schemes and the distinct, one-base-point Terwilliger
algebra.

### Why the two counts give 99

[Conway's Problem 2](https://oeis.org/A248380/a248380.pdf#page=1)
asks for existence. The parameters already occur in
[Berlekamp, van Lint and Seidel, Table 1](https://pure.tue.nl/ws/files/2157517/593575.pdf#page=4).
Fix a vertex in a graph satisfying the triangle and quadrilateral
conditions. If it lies on $t$ triangles, its neighbours form $t$
disjoint edges. Two neighbours from distinct edges have exactly one
further common neighbour. This vertex lies outside the neighbourhood
and determines the pair uniquely. Every nonneighbour arises this way.
Thus the order is

$$
 N(t)=1+2t+4\binom t2=1+2t^2.
$$

There is a specific comparison one can make with the folded 5-cube.
Keep five columns and let their types range over a binary vector
space $V$ of size $q\ge2$. For the four word positions above,
$V=\mathbb F_2^4/\langle\mathbf1\rangle$ and $q=8$. Every multiset of
size five has a unique translate of sum zero, since translating by
$v$ adds $5v=v$ to its sum. The number of labels is therefore

$$
 L(q)=\binom{q+4}{5}/q.
$$

Take the all-zero multiset as root. For each nonzero $a$, exactly
two other normalized multisets are supported on $`\{0,a\}`$. They
contain two or four copies of $a$. Taking these two as the other
vertices of a triangle suggests $t=q-1$. This is an extra choice.
Under that choice,

$$
 120\bigl(L(q)-N(q-1)\bigr)
  =(q-1)(q-2)(q-8)(q+21).
$$

The counts agree only at $q=2$ and $q=8$, giving orders 3 and 99.
The first gives a triangle.

### The seven Fano lines

At $q=8$, regard the seven nonzero types as the points of the Fano
plane. Its lines are triples $`\{a,b,a+b\}`$ for distinct nonzero $a,b$.
The 84 labels left after choosing the root and its 14 neighbours
have a canonical partition into seven sets of size 12.

To see this, take the set of types of odd multiplicity. Its sum
is zero. For each Fano line $L$ the following labels belong to it.

* **Three.** If the odd set is a singleton, it is $`\{0\}`$. After
  removing the root and its neighbours the multiset consists of zero
  and two doubled distinct nonzero types. Assign it to the line
  through those types. There are three choices of the pair on $L$.
* **Eight.** If the odd set has size three, it is a line $L$.
  Add two copies of any one of the eight types to $L$.
* **One.** If the odd set has size five, its complement in $V$ is a
  line $L$, since the sum of all eight types is zero. Each type in
  the complement of $L$ occurs once.

On the graph side, label the seven triangles through the root by
the same points. A line gives three pairs of triangles and each
pair gives four choices of neighbours, hence 12 opposite vertices.
This second partition depends on the labelling. A bijection within
each block still has to specify the two common neighbours of every
nonneighbour of the root.

Even that bijection cannot commute with a nonidentity linear
involution of the types. Such an involution fixes three nonzero
types and swaps two pairs. Its action on the proposed neighbourhood
fixes six vertices pointwise, since multiplicities are preserved.
Among the opposite vertices, 12 come from two fixed triangles.
Each exchanged pair of triangles contributes two more fixed vertices,
by taking neighbours of equal multiplicity. The resulting total is
$1+6+12+4=23$, whereas the label action fixes 27 as calculated below.

### Symmetry of the 99 labels

On paper, any Conway adjacency on these labels has trivial stabilizer
in $\mathrm{GL}(3,2)$ acting on the column types. This restriction
does not require the preceding choice of root or triangles.

Indeed, an involution $g$ of the three-dimensional binary space fixes
four types and interchanges two pairs. The nonzero map $g-I$ squares
to zero, so it has rank one. An invariant multiset uses zero, one
or two pairs counted with multiplicity. Before normalizing, the count is

$$
 \binom83+2\binom63+3\binom43=108.
$$

Its sum is fixed by $g$. Translation by fixed types permutes the four
possible sums transitively, so exactly 27 normalized labels are fixed.

Suppose a graph automorphism fixes exactly 27 vertices. At a fixed
vertex the fixed neighbours come in pairs, since a fixed edge has
a unique third vertex. If there are $s$ such pairs, their opposite
vertices are fixed as well. Hence $1+2s^2\le27$, so $s\le3$.
At least $27(14-6)=216$ edges leave the fixed set. Every moved
vertex shares all its fixed neighbours with its distinct image,
giving at most $2(99-27)=144$ such edges. This is impossible.

The action on labels is faithful, as seen on the multisets with
three zeros and two copies of $a$. By
[`card_aut_dvd_two`](../lean/Conway99/GroupTwo.lean#L13), a nontrivial
stabilizer would therefore have order two, already excluded above.
In particular, simultaneous reversal of the two ordered pairs is
forbidden. It acts by the coordinate permutation $(12)(34)$ on
the quotient space. The reversal obstruction alone uses only the
counting argument. An adjacency that breaks these symmetries remains
undecided.

### Adjacency from multiplication

Let $W$ be the even words in $\mathbb F_2^5$ and $P=W^2$. Every
antipodal pair has one even word. The quotient map in these
coordinates is $x\mapsto x+(\sum_i x_i)\mathbf1$. A step in direction
$i$ adds $\mathbf1+e_i$.

For $p=(x,y)$ and $q=(u,v)$ in $P$, take the unordered five columns

$$
 c(p,q)=\{\!\{(y_i-x_i,u_i-x_i,v_i-x_i):1\le i\le5\}\!\}.
$$

Their sum is zero. Translation sets $x=0$ and permutation of the
five coordinates forgets the order. Consequently two quadruples
have the same colour precisely when they are in the same orbit.
For the set $L$ of such colours, adding $t$ to each column gives
a bijection from $L\times\mathbb F_2^3$ onto all five-element
multisets of column types. The sum recovers $5t=t$. Hence
$8|L|=\binom{12}{5}=792$.

[FoldedTable](../lean/Conway99/FoldedTable.lean) constructs the
rational table from these multisets. The identification of the
orbital algebra with the generated cellular 2-extension uses the
[odd folding argument](#antipodal-folding) on paper. Write
$B_i(p,q)=[c(p,q)=i]$. Products are determined by
$B_i B_j=\sum_l p_{ij}^l B_l$. An adjacency on the labels would be
an operator on the coefficient vectors in $\mathbb Q^L$.
Its all-ones matrix $J_L$ has size 99. The matrix
$J_P=\sum_i B_i$ has size 256.

**A single answer determined by the table.**
A relabelling of $L$ preserving every structure constant must
preserve any uniquely specified labelled graph obtained equivariantly
from those constants. Let $S$ exchange the two entries of a point in
$P$. Both $S$ and the test $[p_1=q_1]$ belong to the algebra.
Conjugation by $S$ permutes the basis and preserves multiplication.
For $x\ne y$, it changes the colour of $((x,x),(x,y))$ by the
first-coordinate test. It fixes the two distinct colours of
$((x,x),(x,x))$ and $((x,x),(y,y))$. This would give an involution
fixing at least two graph vertices. The
[involution theorem](../lean/Conway99/Involutions.lean#L814) requires
exactly one. This argument needs no count of the fixed multisets.

**Arbitrary multipliers.**
Allow arbitrary rational linear combinations and compositions of
the identity, $X\mapsto UX$, $X\mapsto XV$ and $X\mapsto X^\top$
for any elements $U,V$ of the algebra $\mathcal C$. They preserve

$$
 K=\{X\in\mathcal C:J_P U X V J_P=0
                   \text{ for all } U,V\in\mathcal C\}.
$$

Write $D$ for the identity relation on the diagonal
$`\Delta=\{(x,x):x\in W\}`$ and $E$ for folded-cube adjacency there.
Both are single basis relations. Every $VJ_P$ has identical rows on
$\Delta$ by transitivity. Thus $Z=E-5D$ satisfies $ZVJ_P=0$ for all
$V$. Its coefficient sum is $1-5=-4$, so under the basis
identification $J_L Z=-4J_P\notin K$. A Conway adjacency would obey

$$
 A^2+A-12I_L=2J_L.
$$

The left side would preserve $K$. Evaluating at $Z$ gives the
contradiction. The multipliers may distinguish the two coordinates
and single out arbitrary relations. On paper the same argument works
over $\mathbb C$.

**What changes with individual Schur masks.**
Let $H_i(X)=B_i\circ X$ and let $w_j$ be the size of relation $j$.
For $X=\sum_j x_j B_j$ one has

$$
 w_j^{-1}H_i\bigl(J_P H_j(X) J_P\bigr)=x_j B_i.
$$

These are all matrix units. With independently chosen masks and
coefficients one can therefore encode any rational matrix on $L$.
The coefficients in this formula already specify all entries of the
desired matrix. The unresolved choice is a non-invariant adjacency
satisfying the graph equations. A rule producing a set of possible
graphs can permute that set under reversal.

[PairTable](../lean/Conway99/PairTable.lean) gives the general
obstructions and the matrix units. See the [verification record](../PROOF.md#verification).

### Binary rank on the 99 relations

The normalized multisets above are precisely the column-permutation
orbits of binary $3\times5$ matrices $X$ with $X\mathbf1=0$. Each
row lies in the four-dimensional even-weight space. Choosing a basis
there identifies the ambient space with the $3\times4$ matrices.
The [bilinear forms graph](https://arxiv.org/abs/1511.09435) joins
matrices whose difference has rank one. On the labels use

$$
 d([X],[Y])=\min_{\pi\in S_5}\mathop{\mathrm{rank}}(X-Y\pi).
$$

Here $\pi$ permutes the five columns. This metric is an extra structure
on the basis relations. Multiplication in the cellular algebra does
not specify this adjacency. Distance to the zero matrix is rank.

The rank counts in increasing order are **1, 14, 49, 35**. The first
two follow from the zero label and the two possible nonzero even
multiplicities for each direction. For a fixed binary plane, the number
of labels contained in it is $\binom85/4=14$. Removing the zero label
and six rank-one labels leaves seven spanning that plane. There are
seven planes, leaving $99-1-14-49=35$ labels of rank three.

Thus the 14 neighbours in the proposed model are intrinsically the
rank-one labels. Each Fano block of 12 splits as **seven of rank two
and five of rank three**. The five are the line with two copies of
an outside nonzero type added, or the complement of the line.

### Realizing the squares at one root

Use the zero label as root and the rank-one labels as its neighbours.
We measure only the 189 edges incident to the root or its neighbours
in the [rooted subgraph of Natal and Al-saadi](https://arxiv.org/pdf/2610.16266#page=2).
The following minimum is over assignments for this subgraph alone.

**The minimum number of prescribed edges of distance greater than
one is 70.** This remains true when every outer label
must use a pair of directions in its own Fano line. Indeed, each of
the 35 rank-three labels needs two rank-one neighbours. A single
rank-one change cannot connect them.

Here is an assignment attaining the minimum, using only distances
one and two. Write $a_i$ for the label with $i$ copies of $a$ and
$5-i$ zeros. For each Fano line choose an ordering $a,b,c$, with
$c=a+b$. Write $`L=\{a,b,c\}`$, $`D_{uv}=\{0,u,u,v,v\}`$ and
$`T_p=L\sqcup\{p,p\}`$, using multiset union. Assign the following
two neighbours to each label.

| Label | Neighbours |
|---|---|
| $T_a,T_b,T_c$ | The two other directions, both with multiplicity four |
| $T_0$ | $a_2,b_2$ |
| $V\setminus L$ | $b_2,c_2$ |
| $D_{ca}$ | $c_2,a_2$ |
| $D_{ab}$ | $a_4,c_2$ |
| $D_{bc}$ | $a_2,c_4$ |
| $T_p$ for the four $`p\notin L\cup\{0\}`$ | In any bijection with the four mixed multiplicities on $ab,bc$ |

This uses every pair from distinct directions on the line exactly
once. To check the distances for rank two, expand the columns in
the indicated pair of directions. The two coefficient rows have
exactly the indicated weights. Subtracting either term leaves rank
one. The edges of each root triangle have distance one as well.

For a rank-three matrix $X$, a direction $u$ and a linear functional
$f$ with $f(u)=1$, subtracting $u(fX)$ leaves rank two, since
$I-uf$ projects onto $\ker f$. For $T_p$ with $p$ outside the
plane, a functional nonzero on $u\in L$ takes value one twice
on $L$. Prescribing $f(p)$ gives total weight two or four as needed.
On $V\setminus L$ such a functional takes value one twice. This
verifies all 70 longer edges.

The equality counts required edges only. The distance-one graph
also has forbidden edges, for instance between distinct directions
of the same multiplicity. There is no rule here for the 504 edges
among the 84 outer labels. Every hypothetical graph could be
relabelled to use this assignment at one root.

### Two sets of 99 ternary vectors

The [root coordinates](archive/structural_notes.md#6-hamming-spheres-lattices-and-integral-counts)
give the ternary Hamming ball $B$ of radius two in seven coordinates.
Use $e_a$ for $a_2$, $-e_a$ for $a_4$, and the sum of the two parent
vectors for an outer vertex. These coordinates specify the 189 required
edges. Adjacency of two outer vertices remains unspecified.

The folded cube has its own map to the same space. For normalized
multiplicities $m_a$, put $z_a=-m_a$ modulo three for $a\ne0$.
Write $S$ for the image. Let $\mathbf1_L$ denote the indicator of a
Fano line and let $L^c$ denote its complement **among the seven
nonzero types**. The formula gives

| Labels | Ternary vectors | Count |
|---|---|---:|
| Zero and rank one | $0,\ \pm e_a$ | 15 |
| $D_{ab}$ | $e_a+e_b$ | 21 |
| $T_c$ for $`L=\{a,b,c\}`$ | $-e_a-e_b$ | 21 |
| $T_0$ | $-\mathbf1_L$ | 7 |
| $T_p$ for $p\in L^c$ | $-\mathbf1_L+e_p$ | 28 |
| $V\setminus L$ | $-\mathbf1_{L^c}$ | 7 |

These vectors are distinct. Hence $|S\cap B|=57$. The missing 42
vectors are precisely $e_a-e_b$ with $a\ne b$. For each line its six
missing vectors correspond to the six ordered pairs on that line.
The six excess vectors on the same line have weights three or four.

**No affine automorphism of the ternary space carries $`S`$ onto $`B`$.**
The ball has no nonzero translation period. Such a period would belong
to the ball, and adding a weight-two vector on disjoint coordinates
would leave the ball. Since two central reflections compose to a
translation, the ball has a unique centre of symmetry. If $S$ were
affinely equivalent to it, its unique centre would be fixed by all
linear permutations of the binary types. Transitivity makes this
centre a constant vector. Reflection of zero would have weight seven
unless the centre were zero. But $-\mathbf1_L$ belongs to $S$ and
$\mathbf1_L$ does not.

**Compatibility with binary rank.** Keep the root and all 14
neighbour labels fixed. Keep the two parents of each outer label
in its Fano line. Among assignments with 119 edges of distance one
and 70 of distance two, at most **43** of the 57 common ternary
vectors can keep their coordinates. The table of neighbours above
attains 43.

Indeed, all rank-two labels must then use two edges of distance one.
For $T_0$ any such parent has weight two, since every nonzero vector
in the row space of $T_0$ has weight two. For $V\setminus L$ both
parents must also have weight two. To see the necessity in both cases,
if subtracting a rank-one matrix $uw$ lowers the rank of $X$, its
row $w$ must lie in the row space of $X$. Write $w=fX$. Then $f(u)=1$,
since otherwise $I-uf$ is invertible. For $X=V\setminus L$ and
$u\in L$, this forces weight two as above. Thus $T_0$ and $V\setminus L$
take two of the three positions $e_a+e_b$ on each line. Only one
positive pair and the three negative pairs can stay fixed per line.
This gives $15+7(1+3)=43$.

Conversely, keeping all 57 common vectors fixed and matching the six
remaining labels to the six mixed pairs on each line gives exactly
112 edges of distance one, 70 of distance two and seven of distance
three. Each $T_0$ now has one weight-four parent at distance two,
since both matrices take values in the same binary plane. Each
$V\setminus L$ has a weight-four parent at distance three.
These comparisons concern only the specified rooted incidences.

### Neighbour sums on the seven blocks

Fix **any** graph with parameters $(99,14,1,2)$, any root and any
labelling of its seven triangles by the Fano points. Use the resulting
seven blocks of 12 outer vertices. Let $H$ be the $84\times7$ matrix
of block indicators and $C$ the adjacency matrix on the outer vertices.
Then over both $\mathbb F_3$ and $\mathbb Q$,

$$
 \mathop{\mathrm{rank}}[\,H\ \ CH\,]=13.
$$

Equivalently, if a function on the outer vertices is constant on
each block and its outer neighbour sums are also constant on each
block, the function is constant everywhere. This excludes every
nontrivial equitable partition obtained by merging these blocks.
The statement requires no automorphisms or rank assumptions.

**Paper derivation.** Let $D$ be the $14\times84$ incidence matrix
from neighbours to outer vertices and $T$ the perfect matching on
the neighbours. Let $F$ be the point by line incidence matrix of the
Fano plane, with each point row repeated twice. Then

$$
 DH=4F,\qquad TF=F,\qquad F^tF=4I+2J.
$$

Each signed neighbour has four children in every incident line.
The integral block identities underlying
[`nonNeighbor_sq` and `link_mul_nonNeighbor`](../lean/Conway99/SecondNeighborhood.lean#L119)
are

$$
 C^2+C=12I+2J-D^tD,\qquad DC=2J-D-TD.
$$

Work modulo three. Set $R=(C-I)H$. The second identity gives
$DR=0$. By the first and $H^tH=12I$,

$$
 R^tR=H^t(C^2+C+I)H=-16F^tF=2I+J.
$$

This Gram matrix has kernel precisely the constants. Moreover
$R\mathbf1=0$ modulo three since $C$ has row sum 12. Thus $R$ has
rank six and its image is nondegenerate. On the other hand
$\mathop{\mathrm{im}}H\cap\ker D$ consists of constants because
$F^tF$ has rank six and $F\mathbf1=0$ modulo three. The constant
vector is orthogonal to $\mathop{\mathrm{im}}R$ by $R^t\mathbf1=0$.
Nondegeneracy excludes it from $\mathop{\mathrm{im}}R$.
Therefore the images of $R$ and $H$ intersect trivially.

This gives rank $7+6$ modulo three and hence at least 13 over the
rationals. The relation $CH\mathbf1=12H\mathbf1$ gives the opposite
bound. The rank calculation concerns the outer adjacency matrix,
independently of the ternary exchange operator on the folded cube.

## Which exchanges are outside the Jaeger algebra?

The comparison is over $\mathbb C$ on symmetric distance-two arrays.
The generators are left and right adjacency multiplication and the
distance masks. Indeed all distance matrices are polynomials in
adjacency by the distance recurrence, including in the folded cube
where the counts depend only on the folded distance. Hence testing
these generators tests the whole Jaeger algebra of the distance scheme.

| Graph | An element agrees with $T$ on those arrays |
| --- | --- |
| $H(n,q)$, $q\ge4$, $n\ge2$ | No |
| $H(n,3)$, $n\ge2$ | Yes |
| $Q_2,Q_3$ | Yes |
| $Q_n$, $n\ge4$ | No |
| $F_n$, $n\ge5$ | No |

For $n=1$ the ordinary Hamming graph has no distance-two pairs.

### A common witness construction

It suffices to find two nonzero symmetric distance-two arrays
$X_+,X_-$ in a small set of coordinates with opposite exchange signs
and identical left and right adjacency eigenvalues. On additional
coordinates use the two spaces of arrays $X_\pm\otimes Y$ where $Y$
is arbitrary. Both endpoint moves act on $Y$ by the same shifted
endpoint moves, by the Cartesian sum formula for adjacency. Masking
to distance $h$ masks $Y$ to distance $h-2$. Therefore every Jaeger
word and every linear combination induces the same map on $Y$ in both
copies. Taking $Y=I$ would require opposite answers for the identity
array. This is impossible.

For $q\ge4$ use the first two coordinates. Set $a=e_1-e_2$,
$b=e_3-e_4$, $U_\pm=ab^t\pm ba^t$ and
$X_\pm=U_\pm\otimes U_\pm$. The row and column sums of each factor
vanish. Both arrays have left and right eigenvalue $-2$ and are
symmetric. The disjoint supports of $a,b$ give the required zero
entries. Exchanging a rectangle diagonal transposes the second factor
and hence acts by the indicated sign. This proves separation for
every $H(2,q)$ in the [fixed-space table](graph_families.md#checks-on-the-constructions),
including $H(2,6)$ where the ternary fixed dimension vanishes.

For binary words use four coordinates. Write
$v_{ij}(x)=(-1)^{x_i+x_j}$, $B_{ij}=v_{ij}v_{ij}^t$ and
```math
 X_+= B_{12}+B_{34}-B_{13}-B_{24},\qquad
 (X_-)_{xy}=(-1)^{x_1+x_2+x_3+x_4}(X_+)_{xy}.
```
The first array depends on $x+y$ and vanishes at weights zero and one.
It is invariant under complementing either word, so it also vanishes
at weights three and four. It is nonzero at difference $e_1+e_2$.
Multiplication by the parity sign replaces a weight-two character by
its complement, also of weight two. Both arrays therefore have
eigenvalue zero at either endpoint on $Q_4$. The second is symmetric
because the two endpoints have equal parity. Changing the diagonal
translates both endpoints by a single bit, giving opposite signs.

For $F_n$ use the same four coordinates and let $Y$ be invariant
under complementing either of its words separately. The tensors then
descend to the quotient. A folded mask to distance $h$ keeps precisely
the distances $j$ in the last $n-4$ bits with
$2+\min(j,n-4-j)=h$. These masks and the endpoint moves preserve the
allowed $Y$ and act identically on the two copies. Use $Y=I+U$ with
$U$ complementation on the remaining bits. The two descended tensors
are supported on folded distance two. Choosing representatives whose
last bits agree shows that exchange still acts by opposite signs.
This proves separation also at $n=5$.

### Why three symbols are different

Here is an explicit Jaeger expression. On a single coordinate pair
let $E=(J_3/3)\otimes I$, $F=I\otimes(J_3/3)$ and let $Z$ be the
equal-symbol mask. Let $S$ swap the two symbols. Write $Z_{ab}$ for
the joint component of $Z$ of eigenvalues $a,b$ for the commuting
maps $[E,\cdot],[F,\cdot]$. The labels $+,0,-$ mean $1,0,-1$.
These components are obtained by applying the interpolation polynomials
$p_0(t)=1-t^2$ and $p_\pm(t)=(t^2\pm t)/2$ in the respective maps.
Then
```math
 S=-I-E-F+6Z_{00}+3(Z_{+-}+Z_{-+})+9[Z_{++},Z_{--}].
```
To verify it let $P=J_3/3$, $Q=I-P$ and $H_{11}=P\otimes P$,
$H_{10}=P\otimes Q$, $H_{01}=Q\otimes P$, $H_{00}=Q\otimes Q$.
The components of $Z$ are the blocks $H_{ij}ZH_{kl}$ grouped by
$(i-k,j-l)$. On $H_{11}$ the diagonal block of $Z$ is $1/3$ and
the commutator is $2/9$. On $H_{10},H_{01}$ the diagonal blocks are
$1/3$ and the cross blocks are $S/3$. For the last block put
$w=\sum_i Qe_i\otimes Qe_i$. The three projected diagonal vectors
$Qe_i\otimes Qe_i$ have Gram matrix $(3I+J)/9$. Thus the last
diagonal block of $Z$ is $2/3$ on $w$, $1/3$ on the other symmetric
directions and zero on the skew line. The commutator on this block
is $-2/9$ on $w$ and zero otherwise. Substitution gives $S$ on each
block.

For $n$ coordinates sum every local operator over the sites. The sums
of $E,F$ are the two endpoint moves plus $nI$, divided by three.
The sum of $Z$ is the diagonal operator $n-h$ on pairs at distance
$h$. Sums preserve all the displayed commutators because different
sites commute. Thus the sum of the $S$ belongs to the Jaeger algebra.
On symmetric distance-two arrays this sum is $(n-2)I+2T$.
This proves recovery for all ternary Hamming graphs. It uses division
by three and asserts nothing about recovery in characteristic three.

### Binary dimensions two and three

Use the binary character description below over the rationals. Let
$B$ and $C$ be the distance-two compressions of $D^2$ and
$(L_A+R_A)^2$ respectively, where $L_A,R_A$ are the two endpoint
moves. In a character with $k$ active indices the plus coordinates
are pairs of inactive indices, the minus coordinates pairs of active
indices. When $n\le3$ they never coexist. On the plus coordinates
$B=4kI$. If $k=1$ and a plus pair exists then $C=8I$.
On the minus coordinates $C=4(n-k)I$ and $B$ is invertible. It is
$8I$ for $k=2$ and $12I+8A(K_3)$ for $k=3$.
Consequently $B(C-8I)$ vanishes exactly on the plus coordinates
and is invertible on the minus coordinates. Polynomial interpolation
on its eigenvalues gives exchange. No assertion here requires a
characteristic-three interpolation.

## The mechanism in every binary dimension

Take $H=\mathbb F_2^n/C$ for a binary linear code $C$ of minimum
nonzero weight at least five, allowing $C=0$. Join classes whose
difference is one of the coordinate steps $s_i$. The weight condition
ensures that differences of weight at most two are represented
uniquely. Thus there are $|H|\binom n2/4$ squares and a sign projection
$P_-$ on the distance-two relation. The ordinary cube takes $C=0$.
The folded cube takes the repetition code $`\{0,\mathbf1\}`$.

Put $D(X)=AX-XA$, $K_c(X)=AX+XA+cX$ and
$R=P_-D^4P_-$. For diameter greater than two we use $c=2$ only as
the continuation of the folded 5-cube equation. Such a graph has
more than two restricted eigenvalues.

### Translation components

For $p\in C^\perp$, put $\chi_p(x)=(-1)^{p\cdot x}$. These characters
form a basis over $\mathbb F_3$, since their pairwise dot products
are zero and their squared lengths are $|H|$, a unit. The same
decomposition works over $\mathbb Q$. In component $p$ write
```math
 X_{xy}=\chi_p(x) f(x+y),\qquad S=\mathop{\mathrm{supp}}p,\quad k=|S|.
```
Every difference $x+y$ gives an independent character expansion in
$x$. Translating both ends by $s_i$ for a difference $s_i+s_j$
changes to the other diagonal. The sign rule requires $i,j\in S$.
Conversely this condition ensures symmetry and the sign rule.
Thus $P_-$ simply retains the $\binom k2$ pair coordinates in $S$.
The plus sign on symmetric arrays retains pairs outside $S$.

Writing $\tau_i f(t)=f(t+s_i)$ gives
```math
 D=-2\sum_{i\in S}\tau_i,\qquad K_c=cI+2\sum_{i\notin S}\tau_i.
```
The translations commute and square to identity. In characteristic
three this gives $D^3=D$, so the compressed operator is
```math
 R=P_-\left(4kI+8\sum_{\{i,j\}\subset S}\tau_i\tau_j\right)P_- .
```

### Two distinct effects of short relations

Let $B_k$ be the unsigned point by pair incidence matrix on $S$.
Without a code relation the sum of double shifts between pairs is
the adjacency of the line graph of $K_k$, namely $B_k^t B_k-2I$.
The only additional contributions come from words of weight **six**
supported in $S$. Each adds a matrix joining every pair in its support
to every disjoint pair there. In fact the symmetric difference of
the input pair, the two shifts and the output pair has even weight
at most six. For a nonzero word of the code, all six indices must be
distinct. Conversely the two unused indices of such a word supply the
unique shift for the specified input and output.

In contrast the compression of $K_c-cI$ only sees relations of
weight **five**, with four active indices and one inactive index.
The identical argument now uses two pairs and one shift. The full
equation $K_cX=0$ also requires vanishing outside the retained
coordinates. These two types of relations explain why folding at five
and folding at six give different phenomena.

### Fixed dimensions

If there is no such weight-six relation, on the retained pairs
```math
 R-I=(k+1)I-B_k^tB_k,\qquad B_kB_k^t=(k+1)I+J
 \quad\text{over }\mathbb F_3 .
```
For $k\ge3$ the transpose is injective, since $b_i+b_j=0$ on all
pairs forces $b=0$ in odd characteristic. When $k+1\ne0$, every fixed
vector is $B_k^tb$ with $\sum b_i=0$, and conversely. When $k+1=0$,
the fixed vectors form $\ker B_k$. For $k=2$ the only coordinate has
eigenvalue $8\equiv2$ for $R$.

Define
```math
 f(k)=
 \begin{cases}
 0&k<3,\\
 k(k-3)/2&k\ge3,\ k\equiv2\pmod3,\\
 k-1&\text{otherwise}.
 \end{cases}
```
Consequently, for the identity operator $I$ on arrays,
```math
 \boxed{\begin{aligned}
 \dim\ker(R_{Q_n}-I)&=\sum_{k=0}^n\binom nk f(k),\\
 \dim\ker(R_{F_n}-I)&=\sum_{k\ \mathrm{even}}\binom nk f(k)
                         +9\, [n=6]\qquad(n\ge5).
 \end{aligned}}
```
The even condition is precisely descent of a character through
antipodal identification. For $F_6$ only $S=[6]$ changes. All
disjoint pairs are now joined in addition to those meeting once.
The matrix is $24I+8(J-I)$ on 15 coordinates, with fixed space
$\ker J$ of dimension 14 in place of $f(6)=5$.

### The stronger equation before projection

For signed $X$ the condition $D^2X=X$ implies $RX=X$. The converse
can fail. The two formulas for the dimensions above remain valid
for $D^2X=X$ on the signed space if $f$ is replaced by
```math
 g(k)=
 \begin{cases}
 0&k<3,\\
 k-1+[k=5]&k\ge3 .
 \end{cases}
```
Indeed the omitted outputs of $D^2$ in an ordinary cube are at zero
and the four-subsets of $S$. They require the total sum and the
sum of the six weights on each four-subset to vanish. Vectors
$f_{ij}=b_i+b_j$ with zero total vertex weight pass both tests, since
each index in a four-subset occurs three times. For $k=5$ every vector
in $\ker B_5$ also passes, by deleting one vertex from the total sum.
For $k\equiv2\pmod3$, $k\ge8$, compare four-subsets with three common
indices. For fixed $u,v$ every triple sum of $f_{ui}-f_{vi}$ away from
$u,v$ vanishes. Comparing triples shows this difference is independent
of $i$. Fixing a reference $v$, symmetry now gives $f_{ij}=b_i+b_j$:
for $i,j\ne v$ one has $f_{ij}=f_{vi}+f_{vj}+a$ with a common constant
$a$, and one may take $b_i=f_{vi}+a/2$, $b_v=-a/2$. The equation
$B_k f=0$ gives $\sum b_i=0$.

For folded cubes $n\ge9$ no two outputs of weights zero, two and four
coincide. At $n=7$ they also cannot coincide, by parity. At $n=8$
only complementary four-subsets can coincide. Unless $k=8$ at most
one lies in $S$. For $k=8$ their two sums are equal since $B_8 f=0$
and the total sum vanishes. Their sum vanishes exactly when both do.
At $n=6$, $k=6$ only the total sum remains, already zero on $\ker J$.
At $n=6$, $k=4$ the single four-subset sum vanishes. The argument
at $n=5$ is given next.

### What survives from the folded 5-cube

For **every** $Q_n$ with $n\ge4$ and **every** $F_n$ with $n\ge5$,
each four-subset $S$ supplies a three-dimensional space
```math
 f_{ij}=-f_{S\setminus\{i,j\}} .
```
These are precisely the $f_{ij}=b_i+b_j$ with zero total vertex
weight on $S$. Opposite pairs cancel in the total and four-subset
sums. Thus they satisfy the uncompressed equation and give
$3\binom n4$ independent dimensions. At $n=5$ the ordinary cube
has 40 fixed dimensions. The folded cube retains exactly the
15 four-subset dimensions.

For $F_5$ the single inactive step turns a pair into its complementary
pair. Its translation therefore acts by $-1$ on this space. This
proves $K_2X=0$ including the outputs off the support. No other
ordinary or folded cube under consideration has a relation of weight
five. There $P_-K_2P_-=2P_-$, so no nonzero signed solution survives
the full equation. The same compression with coefficient one gives
no nonzero signed $K_1$ solution there. On $F_5$ the fixed space has
$K_1X=-X$. In particular the 15 directions do not solve the original
Conway equation.

### Direct checks

The [fixed-graph calculation](../experiments/pair_moments.py) constructs
the adjacency and signed incidence matrices independently of the
character formulas. From the experiments directory run

~~~sh
uv run --no-project --with python-flint --with numpy --with scipy python -B pair_moments.py --cubes
~~~

| Graph | Squares | Fixed by $R$ | Signed $D^2X=X$ | Fixed and $K_2X=0$ |
| --- | ---: | ---: | ---: | ---: |
| $Q_2$ | 1 | 0 | 0 | 0 |
| $Q_3$ | 6 | 2 | 2 | 0 |
| $Q_4$ | 24 | 11 | 11 | 0 |
| $Q_5$ | 80 | 40 | 40 | 0 |
| $Q_6$ | 240 | 120 | 120 | 0 |
| $F_5$ | 40 | 15 | 15 | 15 |
| $F_6$ | 120 | 59 | 59 | 0 |
| $F_7$ | 336 | 140 | 140 | 0 |

These are finite-field diagnostics outside Lean. For instance the
formulas first differ on ordinary cubes at $n=8$, with 810 fixed
dimensions and 797 satisfying $D^2X=X$. The dimension counts use
different ambient spaces for different graphs. They imply no
identification of those spaces across parameter sets.
