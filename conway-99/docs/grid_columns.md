# Columns from a grid

The [76-column criterion](column_weights.md#an-equivalent-construction-on-76-columns)
requires both
```math
 B^2+B+DD^t=12I+2J,\qquad
 e_{j_1},\ldots,e_{j_{11}}\in\mathop{\mathrm{row}}\nolimits_{\mathbb Z}D
```
for symmetric hollow binary $B$ of order 76 and binary $76\times23$
matrix $D$, with $[B\ D]$ of row sum 14 and all indices distinct.
Here the integral condition holds at all 23 positions. The proposed
$B$ fails the first equation. These arguments have not been verified
in Lean.

## Prescribed incidence

Use grid points $g_i$ in the order
```math
 \begin{matrix}p&q&r\\s&t&u\\v&w&z\end{matrix}
```
and ten exterior points $i_x$ in $X_i$ for each $i$, with
$x\in\mathbb Z/10$. The grid is a rook graph. Join $g_i$ to $X_i$.
Inside $X_i$ join opposite labels $x,x+5$. Between aligned sets
use the identity matching. Set the order of the 99 vertices to
```math
 (g_p,\ldots,g_u,\ X_r,\ldots,X_z\mid
 g_v,g_w,g_z,\ X_p,X_q).
```
For each of the following pairs $ij$ join $i_x$ to $j_{x+h}$
for the two listed shifts $h$.

| Pair | Shifts | Pair | Shifts |
|---|---|---|---|
| $pt$ | $1,4$ | $qs$ | $1,4$ |
| $pw$ | $2,-2$ | $qv$ | $3,-3$ |
| $pu$ | $3,4$ | $qu$ | $0,2$ |
| $pz$ | $-3,-1$ | $qz$ | $0,1$ |

This specifies $D$ and the omitted block $F$. It also specifies the
columns of all nine grid points and the twenty points of $X_p,X_q$.
Those 29 columns are compatible. Indeed each exterior point sees one
grid point, a mate, one contact in each aligned set and two contacts
in each nonaligned set. This checks every pair involving the grid.
Within $X_p$ the four unsigned differences of the two shifts are
$3,4,1,2$ and within $X_q$ they are $3,4,2,1$. Thus two distinct
members of the same set have the grid point in common and one
additional common neighbour precisely when they are not mates.

For the pair $X_p,X_q$ the intermediate set $X_r$ contributes $I$.
The two internal matchings contribute $2M$, where $M$ is translation
by five. The other six sets contribute $2J-2I-2M$. In fact $s,t$
give the shifts $\pm1,\pm4$ together, $v,w$ give $\pm3,\pm2$,
and $u,z$ give $1,2,3,4$ and their negatives. Adding the adjacency
block $I$ gives $2J$. These computations also give
$D^tD+F^2+F=12I+2J$.

## An integer left inverse

Write $e,f$ for the ten-tuples of standard coordinate rows on
$X_p,X_q$ in the omitted block. Let $`(Sa)_x=a_{x+1}`$. The three rows
of $D$ on $g_s,g_t,g_u$ are the coordinate rows of $g_v,g_w,g_z$.
The rows on $X_r$ give $R=e+f$. Subtract the appropriate grid
coordinate from every row on $X_w$ and $X_v$. Subtracting $R$ from
the former and $(S^3+S^{-3})R$ from the latter gives
```math
 U=(S^2+S^{-2}-1)e,\qquad V=(1-S^3-S^{-3})e.
```
Since $S^{10}=1$ we have
```math
 W=-(S^4+S^7)V=(1+S)e,\qquad
 e=U-(S+S^{-2}-1-S^{-1})W,\qquad f=R-e .
```
This specifies an integer $23\times76$ matrix $L$ with $LD=I_{23}$.
Only the three grid rows and the rows on $X_r,X_v,X_w$ are used.

## The trial on 76 positions

For each remaining nonaligned pair $ij$ join $i_x$ to $j_{ax}$
and $j_{ax+e}$, with $ad=e\bmod10$.

| Pair | $(d,e,a)$ | Pair | $(d,e,a)$ |
|---|---|---|---|
| $rs$ | $2,2,1$ | $rt$ | $4,4,1$ |
| $rv$ | $1,1,1$ | $rw$ | $3,1,7$ |
| $sw$ | $1,3,3$ | $sz$ | $4,4,1$ |
| $tv$ | $2,2,1$ | $tz$ | $1,3,3$ |
| $uv$ | $3,3,1$ | $uw$ | $4,2,3$ |

This gives the four required differences in every set, so all
within-set equations hold. For a direct failure, $r_0$ and $s_0$
are adjacent and have the six common neighbours
$p_0,t_0,u_0,v_0,w_0,z_0$. Their sign columns have inner product
$49+4(6+1-2)=69$. The [fixed matrix diagnostic](../experiments/grid_columns.py)
finds 1,466 failed unordered pairs among 2,850. Its CSV output
distinguishes the incidence matrix, the left inverse, the compatible
29 columns and the failed trial. The latter uses the first 76
positions, whereas the 29 use the first six and the last 23.

## What the incidence matrix forces

Suppose some other $B$ works with this same $D$. The
[completion argument](column_weights.md#an-equivalent-construction-on-76-columns)
gives an actual graph retaining the prescribed incidences. In fact
$DF'=2J-(B+I)D$ and the left inverse force the missing block $F'$
to be integral. Its row sums are two by the column sums of $D$.
The identity $F'^2+F'=F^2+F$ forces $F'=F$. Indeed $F$ is a triangle
and five squares. On a 2-regular graph the support of the off-diagonal
entries of the square plus adjacency identifies the components.
In a square the values one and two distinguish edges from diagonals.

The vertices $g_p,g_q$ have eleven prescribed neighbours each.
Every edge $g_p p_x$ already has common neighbour $p_{x+5}$.
Every member of the seventy exterior rows has a contact in $X_p$,
so the three additional neighbours of $g_p$ must be among the first
six grid points. The same holds for $g_q$. Counting common neighbours
of $g_p$ with $q_x$ forces $g_pg_q$, since $p_x$ supplies one and
only $g_q$ can supply the other. The pair $g_p,g_v$ forces $g_s$,
and $g_p,g_z$ requires one of $g_r,g_u$. Similarly $g_q$ takes
$g_t$ and one of $g_r,g_u$. Their last choices coincide because
$g_pg_q$ has one common neighbour. The two rows of $D$ on $g_r,g_u$
coincide, so name this choice $g_r$.

Now $g_r$ cannot meet $g_s$ or $g_t$ because its edges to
$g_p,g_q$ already lie in a triangle. The nonedges $g_pg_u,g_qg_u$
require the edges from $g_u$ to all of $g_r,g_s,g_t$.
The nonedge $g_qg_s$ forces $g_sg_t$. This gives the entire grid.

Two grid points have all their required common neighbours inside the
grid. There are $9\cdot10=90$ edges leaving it. Hence each exterior
point has exactly one grid neighbour. The bottom three sets are read
off from $D$. For any remaining exterior point outside $X_p,X_q$,
the two counts of contacts in $X_p,X_q$ are respectively
$(1,1),(1,2),(2,1),(2,2)$ for sets $r,s,t,u$, by counting common
neighbours with $g_p,g_q$. Thus every one of the 29 columns above
is forced, up to the indicated renaming. In every set each vertex
has a unique mate, by its edge to the grid. The other internal
matchings have yet to be determined.

## The opposite mate

Even allowing arbitrary other edges, $r_x$ cannot have mate
$r_{x+5}$. Translate the labels to $x=0$. The contacts of $r_0$
in the last six sets have multiplicities $2,2,1,2,2,1$ by the
grid counts. None can meet $p_0,q_0,p_5,q_5$. Indeed the first
two edges already have their triangle and each of the latter two
pairs has two common neighbours under the proposed matching.

Consequently the only allowable residues modulo five in those six
sets are respectively
```math
 (2,3),\ (2,3),\ (1),\ (1,4),\ (1,4),\ (3).
```
For each displayed residue let $c$ record the number of selected
even labels minus the number of selected odd labels. In the displayed
order this gives ten integers with $|c_i|\le1$ and $|c_{10}|=1$.
For each residue $d=1,2,3,4$, the two lifts in $X_p$ must receive
two contacts apiece, and likewise in $X_q$. Taking the difference
between even and odd lifts gives the following eight rows annihilating
$c$, in the order $p_1,q_1,p_2,q_2,\ldots$ of the residues.
Each coefficient follows by taking the sign $(-1)^h$ of the
corresponding shift.

$$
\begin{pmatrix}
0&0&-1&0&0&1&0&0&1&-1\\
-1&0&0&0&1&0&-1&1&0&0\\
1&0&0&-1&1&0&0&0&1&0\\
0&-1&1&0&0&0&-1&0&0&-1\\
0&1&1&0&-1&0&0&1&0&0\\
1&0&0&1&0&-1&0&0&0&1\\
0&0&0&1&0&0&1&1&0&-1\\
0&1&0&0&1&-1&0&0&1&0
\end{pmatrix}.
$$

Combining rows with coefficients $(-4,-3,1,-2,-2,-4,5,0)$ and
$(4,-2,-1,2,2,-1,0,5)$ gives
```math
 10c_7=3(c_9+c_{10}),\qquad 5c_2=-8c_9+7c_{10}.
```
The first forces $c_9=-c_{10}$ and the second forces
$|c_2|=3$. This contradiction excludes the opposite mate.

The [nonopposite mate calculation](grid_mates.md) forces the mate
of $r_x$ to be $r_{x-1}$, incompatible with a matching. Thus **no
choice of $`B`$ works with this** $`D`$. The argument does not exclude
other incidence matrices.

## A restriction for arbitrary grids

Consider any graph with the required parameters and a grid.
The grid counts used above give an internal matching in each
$X_i$, a matching between aligned sets, and a bipartite graph of
degree two between nonaligned sets. In each $X_i$ choose an arbitrary
signing opposite on matched pairs. Let $h_i$ be the resulting vector
divided by $\sqrt{10}$ and extended by zero. Write $H$ for the matrix
of these nine orthonormal columns and set
```math
 T=H^tAH,\qquad L=AH-HT,
```
where $A$ is adjacency. Call $j$ preserved if $L_j=0$, so that
in every set the neighbour sum of the $j$th signing is proportional
to the chosen signing there.

**At most four indices are preserved.** First, $T$ has diagonal
$-1$ and $H^t\mathbf1=0$. If all indices were preserved, then
$T^2+T=12I$, forcing $\mathop{\mathrm{tr}} T=27-7m$ for some integer
$m$. This cannot equal $-9$.

Let $W$ be the nonempty set of unpreserved indices and $G$ its
complement. For each $j\in G$ the off-diagonal entries $T_{ij}$
are $\pm1$ on aligned sets and $0,\pm2$ on the others. Since
$`\|Ah_j\|^2=13`$, exactly two of the four nonaligned sets have
coefficient zero. If $|T_{ij}|$ is one on a matching or two on a
block of degree two, the reverse map also takes $h_i$ to
$T_{ij}h_j$. This follows either by equality in the operator norm
bound for the block or directly by saturation of every signed sum.
Thus any row of $L$ in a preserved set has at most two nonzero
entries. The rows on the grid vanish.

Suppose $|W|\le4$. Applying $I-HH^t$ to $A^2h_j$ for $j\in G$
gives $L_{*,W}T_{W,G}=0$. Modulo two the matrix $T_{W,G}$ is the
rook adjacency across this cut. Every one or two of its rows are
linearly independent over $\mathbb F_2$. A single rook neighbourhood
has four points distinct from its centre. Two aligned neighbourhoods
have symmetric difference of size six, and two nonaligned ones have
symmetric difference of size four disjoint from both centres.
None of these supports is contained in $W$.

Consequently any nonzero binary row dependence has weight at least
three and the space of dependences has dimension at most one.
Indeed two distinct supports of size at least three in a four-set
have symmetric difference of size at most two. The same rank
lower bounds hold over the reals by nonzero minors. All nonzero
rows of $L_{*,W}$ are therefore proportional and each is supported
on all of $W$, by definition of $W$. Their support has size at
least three. They cannot lie in a preserved set by the two-entry
bound. They cannot lie in $X_i$ for $i\in W$ either, since the
$i$th column of $L$ vanishes there by the mate rule. This is a
contradiction.

In particular, no completion can have opposite mates $x,x+5$ in
all nine sets and use only parity-preserving or parity-reversing
permutations for the matchings between sets, including the two
matchings making up each block of degree two. Such rules preserve
all nine alternating signings. The result requires a grid and
makes no assumption on automorphisms of the full graph.

## Three aligned sets

There is a separate obstruction visible on just three entire sets.
Suppose the grid and the sets $X_p,X_q,X_r$ are prescribed, with
identity matchings between these three sets and internal mates
$x,x+5$ in each. Label $x$ by its residue modulo five and its
parity. Suppose the prescribed columns satisfy the graph counts.
Then the sixty remaining exterior points cannot be paired so that
the two contact lists of every pair on these three sets differ
by simultaneous mate exchange.

Indeed, the six vertices over any single residue have all their
required common neighbours among the prescribed positions. Within
one set the mates share the grid point. Between two sets equal
labels have the third vertex of their triangle, and opposite labels
have the two other corners of their square. Each of the sixty
exterior points sees five of the thirty vertices, one in the
aligned set and two in each other set. Hence it meets exactly one
vertex over each residue.

Assume the asserted pairing exists and choose one representative
per pair. For each residue $i$ let $P_i$ be the product of the
thirty signs $(-1)^x$ at its selected contacts. For distinct
residues $i,j$ and specified sets $X_a,X_b$ among the three,
each of the four parity combinations occurs once in the sixty
lists if $a=b$, and twice if $a\ne b$. This follows by subtracting
the common grid point in the first case and observing that there
is no prescribed common neighbour in the second. Pairing flips
both signs. Thus the product of the two signs over representatives
of this ordered choice of sets is $-1$ for equal sets and $+1$
for unequal sets. Multiplying over all nine choices gives
$P_iP_j=(-1)^3=-1$. Three different residues already contradict
these equations.

This excludes simultaneous mate exchange at the level of the
prescribed columns alone. It does not require the sixty exterior
points to carry a graph or the pairing to act on their edges.
