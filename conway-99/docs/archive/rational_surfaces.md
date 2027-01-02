# Rational surfaces

## Question on 30 December 2026

Keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) and the [locked statement](../../lean/Conway99/MathlibStatement.lean), including asymmetric graphs. For every finite simple graph with Mathlib parameters $99,14,1,2$ seek
```math
 301\le m\le400,\qquad
 \text{equivalently}\qquad 3+k\le p\le102+k .
```
Here $m,k,p$ are the rational dimensions of [`squareSpace`, `edgeKernel` and `periodSpace`](../../lean/Conway99/BalancedPeriods.lean), with $m+k=298+p$ by `period_rank`. The [present interval](edge_rank.md) is $288\le m\le741$. The two new bounds would narrow the interval and would still allow existence.

Use rational signs in the [binary surface construction](surface_moves.md). Identify the residual dimension exactly and separate out the periods $X$ for which $AX$ is constant along each triangle. Write $j$ for their dimension. The proposed estimate is $m+k\le396+j$. This would give the requested upper bound if $j\le4+k$. The requested lower estimate needs at least $3+k$ independent residual directions.

The calculations below are proposals pending formal verification.

## A chain description

Give the squares and triangles rational weights. At each edge add the weights of its incident faces, **all with positive sign**, to form the boundary $\partial$. A closed chain has boundary zero. A choice of square weights has at most one closed extension because each edge lies in exactly one triangle. Write $S$ for the square coordinates, represented by symmetric matrices $X$ supported on distinct nonedges with equal entries on the diagonals of any square. There are 2079 coordinates. Write $\ell(X)$ for their sum, each square counted once. Let $R$ be the closed chains with $\ell=0$.

For an oriented nonedge $ij$, use the square coefficients of $`(AX-XA)_{ij}`$ as a chain $`z_{ij}`$. Add $+1$ on the two triangles on the sides incident to $j$ and $-1$ on the other two. Thus $z_{ji}=-z_{ij}$. For any edge weights $b$ write $d_i$ for their sum at $i$, and $E b$ for their perimeter sums on squares. Viewing $b$ as a symmetric matrix,
```math
 A(Ab+bA+b)-(Ab+bA+b)A=2(Jb-bJ).
```
The entries of $Ab+bA+b$ on edges are the triangle sums and on nonedges are $Eb$. Taking the $ij$ entry proves
```math
 \langle \partial z_{ij}, b\rangle=2(d_j-d_i),\qquad \ell(z_{ij})=0.
```
The second equality counts twelve terms of each sign. Hence any circulation on the complement produces a chain in $R$. Write $B$ for their image. In particular $z_{iu}-z_{iv}-z_{ju}+z_{jv}$ belongs to $B$ whenever all four indicated pairs are nonedges.

## Dimension calculation on paper

Let $T$ be the 462-dimensional space of edge weights with triangle sums zero. Closed extension of a square vector is equivalent to orthogonality to $E(T)$, since the incident square sums must be constant on the three sides of each triangle. If $b\in T$ has $Eb=0$, the displayed identity forces $d_i=d_j$ at each nonedge. The complement is connected by $99>2(14+1)$. The total of $d$ is zero by triangle sums, so every $d_i$ is zero. Thus $Ab+bA+b=0$, and the converse follows from the [edge kernel characterization](square_correspondence.md#the-edge-kernel). The constant square vector has a closed extension with weight $-12$ at every triangle. Therefore
```math
 \dim R=2079-(462-k)-1=1616+k.
```

Before restricting to circulations, the rank of the map $ij\mapsto z_{ij}$ on square coordinates is $2079-\dim C=2012-m$ by [`dual_square_identity`](../../lean/Conway99/BalancedMargins.lean). Here $C=$ `squareDual`. Vanishing of the commutator on nonedges suffices since the two equal diagonals cancel in the commutator on edges. No rank is gained by adding the triangle entries. Indeed a linear combination whose square part is zero has boundary given both by sums constant on each triangle and by a star weight $2(g_i+g_j)$ on edges $ij$, with $\sum_i g_i=0$. Triangle constancy forces $g_i$ constant along every edge, hence zero. Then all triangle entries vanish.

The oriented incidence of the connected complement has rank 98. The star map $g\mapsto(g_i+g_j)_{ij\text{ edge}}$ is injective by the triangles. The boundary of a combination is twice this star map applied to its incidence. Thus the loss in rank on restricting to circulations is exactly 98. This gives
```math
 \dim B=1914-m,\qquad \boxed{\dim(R/B)=m+k-298=p}.
```

Over the rationals the four-term changes still suffice. Fundamental cycles from a breadth-first tree have length at most five and split into triangles in the complement using a common neighbor. On a complete graph on four vertices the three signed four-cycles span its cycle space, by addition and subtraction with division by two. Each triangle of the complement belongs to such a complete graph. This is the point where characteristic two would leave a parity condition.

The signed change has an alternating four-cycle as its link at the chosen vertex, with the same labels as in [clearing a triangle](surface_moves.md#clearing-a-triangle). In the link of an exclusive neighbor of $i$, the edge $ab$ has sign $+1$ and the edges $ia,ib$ have sign $-1$. The sum $z_{iu}-z_{iv}-z_{ju}+z_{jv}$ cancels $ab$, $ad$, $ia$ and $ja$. In a complete graph the alternating four-cycles span the kernel of the unsigned incidence map. Indeed an edge weight orthogonal to them satisfies $w_{ib}-w_{jb}=w_{id}-w_{jd}$ for four distinct vertices. It is of the form $w_{ij}=a_i+a_j$ by first fitting the three weights on a triangle, then using those equations with each new vertex. Thus the same three successive link clearings work with rational signs.

## Pairing on paper

The ordinary square dot product pairs $R/B$ with `periodSpace`. It vanishes on $B$ by commutation. If a period $X$ annihilates $R$, then $X=a\mathbf1+Eb$ for some $b\in T$. The constant square vector commutes with $A$ as the matrix $J-I-A$. The commutator identity at each nonedge again gives $d_i=d_j$, so $d=0$. Now $Eb$ is an edge shift. The defining orthogonality of periods to both summands gives $X=0$. The equal dimensions give a perfect pairing.

In particular the codimension of the classes representable [outside a triangle](outer_surfaces.md) equals the dimension of periods whose square weights there are $a+Eb$. Here $b$ is only required to have zero triangle sums on triangles entirely outside the neighborhood, and $Eb$ uses only edges there. This is the annihilator of the same two linear conditions on those faces.

## Verified split of the period space

In [`RationalSurfaces.lean`](../../lean/Conway99/RationalSurfaces.lean) write $f=XA$ and set $W_{ij}=f_{jk}-f_{ik}$ on each edge $ij$ with third vertex $k$, and zero elsewhere. Write $r$ for the rank of $X\mapsto W\mathbf1$ on periods and $j$ for the dimension of `closedPeriods`.

* `closed_period_iff` identifies the latter space with periods for which $f$ is constant along each triangle. `quiet_closed` includes every quiet period.
* `period_circulation_pair` gives $\mathrm{tr}(WU)=0$ for every circulating skew edge matrix $U$. If $W\mathbf1=0$ we can take $U=W$, forcing $W=0$. This is `period_load_kernel`.
* `period_load_rank` gives $r\le98$. `surface_square_identity` gives $m+k=298+r+j$. `closed_square_bound` gives $m+k\le396+j$.
* `surface_targets` gives $301\le m\le400$ if and only if $3+k\le r+j\le102+k$. `closed_square_four_hundred` gives the upper estimate under the additional hypothesis $j\le4+k$.

These statements use `G.IsSRGWith 99 14 1 2`. None assumes symmetry. They do not use the proposed chain interpretation above. Verification used `lake build +Conway99.RationalSurfaces`, `#print axioms` (only `propext`, `Classical.choice` and `Quot.sound`), export to `leanchecker-paranoid --from-export`, and a separate statement readback. The interval for $m$ alone is unchanged.

## Comparison on the 243-vertex examples

[`rational_surfaces.py`](../../experiments/rational_surfaces.py) gave the same ranks over both prime fields 1000003 and 65539. These are diagnostics outside Lean. The last two columns give the projected load ranks in the two nonconstant adjacency eigenspaces.

|Graph|Periods|Load rank $r$|Kernel $j$|Quiet|First|Second|
|---|---:|---:|---:|---:|---:|---:|
|G1|1484|242|1242|704|132|110|
|G2|378|84|294|45|62|22|
|G3|424|124|300|75|98|62|
|G4|613|202|411|159|132|70|
|G5|380|134|246|120|114|56|
|G6|148|87|61|5|68|39|
|G7|94|64|30|6|48|36|
|G8|171|108|63|13|84|58|

The examples leave a large kernel even when quiet periods are rare. The next test acts on the entire period space, including that kernel.

From `experiments` run the following command at each prime.

```sh
uv run --no-project --with numpy --with scipy --with python-flint python -B rational_surfaces.py --prime 1000003 1 2 3 4 5 6 7 8
```
