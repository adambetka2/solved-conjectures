# Modes on a neighborhood

## Question on 30 December 2026

Keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) and the [locked graph problem](../lean/Conway99/MathlibStatement.lean), including asymmetric graphs. [Brouwer's table](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html) lists the parameters as undecided. The [literature record](literature_status.md#before-starting-work) covers the original question.

For a finite simple graph with Mathlib parameters $99,14,1,2$ seek $450\le m\le550$ for $m=\dim_{\mathbb Q}\mathrm{squareSpace}(G)$. Ultimately a strict crossing on this same rational dimension would disprove existence. Use the [extension to edge coordinates](pair_cuts.md#why-the-difference-is-231) to study **all fourteen columns** at the neighbors of an arbitrary vertex, simultaneously. This is a different choice of representative from the positive cut eigenspace.

Write $D$ for the symmetric mixed matrices with opposite values on square diagonals, allowing edge entries. For a vertex $x$, let $D_r(x)$ consist of members of $D$ whose columns at every neighbor of $x$ belong to the adjacency eigenspace for $r$. The column may be zero. The initial proposed statements are
```math
m\le200+\dim D_3(x),\qquad m\le330+\dim D_{-4}(x).
```
The intended argument uses the skew block on the neighbors after fixing the root column, then the eigenspaces supported on its 84 nonneighbors. A further aim is to prescribe pairs of zero columns in the neighborhood and control the remaining dimensions. The target for the upper estimate is $\dim D_3(x)\le350$ or $\dim D_{-4}(x)\le220$ at one vertex. For crossing below 450 these targets become 249 or 119.

## Cost of the conditions

On $D$ we have $AX+XA+X=0$, zero diagonal, zero row sums and zero sum of entries along each triangle. Also $\dim D=m+364$. These are the [extension identities](pair_cuts.md#why-the-difference-is-231).

Let $N=N(x)$ and $O=V\setminus N[x]$. The column $Xe_x$ has separate sum zero on $N$ and $O$. Its sum on $N$ is zero by the diagonal of the mixed equation. Thus imposing $Xe_x=0$ costs at most $13+83=96$. The mixed equation now forces $XAe_x=0$. On $N\times N$ the entire block $X$ vanishes. For a matched pair this follows from the triangle sum. For two unmatched neighbors the opposite diagonal contains $x$.

Set $Z=(A-rI)X$ with $r=3$ or $-4$, and let $s$ be the other eigenvalue. The restriction of $Z$ to $N\times N$ is skew because $X$ vanishes there. Its row sums on $N$ vanish, since $XAe_x=0$. Killing that block therefore costs at most $\binom{13}2=78$. This is proved by removing one label, then using one new entry per earlier label in the skew block.

Each column of $Z$ belongs to the $s$-eigenspace. The columns at $N$ now vanish on $N$ and sum to zero. The [local dimensions](../lean/Conway99/LocalColumns.lean) for eigenvalues $3,-4$ are 40 and 30. The cost of killing all remaining columns of $Z$ indexed by $N$ is thus at most $13\cdot30$ when $r=3$, and $13\cdot40$ when $r=-4$. Consequently
```math
m+364\le96+78+390+\dim D_3(x),\qquad
m+364\le96+78+520+\dim D_{-4}(x).
```
Conversely every element of $D_r(x)$ already vanishes in column $x$. Indeed the mixed equation gives $(2r+1)X_{ij}=0$ on $N\times N$. For $i\in N$ this implies $rX_{xi}=0$ by the eigenvector equation. On the nonneighbors use the opposite square. Thus no extra root condition is needed in the definition of $D_r(x)$.

The existing lower bound $m\ge289$ forces $\dim D_3(x)\ge89$ at **every** vertex. These matrices can have nonzero entries on edges.

## Prescribing pairs

For an edge $xy$, set $`B=(N(x)\cup N(y))\setminus\{x,y\}`$. This set has 25 vertices. Each has at most two neighbors in $B$. Indeed a neighbor of $x$ has one common neighbor with $x$ and at most two with $y$, one of the latter being $x$ itself. The common neighbor $z$ of $x,y$ is isolated in $B$.

Restriction of each rational eigenspace to $B$ is onto. It is enough to check that no nonzero vector $w$ supported on $B$ is killed by the corresponding orthogonal projector. Such a vector must satisfy
```math
 Aw=r w+c\mathbf1,\qquad
 (r,c)=(3,t/9)\ \text{or}\ (-4,2t/11),\qquad t=\sum_i w_i.
```
The equations at $x,y$ sum to $2c=t+w_z$. At $z$ we have $rw_z+c=0$. In each case $t=c=0$. Since $|r|>2$, taking a component of largest absolute value proves $w=0$. The dimensions after vanishing on $B$ are exactly 29 and 19 for $3,-4$.

An axis at $x$ is the matched pair $y,z$ of another triangle $xyz$. In $D_r(x)$ the column at $y$ lies in the local eigenspace vanishing on $N(x)$, of dimension 40 or 30. Once $Xe_y=0$ the block on $N(y)$ also vanishes, so the column at $z$ vanishes on all of $B$. The cost to remove both columns is at most 69 or 49. Write $D_r(x,S)$ for the space after prescribing zero columns on $S$, the union of any $n$ axes at $x$. For $0\le n\le7$ such sets always exist and
```math
m\le200+69n+\dim D_3(x,S),\qquad
m\le330+49n+\dim D_{-4}(x,S).
```

| Hypothesis | Columns prescribed zero in the neighborhood | Lower bound in the indicated space |
|---|---|---|
| Existing $m\ge289$ | Any one axis | $20$ at $r=3$ |
| $m\ge450$ | Any three axes and one further neighbor | $3$ at $r=3$ |
| $m\ge551$ | Any five axes | $6$ at $r=3$ |
| $m\ge551$ | Any four axes | $25$ at $r=-4$ |

In the second line the cost is $200+3\cdot69+40=447$. The last two tests each suffice independently for $m\le550$ if the indicated lower bound fails at one choice. The second test can force $m<450$. Proving such a failure remains open. None of the counts assumes transitivity or even one nonidentity automorphism.

## Fixed examples

The [calculation](../experiments/neighbor_modes.py) uses the eight [published 243-vertex examples](archive/observation_budget.md#test-on-eight-graphs) with eigenvalues $4,-5$. Use the given vertex numbered zero as the root, and the order on its eleven matched pairs given by the sorted triangle list. The tables show the dimensions with zero, one, two and then more such pairs prescribed. The two prime fields of orders 65539 and 65521 gave identical dimensions. These are computations outside Lean. They make no assertion about rational dimensions or 99 vertices.

| Graph | Extended dimension | $r=4$ as pairs are prescribed | $r=-5$ as pairs are prescribed |
|---|---:|---|---|
| G1 | 4180 | 1892, 1692, 1492, 1292, 1092, 893, 693, 497, 309, 152, 95, 65 | 1441, 1284, 1127, 970, 813, 658, 501, 350, 209, 93, 65, 65 |
| G2 | 3074 | 777, 586, 392, 206, 44, 9, 0 | 334, 224, 76, 10, 2, 1, 0 |
| G3 | 3120 | 822, 621, 420, 219, 27, 0 | 360, 203, 46, 0 |
| G4 | 3309 | 1011, 810, 609, 408, 207, 31, 0 | 549, 392, 235, 82, 0 |
| G5 | 3076 | 778, 577, 376, 175, 17, 4, 0 | 316, 159, 28, 0 |
| G6 | 2844 | 546, 345, 144, 0 | 84, 0 |
| G7 | 2790 | 492, 291, 90, 0 | 46, 0 |
| G8 | 2867 | 569, 368, 167, 0 | 107, 0 |

The corresponding dimension costs are $240+210+21\cdot88=2298$ and $240+210+21\cdot110=2760$, then 201 or 157 per matched pair. Both stages of the proposed estimate can be tight in these other parameters. In G1 even the whole neighborhood still leaves 65 dimensions.

To reproduce, run the following from `experiments/` for each prime `p`.

```sh
uv run --no-project --with python-flint --with numpy --with scipy python -B neighbor_modes.py 1 2 3 4 5 6 7 8 --prime p
```

The calculation constructs the two adjacency eigenspaces separately by the characters of a given translation subgroup. The products of characters split the mixed matrices into blocks. In a block one square per orbit suffices to impose the square condition. For the resulting mixed matrices $X=B+B^t$ with $B$ of type $F\otimes E$, the readings on the neighboring columns of $B$ and $B^t$ are expressed in the respective bases. The nullspaces are checked by multiplication. No hypothesis about symmetry enters the 99-vertex argument.

## Verification

The build `lake build +Conway99.NeighborModeTests` succeeded. The 59 declarations of lemmas and theorems use only `propext`, `Classical.choice` and `Quot.sound`. A joint export passed a separate local default kernel replay. A reader who had not seen the proofs translated the compiled definitions and the 22 principal statements. In `neighborMode_seven_labels` the additional neighbor is allowed to be one already prescribed.

- [Space](../lean/Conway99/NeighborModeSpace.lean), [Root](../lean/Conway99/NeighborModeRoot.lean), [Block](../lean/Conway99/NeighborModeBlock.lean), [Skew](../lean/Conway99/NeighborModeSkew.lean) and [Rank](../lean/Conway99/NeighborModeRank.lean) give `neighborMode_bounds` and `neighborMode_lower`.
- [Bridge](../lean/Conway99/NeighborModeBridge.lean), [Support](../lean/Conway99/NeighborModeSupport.lean) and [Values](../lean/Conway99/NeighborModeValues.lean) give `neighborMode_site_rank` and `neighborMode_site_kernel`.
- [Pins](../lean/Conway99/NeighborModePins.lean), [Axes](../lean/Conway99/NeighborModeAxes.lean) and [Tests](../lean/Conway99/NeighborModeTests.lean) give `neighborMode_one_axis`, `neighborMode_pins`, `neighborMode_axes_upper` and `neighborMode_axes_cross`.
