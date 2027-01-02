# Prism counts and modular rank

Claimed work area, 28 December 2026. This investigation owns PrismRank and the related modular calculations. The target is `¬ Conway99Problem` with [the existing definitions](../../lean/Conway99/Statement.lean), equivalently nonexistence of a Mathlib simple graph on Fin 99 with IsSRGWith 99 14 1 2 by [MathlibStatement](../../lean/Conway99/MathlibStatement.lean). [Conway, Problem 2](https://oeis.org/A248380/a248380.pdf) asks for existence. A contradiction would answer it even for asymmetric graphs. [Brouwer's table](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html) lists the case as open. [Healy-Gardner's reduction](https://doi.org/10.5281/zenodo.25713418) reports nine axioms for the combined restriction to ranks 38, 40 and 42. We assume none of those restrictions.

The proposed approach is to express prism incidences using the bilinear pairing from I + 2A − J over the field of seven elements. Seek a constraint on its rank by restricting the pairing to triangles and comparing the resulting identities with [the prism inequalities](grid_trade.md). No hypothesis on automorphisms is available.

## What Lean checks

All results below use `Conway99.PrismRank`. The hypotheses are Mathlib's `G.IsSRGWith 99 14 1 2` on any finite vertex type. The equivalence with the formulation via triangles and quadrilaterals is in [LocalStatement](../../lean/Conway99/LocalStatement.lean).

Over $\mathbb F_7$ let $B$ have triangles as rows, vertices as columns and entries given by membership. Set
```math
S=I+2A-J,\qquad H=BSB^t,\qquad r=\mathop{\mathrm{rank}} S .
```
The rank comparison in the [ProofAtlas line Gram discussion](https://www.proofatlas.ai/collaboration/conways-99-graph-conjecture/) motivates the use of triangles. The normalization here has diagonal 6. The two matrices $H$ and $S$ both square to zero. Since $B^tB=A$ in this field and $AS=3S$, one recovers $B^tHB=2S$. In particular $H$ has rank $r$. For disjoint triangles with $m$ crossing edges the entry is $2m-9$. Distinct intersecting triangles have entry zero. Thus entry 4 detects precisely an ordered pair of prism partners. See [recover and rank_eq](../../lean/Conway99/PrismRank.lean#L118), [prism_iff](../../lean/Conway99/PrismRank.lean#L196) and [gram_square](../../lean/Conway99/PrismDeletion.lean#L36).

### Restricting to exterior triangles

[exterior_rank](../../lean/Conway99/ExteriorRank.lean#L146) holds for every set $T$ of at most three vertices. Call a vertex distant if it is outside $T$ and has no neighbor in $T$. Keep just the triangles containing a distant vertex. The corresponding principal submatrix of $H$ still has rank $r$.

To see why, let $v$ be in the image of $S$ and suppose its sum on each retained triangle vanishes. At a distant vertex every incident triangle is retained, so $B^tBv=3v$ makes its label zero. For $x$ outside $T$ the sum of the indicator of $T$ plus the number of neighbors in $T$ over the neighbors of $x$ is $2|T|$. Hence at most six neighbors fail to be distant. Of the seven pairs in the neighborhood one pair consists of distant vertices. Its triangle with $x$ gives $v_x=0$. For $x$ in $T$ apply the same pairing argument to $T$ with $x$ removed. It yields a neighbor outside $T$ whose only neighbor in $T$ is $x$. The eigenvector equation there forces $v_x=0$. Thus restricting $B$ this way is injective on the image of $S$. Apply this on both sides using symmetry.

### Deleting prism partners

For a triangle $L$, let $d_L$ count its prism partners. Let $R_L$ be the principal submatrix of $H$ obtained by deleting precisely those partners, retaining $L$ itself. Every partner is disjoint from $L$ and all its vertices see $L$, so the retained set includes the exterior triangles for $T=L$. [residual_rank and square_rank](../../lean/Conway99/PrismDeletion.lean#L58) give
```math
\mathop{\mathrm{rank}} R_L=r,\qquad
\mathop{\mathrm{rank}}(R_L^2)\le d_L .
```
Indeed $R_L^2=-XX^t$ where $X$ is the block between retained and deleted triangles. [square_budget](../../lean/Conway99/PrismDeletion.lean#L82) sums this over all roots. Writing $P$ for the number of unordered prism pairs and $U$ for the number of squares in no prism, the [structural moment inequality](../../lean/Conway99/PrismBounds.lean) gives
```math
39\sum_L\mathop{\mathrm{rank}}(R_L^2)+2U\le 78P+2U\le66528.
```
This uses no diagram classification from the later bound $P\le849$. Let $b$ count roots with $\mathop{\mathrm{rank}}(R_L^2)\le7$. The other roots contribute at least eight each. [many_roots](../../lean/Conway99/PrismDeletion.lean#L124) proves $156b\ge2772+U$, hence $b\ge18$. The inequality for the square does not imply $d_L\le7$ at each such root.

## Where the attempted contradiction stops

The ranks of a symmetric matrix and its square over this field can differ substantially. Here is a hand check of a limitation of the numerical argument, outside the Lean results. For any proposed rank $r$ among 38, 40 and 42, form a block diagonal matrix on 231 indices. Use six blocks of size seven indexed by the field with entries
```math
C_{ij}=-1+3(i-j)^2 .
```
Split the remaining 189 indices into $r-18$ nonempty blocks of sizes divisible by seven and put the constant $-1$ on each of these blocks. The matrix is symmetric, has diagonal 6 and squares to zero. Indeed the entries in a product of two rows of $C$ sum a polynomial of degree at most four over the field, giving zero. Each $C$ has rank three by the independent functions $1,i,i^2$ and the nonsingular coefficient matrix of the displayed polynomial. Each constant block has rank one.

Deleting all entry-4 neighbors of any index preserves rank. In a polynomial block there are two such neighbors and the remaining five distinct points still evaluate the three polynomials independently. In a constant block nothing is deleted. Every residual square has rank at most two. This example violates the triangle entry restrictions because distinct indices in a constant block have entry 6. It shows why the rank and square inequalities alone cannot reject these ranks. It is not a candidate graph.

A missing implication is a lower bound on the sum of the square ranks using the *common* incidence matrix $B$ and the possible cross-edge counts. A bound strictly above $(66528-2U)/39$ would contradict the moment inequality. An alternative is to exclude the simultaneous exterior restrictions by using the overlap of different roots. Neither implication is established. Existence remains open.

## Reproduction

Run `lake build +Conway99.PrismDeletion` at the repository root. In `lake env lean --stdin` import `Conway99.PrismDeletion` and open `Conway99.PrismRank`. The commands `#print axioms` on `recover`, `rank_eq`, `prism_iff`, `four_count`, `four_bound`, `exterior_rank`, `gram_square`, `residual_rank`, `square_rank`, `square_budget`, `many_roots` and `small_square` returned only `propext`, `Classical.choice` and `Quot.sound`.
