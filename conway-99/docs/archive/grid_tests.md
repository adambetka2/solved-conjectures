# Grids in the square dimension count

## Target on 29 December 2026

[Conway's Problem 2](https://oeis.org/A248380/a248380.pdf#page=1) asks for a graph with parameters $(99,14,1,2)$. The [locked statement](../../lean/Conway99/MathlibStatement.lean) is unchanged and [Brouwer's table](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html) lists the case as open. For every finite simple graph $G$ with Mathlib's $G.\mathrm{IsSRGWith}\ 99\ 14\ 1\ 2$ the requested bound was

$$
m=\dim_{\mathbb Q}\mathrm{squareSpace}(G)\le307 .
$$

By [`square_upper`](../../lean/Conway99/SquareExcess.lean) and [`silent_eleven`](../../lean/Conway99/ReversalEnergy.lean) it would give $b\le96$ for the [balanced space](square_correspondence.md). The existing interval is $286\le m\le1124$.

**The bound was not proved.** The statements below show that it cannot hold for a graph with more than 22 induced three-by-three rook grids, and that no argument blind to grids can prove it. The target is left as stated. Nothing here decides existence.

## Notation

Use $m$, $k=\dim\mathrm{edgeKernel}$, $s=\dim\mathrm{silent}$, $b=\dim\mathrm{balancedSpace}$, $p=\dim\mathrm{periodSpace}$ and $p_0=\dim\mathrm{periodRadical}$ as in [square correspondences](square_correspondence.md) and [BalancedPeriods](../../lean/Conway99/BalancedPeriods.lean). Let $g$ be the number of grids, the nine-vertex sets inducing $K_3\square K_3$. In Lean this is `(Diagonal.grids G).card`, and [`grid_iff`](../../lean/Conway99/GridRecognition.lean) identifies the members with induced copies of the rook graph. The same $g$ occurs in the [prism inequalities](grid_trade.md).

[`period_rank`](../../lean/Conway99/BalancedPeriods.lean) and `balanced_periods` give the exact identities

$$
m+k=298+p,\qquad b+2k=67+p+p_0+s,\qquad 0\le p_0\le p .
$$

Hence $m\le307$ is the statement $p-k\le9$. With $s\le11$ the target $b\ge100$ of [balanced dimension](balanced_dimension.md) needs $p-k\ge11$. The two targets are opposite bounds on the one integer $p-k$.

## Statements

All statements are in `Conway99.Correspondence` and hold for every $G$ with the locked parameters. There is no assumption on automorphisms or prism count.

| Statement | Content |
| --- | --- |
| [`grid_dimension`](../../lean/Conway99/GridTests.lean) | $\dim\mathrm{gridTests}\le m+495$ |
| [`grid_outside`](../../lean/Conway99/GridTests.lean) | For a grid $S$ the matrix $\mathbf 1_S\mathbf 1_S^t$ is not in $L(Z)+\mathbb QJ$. |
| [`grid_rank`](../../lean/Conway99/GridTests.lean) | $\dim\mathrm{tests}+g\le\dim\mathrm{gridTests}+1$ |
| [`grid_count_bound`](../../lean/Conway99/GridTests.lean) | $297+g\le m+k$ |
| [`grid_square_sum`](../../lean/Conway99/GridTests.lean) | If a grid exists then $299\le m+k$. |
| [`grid_square_lower`](../../lean/Conway99/GridPeriods.lean) | $285+g\le m$ |
| [`square_grid_cap`](../../lean/Conway99/GridPeriods.lean) | If $m\le307$ then $g\le22$. |
| [`grid_period`](../../lean/Conway99/GridPeriods.lean) | $g\le p+1$ |
| [`grid_balanced`](../../lean/Conway99/GridPeriods.lean) | $42+g+s\le b$ |
| [`grid_hundred`](../../lean/Conway99/GridPeriods.lean) | If $58\le g+s$ then $100\le b$. |

Here $L(X)=AX+XA+X$, $Z$ is the space of symmetric matrices supported on the diagonal and the edges, `tests` is $L(Z)+\mathbb QJ$ and `gridTests` adds the matrices $\mathbf 1_S\mathbf 1_S^t$ of all grids $S$.

## Proof

Write $\psi=\mathbf 1_S$ for a grid $S$ and $J_S=\psi\psi^t$.

**A grid matrix is a test.** [`nine_regular`](../../lean/Conway99/NineMoments.lean) gives $A\psi=3\psi+\mathbf 1$: a vertex of $S$ has four neighbours in $S$ and every other vertex has one. By [`grid_closure`](../../lean/Conway99/GridIncidence.lean) the two common neighbours of distinct vertices of $S$ lie in $S$. Around a circuit $x,u,y,v$ this gives $\psi_x\psi_y=\psi_u\psi_v$, so the projection of $J_S$ to opposite diagonal signs vanishes and $J_S$ is orthogonal to every matrix with opposite signs. Also

$$
L(J_S)=7J_S+\psi\mathbf 1^t+\mathbf 1\psi^t .
$$

For symmetric $Y$ with $L(Y)=0$ the row sums vanish, so $0=\mathop{\mathrm{tr}}(J_SL(Y))=7\mathop{\mathrm{tr}}(J_SY)$. Thus $J_S$ is orthogonal to $D+R$, the sum of the opposite-sign space and the mixed space. Repeating the count of [`dimension_sum`](../../lean/Conway99/ShiftTrace.lean) with `gridTests` in place of `tests` gives `grid_dimension`.

**The class of a grid is not a known test.** Put

$$
W_S=2079J_S+1232(\psi\mathbf 1^t+\mathbf 1\psi^t)-233J-24255\mathop{\mathrm{diag}}(\psi)-4851A_S+2025I+81A ,
$$

where $A_S$ is the adjacency matrix of the subgraph induced on $S$. On the diagonal $L(W_S)$ equals $\psi_i(9\cdot2079+36\cdot1232-24255-8\cdot4851)+(2\cdot1232-29\cdot233+2025+28\cdot81)=0$. On an edge $ij$ with third point $t$ it equals $\psi_i\psi_j(7\cdot2079-3\cdot4851)+(\psi_i+\psi_j)(2079+18\cdot1232-24255)+(2\cdot1232-29\cdot233+2\cdot2025+3\cdot81)=0$, using $\psi_i\psi_t=\psi_i\psi_j$. Hence $\mathop{\mathrm{tr}}(W_SL(B))=\mathop{\mathrm{tr}}(L(W_S)B)=0$ for $B\in Z$. The row sums of $W_S$ are $97020\psi_i-8820$, so $\mathop{\mathrm{tr}}(W_SJ)=0$. Thus $W_S$ annihilates `tests`.

For grids $S,T$ put $n=|S\cap T|$. Two grids sharing a nonadjacent pair coincide by [`grid_corner`](../../lean/Conway99/GridIncidence.lean), so distinct grids meet in a clique and

$$
\mathop{\mathrm{tr}}(W_TJ_S)=2268-2772\,N_{TS},\qquad N_{SS}=9,\qquad N_{TS}=n(n-1)\ \ (S\ne T).
$$

The diagonal value is $-22680$, which proves `grid_outside`. The integer matrix $N$ is congruent to the identity modulo 2, so its determinant is odd. If $\sum_Sc_SJ_S$ lies in `tests` and $\sum_Sc_S=0$, pairing with every $W_T$ gives $Nc=0$ and hence $c=0$. The coefficient vectors of sum zero therefore inject into the quotient by `tests`, which is `grid_rank`. Combining with `grid_dimension` and [`tests_dimension`](../../lean/Conway99/ShiftTrace.lean) gives `grid_count_bound`. The remaining statements follow from $k\le12$ and the two identities above. At $g\le1$ they do not improve on the existing bounds $298\le m+k$, $286\le m$ and $43+s\le b$, except that `grid_square_sum` gives $299$ at $g=1$. With $s\le11$ the hypothesis of `grid_hundred` needs $g\ge47$.

The loss of one in `grid_rank` is not removed by these witnesses. For eleven grids pairwise sharing at most a vertex the pairing matrix is $2268(J-11I)$, which is singular.

## Two existing graphs

The same spaces were computed for the two graphs with parameters $(v,k,1,2)$ that exist, by [sister_dimensions.py](../../experiments/sister_dimensions.py). These are floating-point ranks outside Lean and prove nothing. They use the generic count $c_0=\dim D+fg+\dim Z+1-\dim S$, which is $298$ at $v=99$.

| Graph | $c_0$ | $m$ | $k$ | $s$ | $b$ | grids | $m+k-c_0$ |
| --- | --- | --- | --- | --- | --- | --- | --- |
| $K_3\square K_3$, $(9,4,1,2)$ | 8 | 4 | 4 | 10 | 0 | 1 | 0 |
| Berlekamp, van Lint and Seidel, $(243,22,1,2)$ | 1156 | 2640 | 0 | 11 | 1892 | 1485 | 1484 |

In both the excess is the number of grids minus one. The second graph is a Cayley graph on $\mathbb F_3^5$ and its 1485 grids are the cosets of the 55 planes spanned by two of the eleven directions. Split by characters, the excess is 54 at the trivial character, 10 at each of the 132 characters with adjacency eigenvalue 4 and 1 at each of the 110 with eigenvalue $-5$. These are the numbers of pairs of directions in the kernel of the character, less one at the trivial character. In that graph a vertex outside a grid has no neighbour or one neighbour in it, and the matrix $\mathbf 1_\Pi\mathbf 1_\Pi^t$ of a single plane is not orthogonal to $D+R$. The proof above does not apply there. The agreement is one of counts.

The reduced operator of [square correspondences](square_correspondence.md) was computed there as well. Its rank is 8811 and its nonzero spectrum has 15 distinct values between $-7.60$ and $9$, against the bound 9. The second-moment estimate gives 3416, which is 0.39 of the rank.

## Automorphisms of order two

Grids are not the only source. Let $\sigma$ be an automorphism of $G$ with $\sigma^2=1$ and exactly one fixed vertex, as in part 5 of [PROOF.md](../../PROOF.md), and let $P_\sigma$ be its permutation matrix. If $x$ and $\sigma x$ are distinct and nonadjacent, $\sigma$ permutes their two common neighbours and cannot fix both, so it exchanges them. Hence $P_\sigma$ takes equal values on the two diagonals of every square. For any $X$ commuting with $A$ and any symmetric $Y$ with $L(Y)=0$, the identities $AYA=-12Y$ and $\mathop{\mathrm{tr}}(XL(Y))=0$ give $\mathop{\mathrm{tr}}(XAY)=24\mathop{\mathrm{tr}}(XY)$ and $49\mathop{\mathrm{tr}}(XY)=0$. Thus $P_\sigma$ is orthogonal to $D+R$. This is not in Lean, and it is not decided whether $P_\sigma$ lies in `gridTests`.

In the graph on 243 vertices the reflections $x\mapsto c-x$ are automorphisms of this kind. Numerically each gives a class outside `tests`, one in every nontrivial character block, which is 242 of the 1484.

## Limits of the evidence

The same quotient was computed on the other strongly regular graphs with $\mu=2$ in which the two common neighbours of a nonadjacent pair are nonadjacent, with $L(X)=AX+XA-(\lambda-2)X$. A set is called closed regular here if it contains the common neighbours of its nonadjacent pairs and its indicator is an eigenvector of $A$ modulo constants.

| Graph | $c_0$ | $m$ | $k$ | $m+k-c_0$ | Spanned by |
| --- | --- | --- | --- | --- | --- |
| rook $4\times4$, $(16,6,2,2)$ | 19 | 18 | 9 | 8 | involutive automorphisms |
| rook $5\times5$, $(25,8,3,2)$ | 29 | 48 | 16 | 35 | not examined |
| rook $6\times6$, $(36,10,4,2)$ | 26 | 100 | 25 | 99 | not examined |
| Clebsch, $(16,5,0,2)$ | 11 | 15 | 5 | 9 | the 40 squares, which are closed regular sets, and also involutive automorphisms |
| Gewirtz, $(56,10,0,2)$ | 71 | 225 | 0 | 154 | involutive automorphisms give 99. No closed regular set was found from seeds of at most three vertices. |

For the rook graphs the excess is $\binom{n-1}{2}^2-1$ at $n=3,4,5,6$. Every graph in this note has rank 3, so every matrix commuting with $A$ is a combination of automorphisms. None of them tests a graph with trivial automorphism group. There is no evidence for or against the converse below in that case.

## What remains

An upper bound on $m$ needs a converse. The form consistent with everything above is

$$
(D+R)^\perp=\mathrm{gridTests}+\mathbb QP_\sigma ,
$$

with the last term present only if an automorphism of order two exists. For a graph with trivial automorphism group it reads $p\le g$. Equivalently, every symmetric rational matrix supported on distinct nonadjacent pairs, equal on the two diagonals of every square and commuting with $A$ is a multiple of $J-I-A$, plus a four-side sum of edge weights, plus a combination of grid elements. Another form: every symmetric $M$ supported on nonadjacent pairs with $EMF=0$, total sum zero and $\mathbf 1_S^tL^{-1}(M)\mathbf 1_S=0$ for all grids $S$ equals $L(Y)$ for some $Y$ with opposite diagonal signs. No argument for it was found. With it, $m+k$ would equal $297+g$ or $298+g$ and the upper bound on $m$ would reduce to an upper bound on $g$.

The requested bound also needs $g\le22$. The [prism inequalities](../../lean/Conway99/PrismBounds.lean) `prism_balance` and `prism_grid_bound` give only $24P+45g\le22869$. The [Davis catalog](https://github.com/1337isnot1337/conway-99/blob/main/CONTENTS.md) lists a bound of 120 grids and a construction with eleven disjoint grids. Those files were not read or replayed here.

A trace estimate without grids does not reach the target. The orthogonal projections to the commutant of $A$ and to the matrices supported on nonadjacent pairs with equal diagonals have product of trace $266999/231$, from the entries $`6/11,\,9/77,\,-2/77`$ and $`4/9,\,-8/63,\,1/63`$ of the two spectral projections. This would give $\dim C\le1155$ for the dual space of [balanced dimension](balanced_dimension.md) and $m\le1088$. This estimate is an unchecked candidate. It is not in Lean.

## The targets 334 and 150

[DimensionTargets](../../lean/Conway99/DimensionTargets.lean) reduces $b\le150$ to $m\le334$. Write $n_s$ for the dimension of `screenedNegative` in [BalancedWitnesses](../../lean/Conway99/BalancedWitnesses.lean). With $k\le11$ from [`turned_kernel`](../../lean/Conway99/TurnedRank.lean) and `grid_independence`, the statements in [GridTargets](../../lean/Conway99/GridTargets.lean) are

| Statement | Content |
| --- | --- |
| `square_target_iff` | $m\le334$ if and only if $p\le36+k$ |
| `square_target_needs` | If $m\le334$ then $g+n_s+p_0\le48$. |
| `square_target_grids` | If $m\le334$ then $g\le48$. |
| `balanced_target_needs` | If $b\le150$ then $g+n_s+2p_0+s\le106$. |
| `square_target_of` | If $p\le g$ and $g\le36$ then $m\le334$. |

Neither target holds for a graph with more grids than these counts allow. Without further hypotheses the [prism inequalities](../../lean/Conway99/PrismBounds.lean) give $24P+45g\le22869$. [`covered_limit`](../../lean/Conway99/PrismLimit.lean) gives $g\le52$ when every square lies in a prism. No upper bound on $p$ other than $m\le1120$ is available. These five statements compiled with the three standard axioms and passed the independent kernel. They are arithmetic consequences of statements reviewed earlier and had no separate statement review.

One further reduction was examined on paper. For $X$ in the period space the edge values of $AX$ have the form $\lambda_T+\mu_i+\mu_j$ with zero row sums, and such functions form a space of dimension 230. Hence $p\le230+\kappa$, where $\kappa$ counts the commuting matrices with equal diagonals supported on nonadjacent pairs for which $AX$ vanishes on edges. In the graph on 243 vertices $\kappa=704$ of the 3025. No bound on $\kappa$ is known for the present parameters.

## Prior work

The search covered the visible part of [Zhang's progress listing](https://github.com/mxym/math/tree/main/research/conway-99/progress), which GitHub truncates at 1000 entries, the Davis catalog above, the [Davis and Codex transport results](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/conway-99-transport) and the [balanced axes note](https://github.com/mxym/math/blob/main/research/conway-99/progress/2026-12-29-native-22-balanced/README.md). No listed item relates the number of grids to these dimensions. The registries of the project rules were not searched for this statement. Priority is unverified.

## Verification

The twelve statements below reported only `propext`, `Classical.choice` and `Quot.sound`. The independent kernel accepted their joint export. A reader who had not seen the proofs translated all twelve and compared the ten in the table with the descriptions above. The auxiliary statements `grid_excess` and `grid_strict` were translated only.

```sh
lake build Conway99.GridPeriods
roots=(grid_dimension grid_excess grid_outside grid_strict grid_square_sum grid_rank
  grid_count_bound grid_square_lower grid_period grid_balanced grid_hundred square_grid_cap)
{
  printf 'import Conway99.GridPeriods\n'
  printf '#print axioms Conway99.Correspondence.%s\n' "${roots[@]}"
} | lake env lean -j1 --stdin
export_path=$(mktemp)
lake env leanexport Conway99.GridPeriods -- "${roots[@]/#/Conway99.Correspondence.}" > "$export_path"
lake env leanchecker-paranoid --from-export "$export_path"
cd conway-99
uv run --no-project --with numpy --with scipy python experiments/sister_dimensions.py
uv run --no-project --with numpy --with scipy python experiments/sister_dimensions.py --grids
uv run --no-project --with numpy --with scipy --with igraph python experiments/sister_dimensions.py --squares --involutions
```

The modules are built through the `Conway99.+` glob. They are not yet listed in [Conway99.lean](../../lean/Conway99.lean), [Audit.lean](../../lean/Conway99/Audit.lean) or [PROOF.md](../../PROOF.md), which other work was editing at the time.
