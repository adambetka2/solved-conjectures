# Cuts on vertex pairs

## Question on 30 December 2026

Keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) and the [locked statement](../lean/Conway99/MathlibStatement.lean), including asymmetric graphs. [Brouwer](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html) lists the parameters as undecided. For every finite graph $G$ with Mathlib parameters $99,14,1,2$ seek
```math
450\le m\le550,\qquad m=\dim_{\mathbb Q}\mathrm{squareSpace}(G).
```
A contradiction between bounds on this dimension would settle the negative answer. The method here is to recover $m-231$ as the dimension of a space defined without square signs or a commutation equation. The further aim is to bound that dimension from the combinatorics of the cuts. The [literature record](literature_status.md#before-starting-work) covers the original problem.

## The matrix

Index rows and columns by the 4851 unordered pairs of vertices. For a pair $ij$, remove $i,j$ and put a vertex on the left if it is adjacent to exactly one of $i,j$. Put the remaining vertices on the right. The sides have sizes 24 and 73 for **every** pair. Indeed on an edge the endpoints have 13 neighbors each after removal with one in common. On a nonedge the counts are 14 and two.

Let $Z_{ij,kl}=1$ if $kl$ crosses this cut and zero otherwise. Equivalently, the pairs are disjoint and the number of edges between them is odd. This makes $Z$ symmetric with row sum 1752. Put
```math
\Gamma=Z+6P,\qquad (PX)_{ij}=A_{ij}X_{ij}
```
where $A$ denotes adjacency. Pair coordinates are stored as symmetric matrices $X$ with zero diagonal.

Let $R=I+2A$ and let $L$ be the space of such $X$ with zero row sums, zero sums on the edges of every triangle, and $XR$ zero on the diagonal and all edges. The equalities over the rationals are
```math
\dim(L\cap\ker(\Gamma-33I))+231=m,\qquad
L\cap\ker(\Gamma+32I)=\mathrm{quietPeriods}(G).
```
In particular 219 and 319 are the two targets on the first dimension. A bound of 319 on the unrestricted multiplicity of 33 would suffice for the upper target. A bound of 218 would give $m<450$. The second equality gives another test for $m\le550$ via the [quiet-period bound](archive/period_split.md#quiet-periods) if the multiplicity of $-32$ were at most 22. These numerical premises remain open.

## Why the cuts give these two numbers

The [type-II matrix literature](https://arxiv.org/pdf/0707.1836) studies ratios of columns. Here the relevant vectors are entrywise products. No theorem about type-II matrices is needed. Let $r_i=Re_i$, $s_i=r_i-\mathbf 1$. For $i\ne j$ put $v_{ij}=s_i\circ s_j$. This vector is zero at the two endpoints, $-1$ on the left of the cut and $+1$ on the right. For any symmetric, centered, zero-diagonal $X$, subtract the evaluations of its quadratic form on $v_{ij}$ and on the indicator of the remaining vertices to obtain
```math
4(ZX)_{ij}=2X_{ij}-v_{ij}^{t}Xv_{ij}.
```
The vector $r_i\circ r_j$ is $4(e_u+e_v)$ for a nonedge with common neighbors $u,v$. It is $2(e_i+e_j)+4e_k$ on an edge in a triangle with $k$. For $X\in L$, its pairing through $X$ with $r_i+r_j$ vanishes by the support condition on $XR$. Also $RXR$ has zero diagonal. The triangle equation simplifies the remaining quadratic form on edges.

Define $\tau$ on pair coordinates to exchange the two diagonals of each square and negate the edge entries. The resulting identity for $X\in L$ is
```math
2\Gamma X=X-16\tau X-RXR.
```
Since $R^2=49I+8J$, the map $\rho X=RXR/49$ is an isometry on centered matrices. The signed permutation $\tau$ is an isometry on all pair coordinates. At eigenvalue $(1+65t)/2$ for $t=\pm1$ the equation gives
```math
49\rho X+16\tau X=-65tX.
```
Equality in the triangle inequality forces $\rho X=\tau X=-tX$. The formal proof works over $\mathbb Q$ by cancellation on the two diagonals and the positive definite coordinate pairing. Conversely these two equations suffice. Multiplying by $R$ on the right gives $RX=-tXR$ on centered matrices.

For $t=-1$ this gives equal square entries, zero edge entries and commutation with $A$. The local condition now gives $XA=0$ on edges, exactly the [quiet-period equations](archive/period_split.md#quiet-periods). Conversely quiet periods are centered and satisfy every condition.

## Why the difference is 231

For $t=1$ the global equations say $AX+XA+X=0$ and $X_{ij}=-X_{uv}$ on every square. First allow edge entries and drop the conditions in $L$, retaining symmetry. The resulting space $D$ is `extendedSquares G ⊓ mixed G`. It has dimension $m+364$ by the [edge extension](../lean/Conway99/ResidueSections.lean) and [dimension formula](../lean/Conway99/BalancedMargins.lean). Its elements already have zero diagonal, zero row sums and zero triangle sums.

On $D$ take the edge entries of $[A,X]=-XR$. This gives a skew edge matrix with zero row sums. Indeed $[A,X]R=-49X$ and both $X$ and $[A,X]$ have zero diagonal. The remaining conditions in $L$ say that this edge restriction vanishes.

The restriction has rank 595. The skew edge matrices $W$ with zero row sums have dimension 595 and $[A,W]\in D$. If $[A,[A,W]]$ vanishes on edges then it is orthogonal to $W$. Moving $[A,\cdot]$ across the coordinate pairing gives $[A,W]=0$. The [skew commutant theorem](../lean/Conway99/SkewCommutant.lean) gives $W=0$. Hence the kernel dimension is $m+364-595=m-231$.

## Verification

The build `lake build +Conway99.PairCutRank` succeeded. The 63 theorem and lemma declarations in the following modules reported only `propext`, `Classical.choice` and `Quot.sound`. A joint `leanexport` replay using `leanchecker-paranoid --from-export` succeeded. A reader who had not seen the proofs translated the compiled definitions and the nine principal statements. The formal condition uses $XR$ in place of $RX$, which is equivalent by transposition.

- [PairCutForms](../lean/Conway99/PairCutForms.lean), [PairCutFrame](../lean/Conway99/PairCutFrame.lean) and [PairCutProducts](../lean/Conway99/PairCutProducts.lean) define the cut operator and the local conditions. `pairCut_far` and `pairCut_edge` give the two kinds of entries.
- [PairCutPairing](../lean/Conway99/PairCutPairing.lean) and [PairCutReflection](../lean/Conway99/PairCutReflection.lean) prove `pairCut_reflection` and `pairCut_positive_iff`.
- [PairCutQuiet](../lean/Conway99/PairCutQuiet.lean) proves `pairCut_quiet_exact` and `pairCut_quiet_bound`.
- [PairCutExtensions](../lean/Conway99/PairCutExtensions.lean) and [PairCutRank](../lean/Conway99/PairCutRank.lean) prove `pairCut_positive_eq`, `pairCut_probe_rank`, `pairCut_dimension`, `pairCut_targets` and `pairCut_upper`.

## Fixed examples

For degree $k$ with the other local parameters unchanged the same cut formula gives eigenvalues $2k+5$ and $-2k-4$. In the eight [published examples on 243 vertices](archive/observation_budget.md#test-on-eight-graphs) these are 49 and $-48$. Test the **whole** pair space, imposing the local conditions only afterwards. These computations use exact finite field operations outside Lean. They make no assertion about rational multiplicities or about any graph on 99 vertices.

| Graph | 49 | $-48$ | Combined at 97 | Lost on imposing $L$ at 97 |
| --- | ---: | ---: | ---: | ---: |
| G1 | 1760 | 704 | 2464 | 0 |
| G2 | 644 | 45 | 709 | 10 |
| G3 | 690 | 75 | 766 | 0 |
| G4 | 880 | 159 | 1053 | 14 |
| G5 | 646 | 120 | 766 | 0 |
| G6 | 413 | 5 | 418 | 0 |
| G7 | 359 | 6 | 365 | 0 |
| G8 | 436 | 13 | 449 | 0 |

The first two columns agree at 65539 and 65521. Every eigenvector there satisfies the local conditions and the corresponding adjacency equation. The analogue of skew commutant rigidity cannot be assumed for this parameter set, so subtracting the number of triangles from the square dimension need not give the first column.

The two eigenvalues agree in characteristic 97. G2 and G4 have additional vectors violating local conditions. G2 and G3 have 10 and 1 additional dimensions respectively even after those conditions are imposed, relative to the sum of the first two columns. Thus the merged eigenspace can include new modular solutions.

From `experiments/` run the [diagnostic](../experiments/pair_cuts.py) with each of `65539`, `65521` and `97` in place of `p`.

```sh
uv run --no-project --with python-flint --with numpy --with scipy python -B pair_cuts.py 1 2 3 4 5 6 7 8 --prime p
```

The calculation splits by characters of a given translation subgroup using the [existing character routine](../experiments/square_lifts.py). Small blocks use FLINT. Larger blocks use the shared [blocked elimination](../experiments/square_residues.py), with exact integer products in the available mantissa and reduction at every block. Each kernel was checked against its input equations. For the larger blocks the input was rebuilt to do this. That routine was also checked for rank and kernel against FLINT on rectangular matrices over the fields of orders 3, 13, 97, 1201 and 65539.

## Columns on a square

The goal is to control the dimension left after pinning the four vertex columns of a square to zero in the **positive** cut eigenspace with the local conditions. It would suffice for the upper target if the remaining dimension were at most 40 at one square. For the lower target it would suffice if at one three-vertex path the column rank came within three of the bound below.

The diagnostic with `--columns` uses the first square of each fixed example in its stored order and then the third vertices of its four sides, in cyclic order. These are ranks on the full positive eigenspace in characteristic 65539.

| Graph | One vertex | Edge | Path | Square | Square with tips |
| --- | ---: | ---: | ---: | ---: | ---: |
| G1 | 219 | 417 | 614 | 789 | 1300 |
| G2 | 218 | 348 | 528 | 612 | 620 |
| G3 | 219 | 406 | 603 | 690 | 690 |
| G4 | 219 | 417 | 614 | 791 | 880 |
| G5 | 219 | 417 | 599 | 632 | 632 |
| G6 | 219 | 413 | 413 | 413 | 413 |
| G7 | 219 | 359 | 359 | 359 | 359 |
| G8 | 219 | 417 | 436 | 436 | 436 |

G5 retains 14 directions even with all eight columns prescribed as zero. Neither one edge nor one square always suffices for those parameters. No estimate for an arbitrary graph on 99 vertices follows from these examples.

## The four column bounds

Work over $\mathbb Q$ in $F_{33}=L\cap\ker(\Gamma-33I)$ for any graph with the 99-vertex parameters. For $S\subseteq V$ let $r(S)$ be the rank of the restriction $X\mapsto X_{S,V}$ and $K(S)$ its kernel in $F_{33}$. Rows and columns have the same information because the matrices are symmetric. For **every** square $i,u,j,v$ in cyclic order we have the following bounds.

| Vertices | Additional coordinates at most | Total rank at most |
| --- | ---: | ---: |
| $i$ | 83 | 83 |
| $i,u$ | 70 | 153 |
| $i,u,j$ | 69 | 222 |
| $i,u,j,v$ | 57 | 279 |

In particular $`r(\{i,u,j\})\ge219`$ suffices for $450\le m$. Also $`\dim K(\{i,u,j,v\})\le40`$ suffices for $m\le550$. A shortfall of at least $`4+\dim K(\{i,u,j\})`$ from 222 on a path implies $m<450$. No hypothesis here about attaining a rank or bounding a kernel is established. The first two tests may use different squares.

For the additional coordinate counts, pin the previous rows to zero. At the new vertex $x$ keep the entries indexed by its 84 nonneighbors $O_x$. These entries sum to zero. Write $U_y=O_x\cap N(y)$ and $H_y=\sum_{z\in U_y}X_{xz}$. Every $y\ne x$ gives 12 sites. For any two different labels $y,t$ we have $|U_y\cap U_t|\le2$. On a triangle $xab$ the two equations
```math
X_{xa}+2X_{xb}=-2H_a,\qquad X_{xb}+2X_{xa}=-2H_b
```
recover both edge entries from the retained data.

If a neighbor $a$ of $x$ is pinned, all sites of $U_a$ carry zero by the opposite signs on squares. Both edges $xa,xb$ vanish, so $H_b=0$ at the mate $b$ of $a$. A pinned nonneighbor $p$ with common neighbors $a,c$ gives the equation $H_p+X_{xa}+X_{xc}=0$ by the mixed equation. Two pinned neighbors $a,c$ on different triangles through $x$ remove 23 sites in all since the two sets intersect in precisely the opposite corner.

These tests remove independent coordinates. For the last two readings, mark the two common neighbors of $x,p$, their mates and $p$. For each sum being used, pick a site in its set outside every other marked set. Each of the other sets excludes at most two of the twelve sites. Also pick one site outside every marked set for the total. If the remaining entries are zero, the mate sums and the equation at $p$ force each picked entry to vanish, and the total forces the last one. At the third step only one common neighbor has been pinned. At the unpinned common neighbor and its mate there are no picked sites, so both relevant edge entries vanish by the two equations above. The first and second readings need zero and two marked sets respectively. This gives
```math
84-1,\qquad 84-12-2,\qquad 84-12-3,\qquad 84-23-4.
```

The proofs are in [PairCutSites](../lean/Conway99/PairCutSites.lean), [PairCutRows](../lean/Conway99/PairCutRows.lean), [PairCutRemoval](../lean/Conway99/PairCutRemoval.lean), [PairCutFirst](../lean/Conway99/PairCutFirst.lean), [PairCutClosure](../lean/Conway99/PairCutClosure.lean) and [PairCutColumns](../lean/Conway99/PairCutColumns.lean). The four rank bounds are `pairCut_read_first`, `pairCut_read_edge`, `pairCut_read_path` and `pairCut_read_square`. The implications are `pairCut_path_test`, `pairCut_square_test` and `pairCut_path_cross`.

The build `lake build +Conway99.PairCutColumns` succeeded. The 34 additional lemmas and theorems use only `propext`, `Classical.choice` and `Quot.sound`. A joint export passed a separate local default kernel replay, and a fresh reader checked the compiled definitions and the twelve main statements against the column bounds.

## A fifth column

For a pin set $S$, a vertex $x$ and $`r\in\{3,-4\}`$ use
```math
K_r(S,x)=\{X\in K(S): AXe_x=rXe_x\}.
```
The condition includes a zero column. If $`|S\cup\{x\}|\le7`$, then
```math
\dim K(S)-\dim K_3(S,x)\le 44-|S\cup\{x\}|,\qquad
\dim K(S)-\dim K_{-4}(S,x)\le 54-|S\cup\{x\}|.
```
Consequently the existing $m\ge289$ forces at least 15 and 5 dimensions respectively at each single vertex with $S$ empty.

For a square $S$ in cyclic order $i,u,j,v$ and any $x\notin S$,
```math
m\le549+\dim K_3(S,x).
```
If $ix$ is an edge with third triangle vertex $y\notin S$ the constant falls to 548. In particular, if $m\ge551$, for **every** square and **every** vertex $x$ there are at least two independent matrices in $K_3(S,x)$. Finding even one such test with dimension at most one outside the square would suffice for the upper target.

To see the codimension bounds, restriction to any set $B$ of at most seven vertices is onto in each eigenspace. For $i\in B$, each other marked vertex rules out exactly two of the fourteen neighbors of $i$ by excluding itself and its neighbors. This leaves a vertex $y$ outside $B$ adjacent only to $i$ among $B$. Each of the other marks rules out at most thirteen of the 84 nonneighbors of $i$, leaving $z$ outside $B$ adjacent to none of $B$. For $r+s=-1$ and $rs=-12$,
```math
(A-rI)(e_y-e_z)
```
is an $s$-eigenvector restricting to the coordinate vector at $i$. Now $(A-rI)Xe_x$ belongs to that eigenspace because the columns are centered. It vanishes on $S$ by the mixed equation, and at $x$ by the local condition. In the case of the extra triangle vertex $y$, the zero row at $i$ and the triangle sum give $X_{xy}=0$, hence also $(AX)_{yx}=0$ by the local equation.

There is a different restriction when $x$ is the third vertex of the side $iu$. In $K_3(S,x)$ the column $Xe_x$ is supported entirely outside the closed neighborhood of $`T=\{x,i,u\}`$. In fact it vanishes on $N[x]$ since $(I+2A)Xe_x=7Xe_x$ and the left side vanishes there. For each of $i,u$, the remaining neighbors give zero by the opposite signs on squares. By the [outer eigenspace calculation](archive/outer_modes.md) the allowed space for the column has dimension 18. The exact split is
```math
\dim K_3(S,x)=\dim K(S\cup\{x\})+\dim\{Xe_x:X\in K_3(S,x)\}.
```
Thus $`m\le567+\dim K(S\cup\{x\})`$. If the five full columns determine the matrix and $m\ge551$, between two and eighteen independent **nonzero columns** survive in the last summand. Neither injectivity nor the needed small dimension of the pure-column space follows from this argument.

The proofs are in [PairCutPoints](../lean/Conway99/PairCutPoints.lean), [PairCutModes](../lean/Conway99/PairCutModes.lean), [PairCutFifth](../lean/Conway99/PairCutFifth.lean) and [PairCutTips](../lean/Conway99/PairCutTips.lean). See `pairCut_point_modes`, `pairCut_modes_at`, `pairCut_point_witnesses`, `pairCut_fifth_cost`, `pairCut_mate_cost`, `pairCut_pure_support`, `pairCut_tip_rank` and `pairCut_pure_split`. The build `lake build +Conway99.PairCutTips` succeeded. All 21 additional statements use only `propext`, `Classical.choice` and `Quot.sound`. A joint export passed a separate local default kernel replay. A reader who had not seen the proof checked the compiled definitions and the fifteen principal statements.
