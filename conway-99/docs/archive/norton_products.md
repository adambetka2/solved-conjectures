# Products on both eigenspaces

## Question on 30 December 2026

Keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) and the [locked statement](../../lean/Conway99/MathlibStatement.lean), including asymmetric graphs. [Brouwer's table](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html) lists the parameters as undecided. See also the [literature record](../literature_status.md#before-starting-work). For every finite graph with Mathlib parameters $99,14,1,2$ seek $450\le m\le550$ for $m=\dim_{\mathbb Q}\mathrm{squareSpace}(G)$. Ultimately a strict crossing on this same dimension would rule out the graph.

For $A$ the adjacency matrix put $P=A+4I$ and $Q=A-3I$. Write $v\circ w$ for the entrywise product. The motivation is [Terwilliger's definition of the Norton product](https://arxiv.org/pdf/2006.04997#page=4), which projects an entrywise product back to an eigenspace. Here the two factors use different eigenspaces and the input vectors retain their constant components.

On the space of symmetric mixed matrices $X$ over $\mathbb Q$ with $AX+XA+X=0$, let $B=PX/7$. Its columns are in the $3$-eigenspace and its rows in the $-4$-eigenspace. The proposed map is
```math
 \mathcal N(X)_{ij}
 = (e_i+e_j)^t B(e_i+e_j)
   +(Pe_i\circ Pe_j)^t B(Qe_i\circ Qe_j).
```
The initial statement to verify is $\dim\ker\mathcal N=m$, or equivalently $\mathop{\mathrm{rank}}\mathcal N+m=2376$. The plan is to identify the kernel by an invertible linear change inside the extended square space, using the [edge commutator](../pair_cuts.md#why-the-difference-is-231). The two targets require $\mathop{\mathrm{rank}}\mathcal N\le1926$ and $\mathop{\mathrm{rank}}\mathcal N\ge1826$ respectively. A rank of at least 1927 would put $m$ below 450.

## The change of coordinates

Write $Z=AX-XA$ and $Z_e$ for its restriction to edges, extended by zero. The [mixed block](../../lean/Conway99/NortonBlock.lean) satisfies
```math
B+B^t=X,\quad AB=3B,\quad BA=-4B,\quad Z=14B-7X .
```
Let $D$ be the space of mixed symmetric matrices taking opposite values on square diagonals, allowing edge entries. Each $X\in D$ has zero diagonal and the three values along each triangle sum to zero. Moreover $Z_e$ has zero row sums and $[A,Z_e]\in D$ by the [edge commutator results](../pair_cuts.md#why-the-difference-is-231).

For any rational $c>0$ the linear map
```math
T_c(X)=cX+[A,Z_e]
```
is an automorphism of $D$. Indeed the coordinate inner product of $T_c(X)$ with $X$ is $`c\|X\|^2+\|Z_e\|^2`$. This gives injectivity and then surjectivity in finite dimension. Only $c=23$ is needed here.

For $i=j$ the two products in $\mathcal N$ are $Ae_i+16e_i$ and $Ae_i+9e_i$. The two eigenvalues on $B$ give
```math
2\mathcal N(X)_{ii}=(4+19\cdot5)X_{ii}=99X_{ii}.
```
After setting the diagonal to zero, suppose $i,j$ are opposite vertices of a square whose other vertices are $u,v$. Both products are $e_u+e_v$. Hence $`\mathcal N(X)_{ij}=X_{ij}+X_{uv}`$. The diagonal and nonedge equations together specify $D$ inside the mixed space.

On a triangle $ijk$, the two products for the edge $ij$ are $4(e_i+e_j)+e_k$ and $-3(e_i+e_j)+e_k$. Put $U=B_{ik}+B_{jk}$ and $V=B_{ki}+B_{kj}$. Then $U+V=-X_{ij}$ and $7(V-U)=Z_{ki}+Z_{kj}$. Therefore
```math
2\mathcal N(X)_{ij}=2(-11X_{ij}+4U-3V)
 = -23X_{ij}-Z_{ki}-Z_{kj}=-T_{23}(X)_{ij}.
```
The last equality uses the unique common neighbor of an adjacent pair. Thus $X$ belongs to the kernel precisely when $X\in D$ and $T_{23}(X)\in\mathrm{squareSpace}(G)$. The automorphism identifies the whole kernel with the original rational square space. The matrices in the two spaces can have different entries on edges.

## Verification

The build `lake build +Conway99.NortonDimension` succeeded. All 34 lemma and theorem declarations used only `propext`, `Classical.choice` and `Quot.sound`. A joint `leanexport` replay with `leanchecker-paranoid --from-export` succeeded. An independent reader translated the compiled definitions and the 13 principal statements without reading their proofs. No discrepancy was found.

- [Block](../../lean/Conway99/NortonBlock.lean), [Products](../../lean/Conway99/NortonProducts.lean) and [Values](../../lean/Conway99/NortonValues.lean) give `norton_left`, `norton_right`, `norton_symmetrize`, `norton_joint_diagonal` and `norton_joint_far`.
- [Change](../../lean/Conway99/NortonChange.lean) and [Edges](../../lean/Conway99/NortonEdges.lean) give `norton_change_injective`, `norton_change_onto` and `norton_joint_edge`.
- [Kernel](../../lean/Conway99/NortonKernel.lean) and [Dimension](../../lean/Conway99/NortonDimension.lean) give `norton_kernel_iff`, `norton_square_image`, `norton_dimension`, `norton_rank` and `norton_targets`. The ranks 1826 and 1926 remain targets.

## A product equation that retains the original matrices

Write $R=I+2A$ and $J=\mathbf1\mathbf1^t$. For a rational parameter $t$ set
```math
 G_t=R+(t/7)J,\qquad H_t=R-(t/7)J,\qquad
 \mathcal P_t(X)_{ij}
 = (G_te_i\circ G_te_j)^t B (H_te_i\circ H_te_j).
```
Here $B=(A+4I)X/7$ as before. The next target is
```math
 \ker(\mathcal P_4|_{\mathrm{mixed}})=
 \ker(\mathcal P_{-4}|_{\mathrm{mixed}})=\mathrm{squareSpace}(G).
```
This formulation would permit studying the coordinatewise products of two spaces of symmetric matrices. For $B=fg^t$ the output factors into the entrywise product of $G_t\mathop{\mathrm{diag}}(f)G_t$ and $H_t\mathop{\mathrm{diag}}(g)H_t$.

## Where the dimension changes

For the two eigenspaces $E,F$ at $3,-4$, respectively, let $\mathcal S_t$ be the span, for all $f\in E,\ g\in F$, of
```math
 (G_t\mathop{\mathrm{diag}}(f)G_t)\circ
 (H_t\mathop{\mathrm{diag}}(g)H_t).
```
All spaces and parameters are rational. The dimension is exactly
```math
 \dim\mathcal S_t=
 \begin{cases}
  2376-m & t=4\text{ or }-4,\\
  2376 & t\notin\{-10,-13/2,-4,-2,2,4,15/2\}.
 \end{cases}
```
The theorem leaves five parameters untreated. For $t=\pm4$ either choice gives the same dimension, with the **original** square space as kernel on symmetric mixed matrices. Neither case gives either requested numerical estimate yet.

In detail, put $r_i=Re_i$ and $w_{ij}=r_i\circ r_j+t(e_i+e_j)$. Centering and $RB=7B$, $BR=-7B$ give
```math
2\mathcal P_t(X)_{ij}=w_{ij}^t X w_{ij}.
```
For $i=j$ the row is $4Ae_i+(1+2t)e_i$. Consequently
```math
 2\mathcal P_t(X)_{ii}=(13+2t)(2t-15)X_{ii}.
```
When the output is zero this kills the input diagonal except at $-13/2$ and $15/2$. Next, with zero diagonal and $ijk$ a triangle, the row is $(t+2)(e_i+e_j)+4e_k$. Hence
```math
\mathcal P_t(X)_{ij}=(t+2)\big((t+2)X_{ij}+4(X_{ik}+X_{jk})\big).
```
The three equations on that triangle force all three entries to vanish except at $-2,2,-10$. Finally, with the diagonal and edge entries zero, for opposite pairs $ij,uv$ the row is $t(e_i+e_j)+4(e_u+e_v)$. This gives
```math
\mathcal P_t(X)_{ij}=t^2X_{ij}+16X_{uv}.
```
Adding the two zero equations for a square and using $t^2+16>0$ gives the opposed signs. In fact on the square space $\mathcal P_t(X)=(t^2-16)X$ for **every** $t$.

For $f\in E$, $g\in F$ let $X=fg^t+gf^t$. These matrices span the mixed space and $B=fg^t$ on such a generator. Thus the image of $\mathcal P_t$ is exactly $\mathcal S_t$.

## Verification of the product equation

The build `lake build +Conway99.NortonSpan` succeeded. The additional 32 lemma and theorem declarations used only `propext`, `Classical.choice` and `Quot.sound`. A joint `leanexport` replay with `leanchecker-paranoid --from-export` succeeded. A separate reader compared the compiled definitions and the 14 principal statements with this question and found no discrepancy.

- [Masks](../../lean/Conway99/NortonMasks.lean), [Rows](../../lean/Conway99/NortonRows.lean) and [Entries](../../lean/Conway99/NortonEntries.lean) give the row formula and the three entry formulas.
- [Regular](../../lean/Conway99/NortonRegular.lean) and [Schur](../../lean/Conway99/NortonSchur.lean) give `norton_schur_action`, `norton_schur_iff`, `norton_schur_exact`, `norton_schur_injective` and `norton_schur_rank`.
- [Tables](../../lean/Conway99/NortonTables.lean) and [Span](../../lean/Conway99/NortonSpan.lean) give `norton_tensor_product`, `norton_tensor_sum`, `norton_span_eq`, `norton_span_rank` and `norton_span_full`.

## The other parameters

The next target is to classify the five remaining values. Test whether the kernel on the mixed space is precisely `edgeKernel` at $t=\pm2$ and zero at $t=-13/2,15/2,-10$. For the first two diagonal exceptions the intended replacement for the diagonal equation is the row sum of the output. For $t=-2$ and $-10$ use the orthogonality obtained by pairing $AX+XA+X$ with the edge part of $X$. A classification could distinguish the two contributions $m$ and $k$ in the rational dimension identity from a single family of product spaces.

## Full rational classification

Let $k=\dim_{\mathbb Q}\mathrm{edgeKernel}(G)$. For every rational $t$ one has
```math
 \boxed{\dim\mathcal S_t =
 \begin{cases}
 2376-m & t=\pm4,\\
 2376-k & t=\pm2,\\
 2376 & \text{otherwise}.
 \end{cases}}
```
The space at $t=\pm4$ has zero intersection with the original square space. On the square space the map acts by $t^2-16$, and on the edge kernel by $t^2-4$. Consequently the original square space lies in the product span at every other parameter. Knowing where the drops occur leaves their sizes to be bounded.

### Recovering the diagonal

Write $d=\mathop{\mathrm{diag}}(B)$. Then
```math
 G_tH_t=49I+(8-99t^2/49)J,\qquad G_t B H_t=-49 B.
```
The row sums of $\mathcal P_t(X)$ are the diagonal of $G_t(B\circ(G_tH_t))H_t$. Substitution gives
```math
 \mathcal P_t(X)\mathbf1=
 \big(196A+(99t^2-343)I-t^2J\big)d .
```
On constants, the $3$-space and the $-4$-space the factors are $2401$, $99t^2+245$ and $99t^2-1127$, respectively. The last cannot vanish over $\mathbb Q$ since $1127/99$ is not a rational square. Thus zero row sums are equivalent to $d=0$ at every rational parameter, including $-13/2$ and $15/2$.

### Recovering the edge part

Suppose $\mathcal P_t(X)=0$ and $t^2\ne16$. Write $C$ for the part of $X$ on edges, $Y=X-C$, $L(C)=AC+CA+C$. For opposite pairs $ij,uv$ one has
```math
 0=t^2 X_{ij}+16 X_{uv}+4t L(C)_{ij},
```
where $`L(C)_{ij}`$ is the sum of the four side weights and so agrees at $uv$. Subtraction gives $`X_{ij}=X_{uv}`$. Pair with $Y$ and use $\langle X,L(C)\rangle=\langle L(X),C\rangle=0$ to obtain
```math
 (t^2+16)\langle Y,Y\rangle=4t\langle C,L(C)\rangle .
```
At any edge $L(C)$ is the sum of the three edge values on its triangle, so the last pairing is twice the sum of the squares of the triangle sums. This kills $Y$ when $t\le0$. When $t>0$, summing the three edge equations above on each triangle gives $(t+2)(t+10)$ times its edge sum, hence the pairing vanishes and again $Y=0$.

Thus only the edge kernel can remain. On it $L(C)=0$, so the square equations vanish at every parameter. On edges $\mathcal P_t$ acts by $t^2-4$, giving the other two cases of the formula. Finally at $t^2=16$ an output lying in the original square space is centered, so the input diagonal vanishes by the row sum criterion. The two outputs on each square then agree by the same four-side formula. Opposed signs force them both to vanish.

### Verification of the classification

The build `lake build +Conway99.NortonRank` succeeded. The additional 35 lemmas and theorems use only `propext`, `Classical.choice` and `Quot.sound`. A joint `leanexport` replay with `leanchecker-paranoid --from-export` succeeded. A third independent reader translated the compiled definitions and the 11 main statements. The statements matched the targets for all five remaining parameters.

- [Contraction](../../lean/Conway99/NortonContraction.lean), [Sums](../../lean/Conway99/NortonSums.lean) and [Coefficient](../../lean/Conway99/NortonCoefficient.lean) give `norton_mask_pair`, `norton_sum_vector`, `norton_coefficient_kernel` and `norton_row_criterion`.
- [Triangle](../../lean/Conway99/NortonTriangle.lean), [Sides](../../lean/Conway99/NortonSides.lean) and [Support](../../lean/Conway99/NortonSupport.lean) give `norton_sides_pair`, `norton_schur_close` and `norton_edge_action`.
- [Rank](../../lean/Conway99/NortonRank.lean) gives `norton_edge_exact`, `norton_generic_exact`, `norton_rank_formula` and `norton_square_disjoint`.

## How much the product images overlap

The following is a dimension calculation on paper. Its purpose is to test the use of the full family of product images. The preceding rank formula alone does not determine the rank of their sum.

Write $\mathcal P_t=C_0+tC_1+t^2C_2$ on the mixed space $U$ of dimension 2376. For $X\in U$ let $d$ be its diagonal, $b$ its edge part, $D=\mathop{\mathrm{diag}}(d)$ and let $T$ extend the sum on each triangle to its three edges, with all other entries zero. Directly from the vector $w_{ij}$ above,
```math
 C_2X=X+\tfrac12(d\mathbf 1^t+\mathbf 1 d^t),\qquad C_1X=4L(b+D/2).
```
Indeed, the linear coefficient is $-2d_i$ on the diagonal, $4T_{ij}+2(d_i+d_j)$ on edges and four times the side sum on opposite diagonals. The row sums of $b$ are $-d/2$ by the diagonal of $L(X)=0$. Thus $C_1X$ is centered and orthogonal to the mixed space by self-adjointness of $L$. In particular $\mathop{\mathrm{im}} C_1$ and $\mathop{\mathrm{im}} C_2$ are orthogonal. Centered compression recovers $X$ from $C_2X$. The sum of the edge weights of $X$ is zero, since its diagonal sums to zero. Hence $c=\mathop{\mathrm{rank}} C_1\le 692-k$ by factoring through those weights and removing the edge kernel.

Let $D^+$ consist of mixed, zero-diagonal matrices with zero triangle sums and **equal** far entries on each square. Edges may be nonzero. Put $a=\dim D^+$. Then
```math
 \dim(\mathop{\mathrm{im}} C_0\cap\mathop{\mathrm{im}} C_2)=m+a .
```

To see this, suppose $C_0X=C_2Y$. The diagonal gives $d_Y=-195d_X/4$ and the row sums give $99d_Y=(196A-343I)d_X$. Neither eigenvalue $3,-4$ admits these two equations on a nonzero component. Thus $X,Y$ have zero diagonal. The edge part of $Y$ is $-4b+8T$, with triangle sums $20T$. On far pairs $Y$ is $16$ times the exchange of the two diagonals of $X$. For a far matrix, exchanging the diagonals preserves the edge part of $L$, because at each edge the matching on the remaining twelve neighbors interchanges the two sums. Now $L(Y)$ on edges is $(20-16)T$. This forces $T=0$.

The mixed matrix $X^+=(16X+Y)/32$ belongs to $D^+$, with edge part $3b/8$. The other summand $X^-=X-X^+$ has opposite far entries and edge part $5b/8$. Conversely, given $X^+\in D^+$, its edge part has zero vertex and triangle sums. The [edge section](edge_rank.md) supplies $X^-$ mixed with opposite far entries and edge part $5/3$ times that of $X^+$. Then $X=X^++X^-$ and $Y=16(X^+-X^-)$ satisfy the equation. For each fixed $X^+$ the freedom in $X^-$ is exactly the square space. Use the injectivity of $C_0$ to conclude.

Let $u$ be the dimension of $\mathop{\mathrm{im}} C_1\cap(\mathop{\mathrm{im}} C_0+\mathop{\mathrm{im}} C_2)$ and let $d_*$ be the codimension of the sum of all three images among symmetric matrices. The latter sum is also the sum of all $\mathop{\mathrm{im}}\mathcal P_t$, by interpolation. Therefore
```math
 m = c-198+d_*-a-u .
```
For instance, $`d_*\le56+k+a+u`$ suffices for $m\le550$. Estimating $`d_*`$ without subtracting $a+u$ discards potentially large contributions.

### Fixed examples

[The diagnostic](https://github.com/adambetka2/solved-conjectures/blob/fcdbcdca1660c17cc9eb6f1bb534a7588c537b8b/conjectures/partial/conway-99-graph/experiments/norton_products.py) uses the seven published [examples](observation_budget.md) for which the translation group in the implementation has order at least 27. It works over prime fields containing a nontrivial cube root of unity. Each character block uses one representative of every orbit on unordered pairs including the diagonal. The three arrays are the coefficients of the product map in bases of the two eigenspaces. The linear coefficient factors through restriction to the diagonal and edges. The program checks the rank of the selected columns against the full linear coefficient. For these parameters the dimension of the mixed space is 14520 and the symmetric target has dimension 29646.

| Graph | $m$ | $c$ | $d_*$ | $2\cdot14520-m-\mathop{\mathrm{rank}}[C_0,C_2]$ | $u$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| G7 | 1250 | 2672 | 25 | 305 | 536 |
| G6 | 1304 | 2672 | 78 | 376 | 464 |
| G8 | 1327 | 2672 | 102 | 407 | 434 |
| G5 | 1536 | 2671 | 397 | 532 | 394 |
| G3 | 1580 | 2671 | 508 | 659 | 334 |
| G4 | 1769 | 2670 | 764 | 833 | 226 |
| G1 | 2640 | 2662 | 3642 | 2948 | 110 |

Run from `experiments` with `uv run --no-project --with python-flint --with numpy --with scipy python -B norton_products.py --prime 65539 1 4 5 7 3 6 8`. Repeating with `--prime 65521` gave the same ranks in all columns. These are modular calculations outside Lean. The comparisons show why the rank of the whole span in isolation is inconclusive. In G7 there are only 25 missing dimensions in that span, but the two intersections remove another $305+536$ dimensions beyond the known square kernel. No estimate controlling the difference in the required direction at 99 vertices has been established.
