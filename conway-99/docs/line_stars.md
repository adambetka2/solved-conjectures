# Projected forms on triangles

## Question on 30 December 2026

Keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) and the [locked statement](../lean/Conway99/MathlibStatement.lean), covering every graph with Mathlib parameters $99,14,1,2$. [Brouwer's table](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html) lists the case as open. For $m$ the rational dimension of `squareSpace` the targets are $450\le m\le550$. A strict crossing would contradict existence even without symmetry. See the [literature record](literature_status.md#before-starting-work) for the comparison with previous approaches.

Use the [line Gram matrix](archive/line_rank.md) to pair projected forms on any two intersecting triangles. The model for testing a symmetric form against the entries specified by a graph is [Godsil et al., Theorem 3.7](https://arxiv.org/pdf/1512.04972#page=11). Here the graph on triangles is their intersection graph. We use its zero eigenspace and test a different restricted family of forms, so that theorem alone does not give injectivity.

For a period $X$ put $Y=3X-XA$ where $A$ is adjacency. At each vertex $x$, take the seven triangles through $x$ and read the 21 numbers
```math
   \chi_T^t Y\chi_U \qquad(T\ne U,\ x\in T\cap U).
```
Here $\chi_T$ is the indicator column. On the [closed periods](archive/rational_surfaces.md) require zero row sums in each symmetric array with diagonal set to zero. The proposed rank bound per vertex is 14. For a finite set $S$ of vertices let $K(S)$ be the closed periods with zero readings on $S$. Seek
```math
 m+k\le396+14|S|+\dim K(S)
```
where $k$ is the edge kernel dimension. In particular, injectivity at eleven vertices would give $m\le550$. Three would give $m\le438$. On the other side the rank $r$ of the period loads plus the rank of the readings on closed periods would suffice for $m\ge450$ if the sum reaches $152+k$. The task is to determine how much of a closed period these arrays recover.

## A family of local readings

At $x$ use $`T=\{x,a,a'\}`$ as an index, where $aa'$ is one matched pair among the neighbors. Write $f=XA$ and $d_T=f_{ax}+f_{a'x}$ for a period $X$. Set the diagonal to zero and, on distinct indices, take
```math
 M_x(t)_{TU}=\chi_T^t(3X-XA)\chi_U+
    t\left(\chi_T^t X\chi_U-\tfrac15(d_T+d_U)\right).
```
Here the superscript on $\chi$ denotes transpose and the separate argument $t$ is rational. The first term evaluates a symmetric form in the $-4$ eigenspace. The triangle indicators projected there are pairwise orthogonal at each vertex by the [line Gram formula](archive/line_rank.md). The coefficient of $t$ has zero row sums even before imposing closure.

Indeed, summing the seven indicator columns at $x$ gives $(7I+A)e_x$. The form $3X-XA$ has eigenvalue $-4$ on the right, so the sum including the self entry is $-3d_T$. Removing the self entry adds $2(d_T+f_{aa'})$. The sum in the coefficient of $t$ is $d_T-(6d_T-d_T)/5=0$ since $\sum_U d_U=0$. Thus the row sum is
```math
 \sum_U M_x(t)_{TU}=2 f_{aa'}-d_T .
```
For each triangle, imposing these equations at its three vertices makes the three edge entries of $f$ equal. Hence zero row sums everywhere are equivalent to closure on the period space. This uses no covering or symmetry assumption on the graph. The labels of the pairs can be chosen independently at each vertex.

The symmetric arrays of order seven with diagonal and row sums zero have dimension 14. For instance, first specify the diagonal, subtract its contribution from the prescribed row sums leaving $b_i$, and fill the off-diagonal entries with
```math
 (b_i+b_j)/5-\big(\sum_k b_k\big)/30 .
```
This realizes all fourteen prescriptions independently in the space of dimension 28.

For any finite $U$ of vertices and rational parameter function $s$, take these readings at $t=s(x)$ on the closed periods. Write $u$ for the rank, $z$ for the kernel dimension and $r$ for the rank of the loads on all periods. The checked statements give
```math
 m+k=298+r+u+z,\qquad u\le14|U|,\qquad m+k\le396+14|U|+z .
```
In particular $r+u\ge152+k$ implies $m\ge450$, and $14|U|+z\le154+k$ implies $m\le550$. Injectivity on eleven vertices suffices for 550, and on three for 438. No such injectivity at 99 vertices has been proved.

The build `lake build +Conway99.LineStarBounds` succeeded. The 38 lemmas and theorems use only `propext`, `Classical.choice` and `Quot.sound`. A joint `leanexport` replay with `leanchecker-paranoid --from-export` succeeded. An independent reader checked the compiled definitions and the 14 principal statements.

- [Forms](../lean/Conway99/LineStarForms.lean), [Blocks](../lean/Conway99/LineStarBlocks.lean), [Margins](../lean/Conway99/LineStarMargins.lean) and [Array](../lean/Conway99/LineStarArray.lean) give `lineStarForm_eigen` and `lineStarArray_total`.
- [Closure](../lean/Conway99/LineStarClosure.lean), [Rank](../lean/Conway99/LineStarRank.lean) and [Readings](../lean/Conway99/LineStarReadings.lean) give `lineStar_closed_iff`, `lineStarMargins_rank` and `lineStarViews_rank`.
- [Bounds](../lean/Conway99/LineStarBounds.lean) gives `lineStar_balance`, `lineStar_upper`, `lineStar_lower`, `lineStar_cap`, `lineStar_eleven` and `lineStar_three`.

## Removing the edge entries

There is a special choice $t=-5$. Write
```math
 D=XA+2X,\qquad W=\mathop{\mathrm{edge}}(XA),\qquad Y=D-W .
```
Here $\mathop{\mathrm{edge}}$ retains entries on edges and puts zero elsewhere. For any period $X$, $Y$ is symmetric and far, meaning supported on distinct nonedges. If $`T=\{x,a,a'\}`$ and $`U=\{x,b,b'\}`$ then
```math
 M_x(-5)_{TU}=-(Y_{ab}+Y_{ab'}+Y_{a'b}+Y_{a'b'}).
```
On an edge $ij$ with third vertex $k$, $`(YA)_{ij}=f_{ij}-f_{ik}`$. In particular $YA$ vanishes on edges exactly for closed periods.

The map $X\mapsto Y$ is injective on the whole period space at 99 vertices. To see the arithmetic input, suppose $Y=0$. The edge matrix $W=D$ commutes with $A$. At an edge this forces equality around its triangle, and at the two diagonals of any square it forces equality on both pairs of opposite sides. Select all edges with one given value. If the selection is nonempty and proper, the existing [cut theorem](../lean/Conway99/TransportBound.lean) gives a positive number of changes across squares. Thus $W$ is constant on edges. Its row sums vanish so $W=0$. Finally $D(A-I)=10X$.

### An inverse using only the far array and edge weights

The following conditions on $Y$ and $W$ describe **exactly** the closed image. The variable $X$ does not occur in them.

1. $Y$ is symmetric and far, with $YA$ zero on edges.
2. $W$ is symmetric and supported on edges, with a common value on the three sides of each triangle.
3. $Y+W$ has zero row sums and commutes with $A$.
4. $AY+YA-2Y$ takes equal values on opposite square diagonals.

There is at most one $W$ for each such $Y$. Around the square $i,u,j,v$ its differences are specified by
```math
 2(W_{iu}-W_{vj})=(AY-YA)_{ij}+(AY-YA)_{uv}.
```
The inverse is $X=(Y+W)(A-I)/10$. For the sign condition observe that $AW+WA-2W$ on a far pair is the sum of the four side weights. Thus condition 4 gives equal values for $X$ on both diagonals. The edge equation follows from conditions 1 and 2. The defining identity recovers $W$ as the edge part of $XA$. In particular if $j$ denotes the dimension of this space of admissible $Y$, then $m+k=298+r+j$.

The build `lake build +Conway99.LineStarPotential` succeeded. All 44 further lemmas and theorems use only the same three axioms and passed a joint independent kernel replay. Another independent reader checked the definitions and the thirteen principal statements.

- [Transport](../lean/Conway99/LineStarTransport.lean), [Core](../lean/Conway99/LineStarCore.lean), [Edges](../lean/Conway99/LineStarEdges.lean) and [Pairs](../lean/Conway99/LineStarPairs.lean) give `lineStar_transport`, `lineStarCore_faithful`, `lineStarCore_closed` and `lineStarCore_cell`.
- [Lift](../lean/Conway99/LineStarLift.lean), [Recovery](../lean/Conway99/LineStarRecovery.lean), [Inverse](../lean/Conway99/LineStarInverse.lean) and [Potential](../lean/Conway99/LineStarPotential.lean) give `lineStar_lift`, `LineStarLift.inverse`, `lineStarCore_range`, `LineStarLift.unique`, `LineStarLift.transport` and `lineStarCore_interval`.

## Testing the two readings on the 243-vertex examples

Use the eight [comparison graphs](archive/observation_budget.md) at the two primes 65539 and 1000003. The parameters here are $(243,22,1,2)$. There are eleven triangles at a vertex and the array with zero row sums and diagonal has dimension 44. Let $c_x(X)$ take the sum of the four entries between the two matched pairs. Write $h_T$ for the common entry of $XA$ on triangle $T$. Test three readings on closed periods, setting all diagonals to zero.
```math
 Z=c_x(Y),\qquad K=9c_x(X)-2(h_T+h_U),\qquad H=6K-9Z .
```
The last is the reading of $4X-XA$ after adjusting the margins and scaling by nine. The coefficient 4 replaces 3 because the eigenvalues on the nonconstant subspace are now 4 and $-5$.

All dimensions after $j$ are nullities. The tests use every vertex except in the two columns with a subscript on $Z$. There the order starts with vertex 0, continues with its neighbors in the stored order, then takes unused vertices in numerical order. The column $Y$ uses every far entry. The final column is the kernel of $Z$ inside the quiet periods.

| Graph | $j$ | $Z_1$ | $Z_{11}$ | $Z$ | $Y$ | $(Z,K)$ | $H$ | Quiet |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| G1 | 1242 | 1198 | 758 | 10 | 10 | 10 | 10 | 0 |
| G2 | 294 | 250 | 6 | 1 | 1 | 1 | 1 | 0 |
| G3 | 300 | 256 | 1 | 1 | 1 | 1 | 1 | 0 |
| G4 | 411 | 367 | 13 | 2 | 2 | 2 | 2 | 0 |
| G5 | 246 | 202 | 10 | 2 | 1 | 1 | 5 | 0 |
| G6 | 61 | 17 | 0 | 0 | 0 | 0 | 0 | 0 |
| G7 | 30 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| G8 | 63 | 19 | 0 | 0 | 0 | 0 | 0 | 0 |

Both runs of [line_stars.py](../experiments/line_stars.py) gave identical output, including the intermediate nullities. The all-vertex tests work separately on the character spaces of a fixed translation subgroup, using one representative for each orbit of vertices. The tests at selected vertices assemble the columns from all characters before computing the rank. As a separate comparison the script computes the dimension of solutions with $W$ equal on opposite sides inside the kernel of $Z$. It agrees with the $Y$ column. These are modular diagnostics outside Lean. In particular, the extra dimension in G5 rules out assuming that zero $Z$ alone always recovers $Y$ in both parameter sets. Even an all-vertex recovery theorem would still require a bound on the number of readings needed at 99 vertices.

From `experiments` run the command below at each prime.

```sh
uv run --no-project --with python-flint --with numpy --with scipy python -B line_stars.py 1 2 3 4 5 6 7 8 --prime 65539
```

## Testing the whole eigenspace

Fix the same graph hypothesis and the targets above. We now drop the square equations while looking for an obstruction to undetected readings. Use $B$ for the vertex by triangle incidence matrix. In this section $Y$ denotes an arbitrary symmetric form with $YA=\lambda Y$. The line graph used here has the triangles as its vertices, with adjacency matrix $L=B^tB-3I$. For $H=B^tYB$ one has $LH=(4+\lambda)H$. The zero and seven eigenspaces of $L$ thus distinguish the two signs at 99 vertices.

Write $d_T=H_{TT}$. Test the equation
```math
 H_{TU}=\frac{4+\lambda}{15}(d_T+d_U)\qquad(T\sim U).
```
For $\lambda=-4$ this is just orthogonality at intersecting triangles. Add $Y_{xx}=0$ at the vertices. Determine whether the only solutions are supplied by triangle weights carried unchanged across opposite sides of every square. The cut theorem would then give zero. This formulation involves a single eigenspace, without assuming that $Y$ is the projection of a period. A second question is whether a positive form with zero diagonal and edge entries and equal square entries can vanish on the intersecting pairs.

For a proposed test of the first question, normalize each entry at a turn $a,x,b$ with $a,b$ nonadjacent by
```math
 R_x(a,b)=2Y_{ab}+Y_{ax}+Y_{bx}.
```
The sum on a cell of four turns is twice the triangle reading when the three weights agree around every triangle. Vanishing of the individual entries is stronger. Compare the entries at the two common neighbors of a nonedge to recover a commutator on the edges, then use the cut theorem. The remaining question is what forces individual vanishing from the sums.

## Edge removal for either eigenspace

For a symmetric form $Y$ with $YA=tY$ and zero diagonal define $W$ by retaining just the edge entries of $Y$. Put
```math
 L_t(Y)=(t+2)Y-(t+1)W-WA .
```
Here $W$ has zero row sums by reading the diagonal of $YA$. For $t=3,-4$, this gives $L_t(Y)A=tL_t(Y)$ by the adjacency polynomial. The response $L_t(Y)$ need not be symmetric. Its diagonal is zero. When $Y$ is constant around each triangle on the edges, the response also vanishes on edges.

Write $\sigma$ for [exchangeDiagonals](../lean/Conway99/BalancedExchange.lean). It exchanges the symmetric parts of opposite diagonal entries and leaves skew parts at their original positions. It leaves edge and diagonal entries alone. On a square $i,u,j,v$,
```math
 L_t(Y)_{ij}=(t+2)Y_{ij}-Y_{iu}-Y_{iv},\qquad
 (\sigma L_t(Y))_{ij}=(t+2)Y_{uv}-Y_{iu}-Y_{iv}.
```
The second quantity is denoted by $\theta_i(u,v)$ in what follows. It equals the negative of $R_i(u,v)$ above for $t=-4$.

The map $L_t$ is injective on the entire space of symmetric zero-diagonal modes for $t\ne-2$. In fact $L_t(Y)-L_t(Y)^t=AW-WA$. If the response vanishes, then $W$ commutes with $A$. The cut theorem makes $W$ constant on edges, and its row sums force zero. Now $(t+2)Y=0$. In particular, if the three entries agree on each triangle, vanishing of every $\theta_i(u,v)$ is sufficient, by applying the involution $\sigma$.

If $Y$ belongs to the negative frame space defined by the orthogonality test above and has zero diagonal, it is automatically constant around each triangle on the edges. At $T=xaa'$ the sum over all triangles through $x$ gives $H_{TT}=3(Y_{ax}+Y_{a'x})$, while direct expansion gives $H_{TT}=2(Y_{ax}+Y_{a'x}+Y_{aa'})$. Cycling the choice of $x$ proves the claim. In this space the sum of the four angles at each pair of distinct triangles is zero. More generally, if $T$ and $U$ intersect at $x$ and $s_T=Y_{ax}+Y_{a'x}$, then the four angles sum to
```math
 (t+2) H_{TU}-(t+4)(s_T+s_U).
```
For either eigenvalue and triangle-constant edge entries, fixing one of the two labels and summing the other over the remaining twelve choices also gives zero. These cancellations do not imply pointwise vanishing by themselves.

The build `lake build +Conway99.LineStarAngleSums` succeeded. The 34 lemmas and theorems use only `propext`, `Classical.choice` and `Quot.sound`. A joint export passed a separate kernel replay. A reader who had not seen the proofs translated the compiled definitions and 13 principal statements.

- [Frames](../lean/Conway99/LineStarFrames.lean) and [Modes](../lean/Conway99/LineStarModes.lean) define `LineStarNegative`, `lineStarFrame` and `LineStarMode` and give `LineStarNegative.triangle`.
- [Response](../lean/Conway99/LineStarResponse.lean), [Skew](../lean/Conway99/LineStarSkew.lean) and [Exchange](../lean/Conway99/LineStarExchange.lean) give `LineStarMode.response_eigen`, `lineStarResponse_rank` and `LineStarMode.turn_zero`.
- [Angles](../lean/Conway99/LineStarAngles.lean) and [Angle sums](../lean/Conway99/LineStarAngleSums.lean) give `LineStarNegative.angle_rigid` and `LineStarMode.angle_margin`.

## A pair of matrices with prescribed row spaces

For a period $X$ form $K=\mathop{\mathrm{edge}}(XA)$, $D=2X+XA-K$ and
```math
 Q=L_3(4X+XA)=DA+4D,\qquad N=L_{-4}(3X-XA)=3D-DA.
```
Thus $Q+N=7D$. The pairs arising from **closed** periods are described exactly by the following four conditions.

1. $QA=3Q$ and $NA=-4N$. Both matrices vanish on edges and on the diagonal.
2. $Q+N$ is symmetric.
3. $\sigma(2Q-5N)=2Q-5N$. Thus the symmetric part of the combination has equal values on opposite diagonals.
4. There exists a symmetric matrix $K$ supported on edges with zero row sums such that $Q-Q^t=AK-KA$.

The two matrices individually can have a skew part. Condition 4 uses a single edge matrix. It is automatically constant around each triangle by taking entries on edges. For the inverse apply the previous lift to $Y=Q+N$ and $W=7K$, then divide the recovered period by seven. The dimension of this space of pairs is $j$.

### Rank of the projected readings

Write $u$ for the rank of the readings at parameter zero taken at all vertices on the closed periods. Write $a$ for the dimension of all symmetric far matrices $X$ with $XA=3X$ and $\sigma X=X$. Let $s$ be the dimension of the negative frame space on arbitrary symmetric zero-diagonal forms $Y$ with $YA=-4Y$. Let $b$ count just the dimension in this frame obtained as $3X-XA$ from closed periods invisible to the readings. The distinction between $s$ and $b$ avoids any extension assumption. For the load rank $r$,
```math
 m+k=298+r+u+a+b,\qquad 0\le b\le s .
```
Thus $152+k\le r+u+a$ suffices for the lower target and $r+u+a+s\le252+k$ suffices for the upper target. These rank inequalities remain open, even if $s$ were zero.

The build `lake build +Conway99.LineStarCounts` succeeded. The additional 42 lemmas and theorems use only the same three axioms and passed a joint independent kernel replay. A further independent reader checked the compiled definitions and the 15 principal statements.

- [Companion](../lean/Conway99/LineStarCompanion.lean), [Factors](../lean/Conway99/LineStarFactors.lean) and [Combination](../lean/Conway99/LineStarCombination.lean) give the two response identities and the exchange condition.
- [System](../lean/Conway99/LineStarSystem.lean), [Merge](../lean/Conway99/LineStarMerge.lean) and [Equivalence](../lean/Conway99/LineStarEquivalence.lean) give `lineStar_response_system`, `LineStarPair.tips`, `LineStarPair.lift`, `LineStarPair.recover`, `lineStarPairs_iff`, `lineStarPairs_dimension` and `lineStarPairs_balance`.
- [Visibility](../lean/Conway99/LineStarVisibility.lean) and [Counts](../lean/Conway99/LineStarCounts.lean) give `lineStarBlind_iff`, `lineStarPure_mode`, `lineStarBlind_frame`, `lineStarVisibility_balance`, `lineStarVisibility_bounds` and `lineStarVisibility_targets`.

## Testing the frame separately

Run [line_stars.py](../experiments/line_stars.py) with `--frames` on the same eight graphs. These tests start in the **entire** spaces of symmetric forms on the two nonconstant eigenspaces. Their dimensions are 8778 at $t=4$ and 6105 at $t=-5$. For a form $Y$, set $H=B^tYB$ and $d_T=H_{TT}$. Count the following dimensions.

- $s_t$ imposes $H_{TU}=0$ at distinct intersecting triangles. Here $LH=(8+t)H$ with $8+t\ne0$, so the diagonal is already forced to vanish by this equation. The test is the [strong Arnold condition](https://arxiv.org/pdf/1512.04972#page=11) on this eigenspace. At 99 vertices the negative eigenvalue gives zero for the line graph, so this diagonal argument would fail.
- $f_t$ imposes $27 H_{TU}=(8+t)(d_T+d_U)$ at distinct intersecting triangles. The 27 is $3(11-2)$. The program checks zero vertex diagonal, $Bd=0$ and edge entries $d_T/6$ on all the solutions.
- $p_t$ counts instead the far forms with equal square diagonals, without the intersecting-triangle equations.

|Graph| $s_4$ | $s_{-5}$ | $f_4$ | $f_{-5}$ | $p_4$ | $p_{-5}$ |
|---|---:|---:|---:|---:|---:|---:|
|G1|11|0|659|10|0|0|
|G2|1|0|5|1|0|0|
|G3|1|0|5|1|0|0|
|G4|5|0|23|2|0|0|
|G5|2|0|13|1|4|0|
|G6|0|0|2|0|0|0|
|G7|0|0|2|0|0|0|
|G8|0|0|1|0|0|0|

On every solution of the adjusted negative test the program verified the following extra properties. Write $W$ for the edge part of $Y$. It is constant across opposite sides of every square and
```math
 3Y=4W-WA .
```
For G5 the four positive far forms account for the difference between the projected kernel of dimension five and the adjusted negative space of dimension one. In all eight examples the projected kernel dimension equals $p_4+f_{-5}$. The ranks and additional tests agreed at both primes. These are diagnostics outside Lean. The test at 99 vertices still has to be proved from its own parameters.

```sh
uv run --no-project --with python-flint --with numpy --with scipy python -B line_stars.py --frames --prime 65539 1 2 3 4 5 6 7 8
uv run --no-project --with python-flint --with numpy --with scipy python -B line_stars.py --frames --prime 1000003 1 2 3 4 5 6 7 8
```
