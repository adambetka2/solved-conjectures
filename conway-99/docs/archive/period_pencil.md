# Projected period columns

## Question on 30 December 2026

Keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) and the [locked statement](../../lean/Conway99/MathlibStatement.lean), including asymmetric graphs. For any graph with Mathlib parameters $99,14,1,2$ let $\mathcal P$ be the rational period space and $k$ the edge kernel dimension. Let $A$ be adjacency and $L_x(X)=(3I-A)Xe_x$ on $\mathcal P$.

Try to show that some distinct $x,y$ satisfy
```math
\dim\{ X\in\mathcal P:L_xX=0,\ L_yX\in \mathop{\mathrm{im}} L_x \}\le 8+k.
```
This would give $m\le349$, enough to compare with the separate [350 target](spectral_relations.md). That lower bound is still open. The proposal uses the smaller eigenspace and the symmetry of the projected matrices to combine two readings in a space of dimension 43.

The new statements in this file are unchecked paper calculations.

## A test at one edge

The [one-column question](period_split.md#columns-determine-periods) asks for injectivity of $X\mapsto Xe_x$. That would give $m\le381$. The following three tests each aim at $m\le349$. They are sufficient conditions. The third gives a short list of subspaces to study even when a single projected column has large kernel.

Write $p=\dim\mathcal P$. Use [`period_rank`](../../lean/Conway99/BalancedPeriods.lean), $m+k=298+p$. A period $X$ is symmetric, supported on distinct nonedges, equal on the two diagonals of each square, centered and commuting with $A$. It is orthogonal to every shift $AB+BA+B$ of a symmetric edge weight $B$ whose vertex sums and triangle sums vanish. These are periods in the dual space. The [earlier two-column obstruction](observation_budget.md) concerns opposite signs modulo triangle rotations.

Write $F=\ker(A+4I)$ and $E=\ker(A-3I)$. We have $\dim F=44$, $\dim E=54$, and
```math
P_F=(27I-9A+J)/63,\qquad Y=(3I-A)X=7P_F X .
```
Here $A^2=12I-A+2J$. The matrix $Y$ is symmetric. Both $X$ and $AX$ have zero diagonal, so $Y$ does too. Take any edge $xy$. The Gram matrix of $P_F e_x,P_F e_y$ is
```math
\frac1{63}\begin{pmatrix}28&-8\\-8&28\end{pmatrix}.
```
Thus the two vertex coordinates are independent on $F$.

1. For a fixed rational $a$ the output $v=L_xX+aL_yX$ lies in $F$ with $v_x=a v_y$. Its rank is at most 43. If $\dim\ker(L_x+2L_y)\le8+k$ for one edge, then $p\le51+k$. Injectivity would give $m\le341-k$.
2. Let $h$ be the dimension in the question above. Restrict $L_y$ to $\ker L_x$ and pass to the quotient by $\mathop{\mathrm{im}} L_x$. Rank and nullity give
   ```math
   p=h+\dim(\mathop{\mathrm{im}}L_x+L_y\ker L_x).
   ```
   The sum lies in $F\cap e_x^\perp$, since $(L_yX)_x=(L_xX)_y$. This proves the claimed implication. There is no need to choose a coefficient $a$ in this test.
3. Put $`\mathcal P_0=\{X\in\mathcal P:Y_{xy}=0\}`$ and $`W=\{v\in F:v_x=v_y=0\}`$. This costs at most one dimension of $\mathcal P$. Both columns on $\mathcal P_0$ land in the same 42-dimensional space $W$.

## Why five periods

For $d\ge1$ let $H_d$ consist of the tuples of periods satisfying
```math
 L_x X_1=0,\qquad L_yX_i=L_xX_{i+1}\quad(1\le i<d),\qquad L_yX_d=0.
```
Write $h_d=\dim H_d$. The matrices need not be distinct or independent. Each $X_i$ lies in $\mathcal P_0$ by reading coordinate $x$ on $L_yX_i$ or coordinate $y$ on $L_xX_i$. Equivalently, $\sum_i z^{i-1} X_i$ is killed by the matrix pencil $L_x-zL_y$ over $\mathbb Q[z]$.

The $d+1$ equations give a linear map $\mathcal P_0^d\to W^{d+1}$ with kernel $H_d$. Therefore
```math
 d(p-1)\le42(d+1)+h_d,\qquad dp\le43d+42+h_d .
```

At $m\ge350$ this forces $h_d\ge(9+k)d-42$ **at every edge**. With $k=0$ the first positive lower bound from this count is at $d=5$. In particular
```math
 5p\le257+h_5,\qquad
 \boxed{h_5\le 2+5k\text{ at one edge }\Longrightarrow m\le349.}
```
With $h_d=0$ the corresponding ceilings for $m+k$ at $d=1,2,3,4,5$ are $383,362,355,351,349$. Even $h_1\le16+k$ would give $m\le399$.

## Split at the second step

Let $D=\ker L_x\cap\ker L_y$ and $d_0=\dim D=h_1$. Put
```math
 U_0=V_0=0,\quad
 U_{j+1}=L_y\{X\in\mathcal P_0:L_xX\in U_j\},\quad
 V_{j+1}=L_x\{X\in\mathcal P_0:L_yX\in V_j\}.
```
This is the second Wong sequence in each direction, as defined in [Ivanyos, Qiao and Subrahmanyam, Section 2.2](https://www.cmi.ac.in/~kv/IQS.pdf#page=10). Both sequences increase. For $i,j\ge1$ the value at the cut $L_y X_i=L_x X_{i+1}$ maps $H_{i+j}$ onto $U_i\cap V_j$. To see surjectivity, take the two partial chains producing the same value and concatenate them. The kernel consists of two closed chains with zero at the cut. Thus
```math
 h_{i+j}=h_i+h_j+\dim(U_i\cap V_j).
```
Writing $a=\dim(U_1\cap V_1)$, $b=\dim(U_2\cap V_1)$ and $c=\dim(U_2\cap V_3)$ gives
```math
 h_5=5d_0+2a+b+c,\qquad 0\le a\le b\le c .
```

**The overnight target** is $d_0\le k$ and $U_2\cap V_3=0$ at the same edge. An alternative is $d_0\le k$, $a=0$ and $b+c\le2$. The full budget is $5(d_0-k)+2a+b+c\le2$. This separates a loss already present for one period from loss produced by concatenation. Controlling $D$ alone misses the latter.

## What to try locally

Let $z$ complete $xy$ to a triangle and let $f$ be $AX$ restricted to edges. Orthogonality to the shifts and $AX=XA$ imply
```math
 f_{ij}=\alpha_i+\alpha_j+\beta_{T(ij)}
```
for vertex and triangle weights $\alpha,\beta$. Indeed the thin weights are the joint kernel of the two incidence maps, and their orthogonal complement is the sum of the two transpose images.

* Start with $D$. Then $Xe_x,Xe_y\in E$ and each vanishes on the closed neighborhood of its own vertex. The edge values $f$ vanish at both stars. On any triangle $xab$ this forces $\alpha_a=\alpha_b$. The corresponding equalities hold at $y$, and $\alpha_x=\alpha_y=\alpha_z$. For the twelve matched pairs $u\sim x$, $v\sim y$, $u\sim v$ outside the triangle, $X_{uy}=X_{vx}$ by the square rule. Try to recover a kernel edge weight from these two columns and bound the ambiguity of that recovery.
* For the second test, the shared states of a chain give $X_i e_y-X_{i+1}e_x\in E$. This difference vanishes at $x,y,z$. Use the two sets of twelve neighbors and the matching to compare restrictions from two steps at $x$ and three at $y$. Any linear observable on $W$ with disjoint images of $U_2,V_3$ and injective restriction to one of them would suffice. Proving injectivity on both entire column spaces is unnecessary.
* Check the subspace $`\{X\in\mathcal P:AX=3X\}`$ first. It lies in every $D$ and consists of [quiet periods](period_split.md#quiet-periods). If its dimension exceeds $k$, then $h_5\ge5(k+1)$ for every edge. Reweighting the projected columns cannot remove these periods.

These local identities are starting constraints. There is no estimate on $d_0$ or $c$ at 99 vertices here.

## Fixed examples on 243 vertices

[`period_pencil.py`](../../experiments/period_pencil.py) uses the G6, G7 and G8 formulas of [Djematene](https://github.com/amazing-source/strongly-regular-graphs-research/blob/main/papers/srg243_eight/srg243_eight.tex) via [`sister_graphs.py`](../../experiments/sister_graphs.py). Take vertex 0 and its first neighbor in the existing ordering. At these parameters replace $3I-A$ by $4I-A$. The negative eigenspace has dimension 110, so the capacity of one weighted reading is 109.

All entries below agreed over the two prime fields of orders $1000003$ and $65539$. The column marked first is the rank of $\mathop{\mathrm{im}}L_x+L_y\ker L_x$. The last column is $`\dim\{X\in\mathcal P:AX=4X\}`$.

| Graph | Edge | $p$ | $L_x$ | First | $L_x+2L_y$ | $h_1,h_2,h_3,h_4,h_5$ | $c$ | All columns unseen |
| --- | --- | ---: | ---: | ---: | ---: | --- | ---: | ---: |
| G6 | $(0,1)$ | 148 | 109 | 109 | 109 | 24, 48, 72, 110, 149 | 29 | 0 |
| G7 | $(0,40)$ | 94 | 85 | 94 | 94 | 0, 0, 0, 0, 0 | 0 | 0 |
| G8 | $(0,27)$ | 171 | 109 | 109 | 109 | 0, 16, 78, 140, 202 | 108 | 0 |

G7 shows what combining the two readings can recover. G8 has $D=0$ at the tested edge but $\dim(U_1\cap V_1)=16$. The room in $F$ matters. In G6 and G8, $p>109$ already rules out injectivity of one weighted reading. These examples neither establish nor refute the proposed bound at 99 vertices.

The code solves the commutator and potential equations on square variables with equal values on both diagonals. Triangle constants drop out by taking differences on each triangle. Vertex weights have sum zero to remove their constant ambiguity. The square sum is zero for centering, since a commuting matrix has constant row sum on these graphs and the characteristic does not divide 243. A group of 27 translations of each published example reduces the matrix sizes. The code checks the full commutator, all row sums and the edge formula after decomposing, then compares direct block ranks with the cut identities. No group action is assumed in the proposed argument for 99.

```sh
cd conway-99/experiments
for q in 1000003 65539
do
  uv run --no-project --with python-flint --with numpy --with scipy python -B period_pencil.py --prime "$q" 7 6 8
done
```

The finite-field computations are diagnostics outside Lean. For an independent check of the binary approach see [parity and lifts](parity_defect.md).
