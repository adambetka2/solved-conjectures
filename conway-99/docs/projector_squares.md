# Exterior projector squares

30 December 2026. Working note on the [locked Conway problem](../lean/Conway99/MathlibStatement.lean), [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf). The [status review](literature_status.md) leaves existence open, including asymmetric graphs.

For a triangle with one or two fringe components, fix its cubic fringe and the binary incidence with the sixty exterior vertices. Determine whether the affine entrywise square of the exterior negative projector necessarily has rank at most $(7+c)(8+c)/2$ before imposing the exterior block of the adjacency quadratic. A strict reverse inequality for every permissible completion at the [selected triangle](fringe_rank.md#choosing-the-triangle-when-grids-are-scarce) would exclude $p\le k$. Compare the linear completion equations with the quadratic condition by splitting off the kernel of the incidence.

## Scope

Paper derivation only. No Lean check or new bound. [Brouwer's table](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html) lists the parameters as undecided. [Zhang's projection](https://github.com/mxym/math/blob/bf79c228b571440c34d05adfe23fbc7bda78f33e/research/conway-99/progress/2026-12-29-226-triangle60/README.md) supplies the centered incidence calculation. [OuterModes](../lean/Conway99/OuterModes.lean) treats the dimensions for an actual graph. Here the exterior adjacency equation is initially omitted.

By [EdgeEight](../lean/Conway99/EdgeEight.lean), $p\le k$ implies $p\le8$. Then [grid_period](../lean/Conway99/GridPeriods.lean) gives $g\le9$ and [grid_full](../lean/Conway99/GridResidue.lean) excludes nine. At least 27 vertices are on no grid. The selection argument above gives a triangle with $c\le2$ through each such vertex, hence at least nine distinct choices. The selection argument is on paper.

## Exact rank before squaring

Work over the reals. Write $A$ for the assembled symmetric binary adjacency with zero diagonal. Keep the triangle, three wings, cubic fringe adjacency $B$, incidence $Y$ of size $36\times60$ and exterior adjacency $C$ as in the [exterior census](exterior_squares.md). Require all degrees and all blocks of $A^2+A=12I+2J$ except the exterior principal block. In particular
```math
 YC=2J-(I+B)Y,\quad C\mathbf1=8\mathbf1.
```
Write $Z=Y-J/6$, $L=3I-B$ and $V$ for the subspace of sum zero on each wing. On $V$, $ZZ^t=L(4I+B)$, and it vanishes on the wing means. Since each fringe component meets all wings equally, the kernel of $L$ in $V$ has dimension $c-1$. Thus $Z$ has rank $34-c$, and $K=\ker Y$ has dimension $25+c$. Put
```math
 M=3I+J/12-Z^t L^+ Z,\qquad H=M-C,\qquad r=7+c.
```
Here $L^+$ inverts $L$ on the complement of its kernel and vanishes on the kernel. On constants $M$ and $C$ both act by eight. On $Z^t V$ both send $Z^t v$ to $-Z^t(I+B)v$, by the Gram and mixed block equations. On $K$, $M=3I$. Consequently $H$ is supported on $K$ and
```math
 R=C^2+C+Y^tY-12I-2J=H^2-7H.
```
Indeed on $K$ this is expansion. On the other two spaces $YR=0$ follows by commuting $A$ with $A^2+A-12I-2J$, which has only the block $R$. Symmetry gives the claim.

The trace of $B$ on $V$ is $-3$ because its action on the wing means is the three by three all-ones matrix. Removing the $c-1$ component contrasts leaves trace $-3c$. Hence $C$ on $K^\perp$ has trace $8-(34-c)+3c$. Since $C$ has zero trace, $\mathop{\mathrm{tr}}H=7r$. Binarity and the prescribed degrees give $R_{ii}=8+6-12=0$. Thus $\mathop{\mathrm{tr}}H^2=49r$.

**Exact test.** Every such partial completion satisfies
```math
 \mathop{\mathrm{rank}}H\ge r,\qquad
 \mathop{\mathrm{rank}}H\le r\ \Longleftrightarrow\ R=0
 \ \Longleftrightarrow\ 0\preceq H\preceq 7I .
```
Cauchy applied to the nonzero eigenvalues gives the lower bound. Equality forces all of them to equal seven. The spectral interval makes $7H-H^2$ positive semidefinite with trace zero. Conversely $R=0$ gives both conditions. This also explains why using the full adjacency quadratic to derive the rank upper bound cannot independently exclude a completion.

## What squaring loses

If $R=0$, $Q=H\circ H=M\circ M+(J-2M)\circ C$ is a Gram matrix of symmetric tensors, of rank at most $s=r(r+1)/2$. The affine formula uses only binarity. The rank argument uses $R=0$ or an equivalent bound on $H$.

Even retaining centering, the diagonal of $H^2=7H$, the trace and the entire entrywise square fails to recognize a projector in general. For $r=8$ partition 60 into six blocks of eight and two of six. For $r=9$ use three of eight and six of six. On each block of size $n$ take
```math
 H_n=(7/n) J_{n/2}\otimes\begin{pmatrix}1&-1\\-1&1\end{pmatrix}.
```
The direct sum is seven times a projector. In one block reverse the signs at positions $(1,2),(2,1)$ of the all-ones factor. All row sums remain zero and all entrywise squares and diagonals stay fixed. The changed factor has rank three (its leading three by three determinant is $-4$, and all later rows equal row three). Rank rises by two. This example tests only the matrix inference. It supplies neither a wing incidence nor a binary completion.

## A test without exterior edges

The following necessary inequality removes $C$. Its violation would rule out the given incidence without enumerating any graphs. For a true completion let $d_i=M_{ii}=H_{ii}$. Negative $d_i$ is impossible. Keep $`I_+=\{i:d_i>0\}`$, since zero diagonal forces a zero row of $H$. On these indices form $W_{ij}=H_{ij}^2/(7\sqrt{d_i d_j})$. It has rank at most $s$, trace $r$, and eigenvector $\sqrt d$ of eigenvalue one by $\sum_j H_{ij}^2=7d_i$. Cauchy on the remaining eigenvalues gives
```math
 \sum_{ij\in I_+^2}\frac{H_{ij}^4}{d_i d_j}
 \ge 49\left(1+\frac{(r-1)^2}{s-1}\right).
```
The thresholds are $588/5$ and $1323/11$ for $r=8,9$ respectively. Define $a_{ij}=M_{ij}^4/(d_i d_j)$ and $b_{ij}=((1-M_{ij})^4-M_{ij}^4)/(d_i d_j)$ on this support, zero elsewhere. The left side is exactly $\sum a_{ij}+\sum b_{ij} C_{ij}$.

Put $D=2J-(I+B)Y$. For **any** real $36\times60$ matrix $F$ set $w=b-Y^t F$. The incidence must satisfy
```math
 \sum_{ij}a_{ij}+\langle F,D\rangle+
 \sum_{i<j}\max(0,w_{ij}+w_{ji})
 \ \ge\ 49\left(1+\frac{(r-1)^2}{s-1}\right).
```
Indeed $\langle Y^t F,C\rangle=\langle F,YC\rangle$ in the entrywise inner product. Each remaining undirected edge contributes at most its positive coefficient. One can omit a pair from the maximum sum if $(1-M_{ij})^2>d_i d_j$, since positivity of $H$ forbids the edge. Similarly $M_{ij}^2>d_i d_j$ forces the edge, so use the signed coefficient there. Conflicting tests rule out the incidence.

**Missing implication.** No choice of $F$ has been shown to violate the inequality for every permissible incidence at a selected triangle. The sign example does not decide whether the entrywise rank bound follows already for binary completions satisfying all retained blocks. An actual counterexample to that implication must satisfy those blocks. The unsquared test gives an exact alternative target, to force rank at least $8+c$ using only the retained data at one selected triangle. Neither target has been met.

## Separation by integrality

There is a relaxation of the exact spectral test which is still sufficient. Let $\Pi$ project onto $K$. If $R\ne0$, then
```math
 \lambda_{\max}(R)\ge 49/29.
```

Indeed $R\mathbf1=0$ by regularity and its diagonal is zero. Some off-diagonal entry is negative, hence $R_{ij}\le-1$ by integrality. Since $C^2+C$ is entrywise nonnegative, the two columns of $Y$ overlap at most once. Put $v=e_i-e_j$. Then
```math
 v^tRv\ge2,\qquad \|Zv\|^2=\|Yv\|^2\ge 6+6-2=10.
```
The centered Gram formula gives $ZZ^t\preceq(49/4)I$ by completing the square in $12I-B-B^2$. Since $Z\Pi=0$,
```math
 \|\Pi v\|^2\le 2-40/49=58/49.
```
Now $R=\Pi R\Pi$, so its Rayleigh quotient on $\Pi v$ is at least $49/29$.

Consequently any binary partial completion with
```math
 -\epsilon I\preceq H\preceq(7+\epsilon)I,
 \qquad \epsilon\ge0,\qquad \epsilon(7+\epsilon)<49/29
```
is exact. For instance $\epsilon=23/100$ works since $23\cdot723\cdot29=482241<490000$. This uses the negative error, not merely a large absolute error. It applies for any number of components. It certifies a completion close to the allowed interval and gives no reason by itself that such a completion exists or is impossible.
