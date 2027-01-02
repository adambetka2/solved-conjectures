# Recovery from one column

29 December 2026. This work concerns the projection in [LocalColumns](../../lean/Conway99/LocalColumns.lean). The source is [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf#page=1). The [locked graph statement](../../lean/Conway99/MathlibStatement.lean) asks for a simple graph with parameters $(99,14,1,2)$. [Brouwer's table](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html) lists the case as open. The [existing bounds](../literature_status.md) leave graphs with trivial automorphism group undecided.

## Target

For every finite simple graph $G$ with those parameters, every choice $c$ of triangle orderings and every vertex $x$, prove that
```math
X\longmapsto (A+4I)Xe_x
```
is injective on the rational subspace $\mathrm{residual}(c)$ of [SquareBoundary](../../lean/Conway99/SquareBoundary.lean). Here $A$ is adjacency and $e_x$ is a coordinate vector. The goal includes the case $Xe_x=0$. There is no assumption on automorphisms or prism count.

[Natal and Al-saadi, Lemma 1](https://arxiv.org/pdf/2610.16266v2) give multiplicities 40 and 30 on the nonneighbors. Our image has dimension at most 40, whereas the domain has dimension at least 41. Thus injectivity would disprove existence. The existing theorem on residual columns already implies failure of injectivity at each vertex under existence. A proof must independently eliminate the whole kernel. [Davis and Codex](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/conway-99-transport/DIRECTED.md) eliminate a skew matrix supported on edges commuting with adjacency. Here the matrices are symmetric and supported on nonedges.

The proposed argument is to study the kernel simultaneously at adjacent vertices. Split each column into the two nonconstant adjacency eigenspaces. Use the square signs and the identity $AX+XA+X=AB+BA+B$ for a symmetric matrix $B$ supported on edges and the diagonal to constrain propagation of the vanishing component. Test separately whether vanishing of the positive component at all vertices forces the full matrix to vanish.

## What one column misses

The [Lean statements](../../lean/Conway99/ColumnRecovery.lean) are in `Conway99.Correspondence`. Write $R_c$ for the residual space and $M_r=(A-rI)X$. For a balanced matrix the column at $r=-4$ is seven times its projection to the $3$-eigenspace. The row sums vanish. The observation can therefore miss a column in the $-4$-eigenspace, including a zero column.

The statement [recovery_iff_nonexistence](../../lean/Conway99/ColumnRecovery.lean#L30) is an equivalence with the negation of the original existence question. Under existence, [residual_collision](../../lean/Conway99/ColumnRecovery.lean#L20) gives, for every $c,x$, some $X\ne0$ in $R_c$ with $M_{-4}e_x=0$. This follows from the dimension bounds. Conversely the universal recovery statement holds vacuously under nonexistence.

## Recovery on the 84 nonneighbors

[across_recovery](../../lean/Conway99/ColumnRecovery.lean#L200) applies to the whole balanced space. If $r^2\ne1$ and $2r+1\ne0$, the columns of $M_r$ at all distinct nonneighbors of an arbitrary vertex $x$ determine $X$. This includes both $r=-4$ and $r=3$.

Take the difference of two inputs with equal observations and put $M=M_r$. It vanishes on edges and the diagonal, has zero row sums and is supported on columns in the closed neighborhood of $x$. The matrix $M(A-rI)$ is symmetric. The row of $M$ at $x$ is zero, so symmetry and the row sums give $(r+1)M_{yx}=0$ for every $y$.

Only the columns in $N(x)$ remain. Let $i,k$ be a matched pair there. For another neighbor $j$ outside this pair, complete $x,i,y,j$ to a square. The only neighbors of $y$ in $N(x)$ are $i,j$. Comparing entries of $M(A-rI)$ across the transpose at $(i,y)$ and $(k,y)$ gives
```math
M_{yk}=M_{ij},\qquad -rM_{yk}=M_{kj}.
```
Interchanging $i,k$ and using the other square gives $M_{ij}=r^2M_{ij}$. Thus the rows on $N(x)$ vanish. Symmetry now gives $M_{yk}=rM_{yi}$ for arbitrary $y$ and likewise with $i,k$ exchanged. This proves [star_vanishing](../../lean/Conway99/ColumnRecovery.lean#L147).

Finally $AX=rX$ gives $AX+XA+X=(2r+1)X$. The left side takes equal values on opposite diagonals, while the right takes opposite values. Hence $X=0$ by [shifted_column_zero](../../lean/Conway99/ColumnRecovery.lean#L43).

## Detection on an edge

Put $L(X)=AX+XA+X$ and $C(X)=AX-XA$. For balanced $X$, the identity $A^2=12I-A+2J$ and zero row sums give
```math
L^2(X)+C^2(X)=49X.
```
For $X\in R_c$ there is a symmetric $B$ supported on edges and the diagonal with $L(X)=L(B)$. If $C(X)=0$, pairing $L^2(X)=49X$ with $X-B$ gives $49\mathop{\mathrm{tr}}(X^2)=0$ since $L$ is self-adjoint and $\mathop{\mathrm{tr}}(XB)=0$. This gives [residual_commuting](../../lean/Conway99/ColumnRecovery.lean#L239). Pairing the displayed identity with $X$ instead gives [residual_strict](../../lean/Conway99/ColumnRecovery.lean#L265) for every nonzero $X\in R_c$,
```math
\|L(X)\|_F^2=49\|X\|_F^2-\|C(X)\|_F^2<49\|X\|_F^2.
```

Let $M=M_{-4}$ and $S=M+M^t=L(X)+7X$. Around any square $i,u,j,v$ the equality and sign equations give
```math
 S_{ij}S_{uv}=L(X)_{ij}^2-49X_{ij}^2.
```
At least one such product is strictly negative by the norm inequality, since $X$ vanishes on the diagonal and the edges. This is [residual_sign_change](../../lean/Conway99/ColumnRecovery.lean#L287). One endpoint of each diagonal must have a nonzero column in $M$, so some adjacent pair has two nonzero columns by [edge_detection](../../lean/Conway99/ColumnRecovery.lean#L309). It follows that observations on any vertex cover determine $X$ in $R_c$ by [cover_recovery](../../lean/Conway99/ColumnRecovery.lean#L324).

## Remaining implication

[residual_separation](../../lean/Conway99/ColumnRecovery.lean#L209) gives one nonzero $X$ invisible at a prescribed vertex $x$ under the graph hypothesis. For every $y$ the same $X$ has a nonzero projected column at some distinct nonneighbor of $y$. The nonneighbor may depend on $y$. The edge detected above can avoid $x$.

To finish the one-column argument it would suffice to derive $S_{ij}S_{uv}\ge0$ on every square from $M e_x=0$ and the residual equations. At a square through $x$ the condition only kills $M_{jx}$ in $S_{xj}=M_{jx}+M_{xj}$. Symmetry of $X$ does not give symmetry of $M$. Indeed [residual_commuting](../../lean/Conway99/ColumnRecovery.lean#L239) would force $X=0$ if $M$ were symmetric. No implication controlling all these products has been proved.

## Verification

The module is imported by [Conway99](../../lean/Conway99.lean). Two independent readers checked the statements and definitions without reading their proofs. The following eleven statements reported only `propext`, `Classical.choice` and `Quot.sound`. The independent kernel accepted their joint export.

```sh
lake build +Conway99.ColumnRecovery
roots=(
  Conway99.Correspondence.residual_collision
  Conway99.Correspondence.recovery_iff_nonexistence
  Conway99.Correspondence.shifted_column_zero
  Conway99.Correspondence.star_vanishing
  Conway99.Correspondence.across_recovery
  Conway99.Correspondence.residual_separation
  Conway99.Correspondence.residual_commuting
  Conway99.Correspondence.residual_strict
  Conway99.Correspondence.residual_sign_change
  Conway99.Correspondence.edge_detection
  Conway99.Correspondence.cover_recovery
)
{
  printf '%s\n' 'import Conway99.ColumnRecovery'
  printf '#print axioms %s\n' "${roots[@]}"
} | lake env lean --stdin
export_path=$(mktemp /private/tmp/column_recovery.XXXXXXXX)
lake env leanexport Conway99.ColumnRecovery -- "${roots[@]}" > "$export_path"
lake env leanchecker-paranoid --from-export "$export_path"
```

The prior-work search included the repository, mathlib, public Lean repositories and registries, preprint indexes and works citing Cesarz and Woldar. Direct queries to Preprints.org and LeanSearch failed. Priority is unverified.
