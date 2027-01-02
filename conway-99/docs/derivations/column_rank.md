# Column rank

[Index and notation](../square_interval.md) · [Current bounds](../../PROOF.md#current-bounds) · [Next](triangle_columns.md)

Paper calculations from 30 December 2026. Equation labels refer to the full sequence. Check the linked Lean statements for formal coverage.

## Small rank after prescribing columns

Write $M$ for the square space and $R$ for the independent [triangle rotations](../../lean/Conway99/SquareSplit.lean), of dimension 231. Extend scalars to $\mathbb C$. For $X\in M$ write $B=P_F X P_E:E\to F$, so $X=B+B^t$. All ranks here are ranks of $B$. For $S$ a set of vertices put
```math
 M_S=\{X\in M:X e_i=0\text{ for }i\in S\},\quad
 R_S=R\cap M_S,\quad
 \lambda_S=\mathop{\mathrm{codim}}\nolimits_M M_S-\mathop{\mathrm{codim}}\nolimits_R R_S.
```
This $\lambda_S$ is the number of independent conditions on the class modulo rotations. We require that **some representative** has the prescribed zero columns.

**Proposition.** Suppose the projections of $S$ into each eigenspace are independent. Put $s'=|S|$, $r\le44-s'$, and
```math
 C=(54-s'-r)(44-s'-r).
```
For any linear complement $U$ of $R_S$ in $M_S$, if $m>231+\lambda_S+C+t$, some nonzero member of $U$ has rank at most $r$ and satisfies any $t$ prescribed polynomial equations on $U$ vanishing at zero.

**Proof.** Each zero column entails both $B P_E e_i=0$ and $B^t P_F e_i=0$, since the two summands belong to disjoint eigenspaces. Thus $B$ lies in a rectangle of size $(44-s')\times(54-s')$. The rank locus there has codimension $C$. Apply the [determinantal dimension inequality](../../lean/Conway99/RankSection.lean) to $U$ of dimension $m-231-\lambda_S$, extending the polynomials by a linear retraction to $U$. The intersection through zero has dimension at least $m-231-\lambda_S-C-t>0$. No nonzero point of $U$ lies in $R$. $\square$

**Corollary.** If $m\ge551$, for **each** vertex $i$ there is $X\notin R$ with $X e_i=0$ and $\mathop{\mathrm{rank}} B\le30$. One may require the representative to lie in any chosen complement as above. For each adjacent pair $i,j$ the same conclusion holds with **both** columns zero and nine extra polynomial equations.

**Proof.** The projections are independent even on a triangle, by the principal matrices of $(4I+A-2J/11)/7$ and $(3I-A+J/9)/7$. For one column the [cycle argument](../archive/column_cycles.md) gives $`\lambda_{\{i\}}\le83-63=20`$. Briefly, there are 84 sites and their sum is zero. At each site the two common neighbors with $i$ give two links to other sites by completing a triangle with that neighbor. The links form a simple 2-regular graph with no triangles, since a link has its unique triangle vertex outside the sites. Rotating these triangles gives the edge differences on this graph, with rank at least $84-84/4=63$.

If the first column vanishes, the matrix vanishes on the whole closed neighborhood squared by the opposite-diagonal rule. The next adjacent vertex has only 72 available sites and their sum is zero. Each of its twelve neighbors outside the first closed neighborhood has at least ten neighbors paired among the available sites. Indeed the pair containing the second root and at most one more pair are lost from its local matching. These links preserve the first zero column. A simple graph of paths and cycles of length at least four has incidence rank at least three quarters of its number of edges. Hence the second rotation rank is at least $(3/4)(12\cdot10/2)=45$, giving $`\lambda_{\{i,j\}}\le20+71-45=46`$. The two tests are
```math
 20+23\cdot13=319,\qquad 46+22\cdot12+9=319.
 \qquad\square
```

These witnesses are outside $R$. Orthogonal projection to the primitive space could change their rank and the prescribed columns. The [primitive rank test](../archive/rank_ceiling.md) gives a different witness of rank at most 31 without fixed columns. Neither argument excludes the matrices it forces.
