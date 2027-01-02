# Two ternary ranks

Suppose $G$ is a strongly regular graph with parameters $(99,14,1,2)$, as in [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf). Let $A$ denote adjacency and $B$ the triangle-by-vertex incidence matrix. Use $J$ for a matrix of ones of the indicated size. All ranks below are over $\mathbb F_3$ unless specified. Write $K=\ker B$.

The Gram matrix of the sums of the three negative spectral marks on each triangle is $3BB^t-BAB^t+J$, because the vertex marks have Gram matrix $3I-A+J/9$. Its diagonal is 4. Two different intersecting triangles have entry zero. Two disjoint triangles have entry $1-m$ where $m$ counts edges between them. The reduction of this matrix is $M=J-BAB^t$. The [public notes on ternary factorization](https://raw.githubusercontent.com/YesterdaysLemon/conway-99-research/main/verification/wave36-ternary-polar-bound/audit.md) give a rank bound of 12 under a prism-free assumption, and the [cross-base calculation](https://raw.githubusercontent.com/YesterdaysLemon/conway-99-research/main/attempts/wave39-cross-base-rank/README.md) studies equality. The comparison here works with or without prisms.

[Conway99.Ternary.rank_identity](../../lean/Conway99/LineRank.lean) and [Conway99.Ternary.gram_rank](../../lean/Conway99/LabelDimension.lean) give
```math
 \mathop{\mathrm{rank}} M+2\dim K=46,\qquad \mathop{\mathrm{rank}} M\ge26.
```

## Comparing the public rank bound

The [Wave 20 matrix](https://github.com/YesterdaysLemon/conway-99-research/blob/85e705cc6c2a14d123120c93a847e30aaab1789e/README.md#L1165-L1175) is 21 times the orthogonal projector onto the zero eigenspace of the triangle intersection graph. To compare normalizations, temporarily take the incidence matrix $B$ over the reals. The adjacency matrix of that graph is $BB^t-3I$ and $B^tB=7I+A$. The zero eigenspace is therefore $B\ker(A+4I)$.

On this subspace $3BB^t-BAB^t+J$ acts as $(3+4)(7-4)I=21I$. It vanishes on the image under $B$ of the $3$-eigenspace, on $\ker B^t$, and on constants since $(3-14)\cdot21+231=0$. These subspaces exhaust the triangle space. This identifies the integer matrix before reduction. Modulo three it is exactly $M$ above, and the [Wave 36 reflection](https://github.com/YesterdaysLemon/conway-99-research/blob/85e705cc6c2a14d123120c93a847e30aaab1789e/README.md#L2344-L2355) $2M-21I$ has the same rank.

Thus the [rank-12 case studied in Wave 39](https://github.com/YesterdaysLemon/conway-99-research/blob/85e705cc6c2a14d123120c93a847e30aaab1789e/attempts/wave39-cross-base-rank/README.md) is excluded by `gram_rank`. The assumption [`n3=4158` in that notation](https://github.com/YesterdaysLemon/conway-99-research/blob/85e705cc6c2a14d123120c93a847e30aaab1789e/README.md#L2268) means no prisms. The rank bound leaves that possibility open. The matrix comparison here is a hand calculation. The Lean statements below use $M=J-BAB^t$ directly.

## Proof

Over $\mathbb F_3$, $E=J-A$ is a symmetric idempotent. It has rank 45. To see the exact rank, form the rational projector $Q$ onto the sum of the constant and negative eigenspaces. It is the [rank 44 projector](triangle_packing.md) plus $J/99$. Then $77Q=33I-11A+2J$ is integral and reduces to $77E$ modulo 3. Reduction cannot raise rank. Applying the same argument to the complementary projectors gives equality. See [RankReduction](../../lean/Conway99/RankReduction.lean) and [TernaryPlane](../../lean/Conway99/TernaryPlane.lean).

Take any $c\in K$. Write $n_i$ for its three class sizes and $m_i=3w_i-n_i$ as in the [moment identities](ternary_labels.md). The residual identity gives $3\mid n_i-n_j$. The second moment
```math
 9h_i=21m_i+2(n_i-n_j)(n_i-n_k)
```
then gives $3\mid m_i$, hence $3\mid n_i$. Thus $c^tc=0$. Polarizing shows $K\subseteq K^\perp=\mathop{\mathrm{im}}B^t$. See [IsotropicLabels](../../lean/Conway99/IsotropicLabels.lean).

We have $B\mathbf1=0$ and $B^tB=I+A$ since a vertex is on seven triangles and an edge is on one. In particular $Ec=c$ for $c\in K$, using $\mathbf1^tc=0$. Thus $K$ lies in both $\mathop{\mathrm{im}}E$ and $\mathop{\mathrm{im}}EB^t$. Left multiplication by $B$ subtracts $\dim K$ from the rank of each map. Transposing gives
```math
 \mathop{\mathrm{rank}}(BEB^t)=\mathop{\mathrm{rank}}(EB^t)-\dim K
 =\mathop{\mathrm{rank}}(BE)-\dim K=45-2\dim K.
```
See [IncidencePlane](../../lean/Conway99/IncidencePlane.lean).

Put $N=BEB^t$. Then $NB=BE(I-E+J)=0$ and $B^tN=0$. Now $M=N+J$ and $MB$ is a matrix of ones. Therefore $\mathop{\mathrm{im}} M=\mathop{\mathrm{im}} N + \langle\mathbf1\rangle$. This sum is direct since $B^t\mathbf1=\mathbf1$. This proves the identity. The lower bound follows from the [bound on the dimension of](ternary_rank.md) $`K`$.

Since the constants belong to $K$, the identity leaves the even ranks from 26 through 44. It gives no contradiction in that interval.

## Checks

```sh
lake build +Conway99.LabelDimension
lake env lean --stdin <<'LEAN'
import Conway99.LabelDimension
#print axioms Conway99.Ternary.plane_rank
#print axioms Conway99.Ternary.size_three
#print axioms Conway99.Ternary.label_orthogonal
#print axioms Conway99.Ternary.label_in_range
#print axioms Conway99.Ternary.point_gram
#print axioms Conway99.Ternary.fixed_labels
#print axioms Conway99.Ternary.projected_rank
#print axioms Conway99.Ternary.rank_identity
#print axioms Conway99.Ternary.gram_rank
LEAN
lake env leanexport Conway99.LabelDimension -- \
  Conway99.Ternary.plane_rank \
  Conway99.Ternary.size_three \
  Conway99.Ternary.label_orthogonal \
  Conway99.Ternary.label_in_range \
  Conway99.Ternary.point_gram \
  Conway99.Ternary.fixed_labels \
  Conway99.Ternary.projected_rank \
  Conway99.Ternary.rank_identity \
  Conway99.Ternary.gram_rank > line_rank.export
lake env leanchecker-paranoid --from-export line_rank.export
```

All nine declarations reported only propext, Classical.choice and Quot.sound. The default kernel accepted the joint export. A fresh reader checked the statements and definitions against the source question and the recorded claims without seeing the proofs.
