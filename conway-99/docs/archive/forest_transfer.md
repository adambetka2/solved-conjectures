# Transfer through a triangle forest

Take a finite simple graph with parameters $(99,14,1,2)$, any ordering of each triangle, and any [binary triangle basis](binary_bases.md) $U$. Write $E,F$ for the rational eigenspaces of adjacency with eigenvalues $3,-4$. Use the [response and transfer matrices](plane_transfer.md) $X_L,Y_L$ and write $C_L=H_L X_L$, with $H_L$ the integer matrix `Corners.crossing` at the exceptional coefficient. Concatenate the paired columns on the triangles of $U$ into $X,Y,C$.

## Arbitrary orientations

Choose a separate orientation of the whole graph for each $L$. [`response_basis`](../../lean/Conway99/ResponseBasis.lean) gives $54$ independent columns of $X$ spanning $E$. Each pair lies in the corresponding compression kernel by [`Corners.response_zero`](../../lean/Conway99/SingularPlane.lean). There is no assumption that the exceptional coefficient belongs to $(-1,1)$. The theorem does not put a basis among the [pivotal triangles at one orientation](simultaneous_crossings.md).

The columns of $Y,C$ have the [same rational span](../../lean/Conway99/TransferDimension.lean), contained in $F$. Its dimension lies between [12](../transfer_dimension.md) and 44. For **every** $T\subseteq U$ with $|T|\le 3$, [`crossing_three_rank`](../../lean/Conway99/TransferSupport.lean) gives rank $2|T|$ for the corresponding columns of $C$.

Indeed $X$ reduces to the basis $AB_U$ modulo two, where $B_U$ is the matrix of paired differences. Reduction gives $Y=(A+I)B_U$ modulo two. A nontrivial relation on the reduced transfer columns for $T$ would yield a nonzero binary word in $\ker(A+I)$ of weight at most $2|T|$. Each triangle contributes at most two sites, and the difference columns are independent because their projections are independent. The [minimum weight bound](../../lean/Conway99/BinarySupport.lean) is eight. Reduction cannot raise the rank. Each pair of actual outputs $C_L$ is a nonzero rational multiple of $Y_L$.

## One common orientation

Fix one set $s$ of negative triangles for the entire basis. Index $U$ and the 45 [forest components](triangle_forest.md) arbitrarily. Let $Z$ be their component indicator matrix and $W_{\rm out}$ the signed sum of the oriented triangle matrices **outside** $U$. Define
```math
  T_s\colon E\longrightarrow\mathbb Q^{45},\qquad T_s x=Z^\top W_{\rm out}x.
```
[`transfer_membership`, `transfer_rank_identity` and `component_nullity`](../../lean/Conway99/ForestTransfer.lean) give
```math
 \mathop{\mathrm{im}} C=\mathop{\mathrm{im}}Y
   =\{v\in F:Z^\top v\in\mathop{\mathrm{im}} T_s\},\qquad
 \mathop{\mathrm{rank}}Y=\mathop{\mathrm{rank}}T_s,\qquad
 10\le\dim\ker T_s=54-\mathop{\mathrm{rank}} C\le42.
```
Thus changing any or all signs in $U$ preserves the entire output space, by `crossing_invariance`.

To prove this, sum $Y=77W_s X-D_s B_U$ on the components. Each column of $B_U$ sums to zero there. This also removes the contributions of every triangle of $U$ in $W_s$. Hence $Z^\top Y=77Z^\top W_{\rm out}X$. The map $Z^\top$ is injective on $F$, since its kernel is the span of $B_U$ and projection onto $E$ is injective on that span. The formula follows because $X$ spans $E$.

## Verification

```sh
lake build +Conway99.ForestTransfer +Conway99.TransferSupport
lake env lean --stdin <<'LEAN'
import Conway99.ForestTransfer
import Conway99.TransferSupport
#print axioms Conway99.Transport.response_reduction
#print axioms Conway99.Transport.response_rank
#print axioms Conway99.Transport.response_basis
#print axioms Conway99.Transport.transfer_range_le
#print axioms Conway99.Transport.Corners.crossing_range_eq
#print axioms Conway99.Transport.Corners.crossing_rational_rank
#print axioms Conway99.Transport.binary_columns_injective
#print axioms Conway99.Transport.transfer_reduction
#print axioms Conway99.Transport.binary_columns_support
#print axioms Conway99.Transport.transfer_kernel_support
#print axioms Conway99.Transport.transfer_three_independent
#print axioms Conway99.Transport.crossing_three_rank
#print axioms Conway99.Transport.component_direction
#print axioms Conway99.Transport.component_spin
#print axioms Conway99.Transport.component_transfer
#print axioms Conway99.Transport.component_faithful
#print axioms Conway99.Transport.component_range
#print axioms Conway99.Transport.transfer_membership
#print axioms Conway99.Transport.transfer_rank_identity
#print axioms Conway99.Transport.component_nullity
#print axioms Conway99.Transport.transfer_invariance
#print axioms Conway99.Transport.crossing_invariance
LEAN
```
