# Simultaneous crossings on a weighted basis

Let $G$ have parameters $(99,14,1,2)$. Give the triangles arbitrary orderings. Fix any [binary triangle basis](binary_bases.md) $U$ and any sign set $s$. Write $D=[B_L]_{L\in U}$ for the paired differences and $E$ for the rational $3$-eigenspace. Use $`J=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)`$ and
```math
 M(t)=\sum_{L\in U} B_L J B_L^\top + t\, W_{\mathrm{out}},
 \qquad W_{\mathrm{out}}=\sum_{L\notin U} (-1)^{[L\in s]} B_L J B_L^\top .
```

## Statement

[`weighted_basis_transfer`](../../lean/Conway99/WeightedTransfer.lean) gives a rational matrix $Q$ with image $E$ and $Q^\top D=I_{54}$. For **all sufficiently small positive rational** $t$ the matrix $K=Q^\top M(t)Q$ is invertible. Write $X=QK^{-1}$ and $X_L$ for the columns indexed by $L$. These 54 columns are independent and span $E$.

For each of the 27 selected triangles there is a rational $r_L$ with $-1 < r_L < 1$. Replace only the weight of $L$ in $M(t)$ by $r_L$, calling the new matrix $M_L$. Then [`FrameCrosses`](../../lean/Conway99/BasisWeights.lean) gives
```math
  \det(Q^\top M_L Q)=0,\qquad
  Q^\top M_L X_L=0,\qquad M_L X_L=(M(t)X-D)_L .
```
Each replacement starts from the same weighted matrix. The singular matrices and coefficients may differ. The theorem does not change all 27 coefficients at once.

The output space $\mathop{\mathrm{im}}(M(t)X-D)$ equals the rational image of the **original** [crossing block](forest_transfer.md) on $U$ with common orientation $s$. This is equality of subspaces. It gives no identification of individual columns or of short relations between them. The 54 outputs lie in the 44-dimensional $-4$ eigenspace by [the transfer result](forest_transfer.md), so at least ten independent relations follow by rank-nullity alone.

The construction uses a second weight on the unselected triangles. Whether an independent basis can be made pivotal at equal magnitudes, $t=1$, remains unresolved. Even such a basis would still need an argument contradicting the graph parameters.

## Argument

Take the dual basis to the projections of $D$ onto $E$. At $t=0$ the compression is a direct sum of quarter turns. For the inclusion $P_L$ of the two coordinates of $L$, the scalar $g_L=(P_L^\top K^{-1}P_L)_{21}$ is then one. By [continuity](../../lean/Conway99/PlaneFrame.lean) all the gains stay above $1/2$ for small $t$. The rank-two update gives $r_L=1-1/g_L$ and the three displayed identities.

Let $Z$ be the [forest component matrix](triangle_forest.md). Component sums annihilate $D$, so
```math
 Z^\top(M(t)X-D)=t\,Z^\top W_{\mathrm{out}}X.
```
For $t\ne0$ this has the same image as the original transfer after component sums. Both transfers are orthogonal to $E$ and `component_faithful` in [`ForestTransfer`](../../lean/Conway99/ForestTransfer.lean) makes $Z^\top$ injective on the whole complementary space. This part only requires invertibility of $K$ and $t\ne0$, as in `weighted_image`. At zero the output vanishes.

## Verification

```sh
lake build +Conway99.WeightedTransfer
lake env lean --stdin <<'LEAN'
import Conway99.WeightedTransfer
#print axioms Conway99.Transport.component_faithful
#print axioms Conway99.Transport.planeSlot_pair
#print axioms Conway99.Transport.frame_inverse
#print axioms Conway99.Transport.frame_gain
#print axioms Conway99.Transport.frame_neighborhood
#print axioms Conway99.Transport.frame_response_identity
#print axioms Conway99.Transport.frame_crosses
#print axioms Conway99.Transport.weighted_crossings
#print axioms Conway99.Transport.direction_slot
#print axioms Conway99.Transport.outside_skew
#print axioms Conway99.Transport.dual_difference_frame
#print axioms Conway99.Transport.component_weighted
#print axioms Conway99.Transport.weighted_range
#print axioms Conway99.Transport.component_map_injective
#print axioms Conway99.Transport.weighted_image
#print axioms Conway99.Transport.weighted_basis_transfer
LEAN
```

The joint check with [forest transfer](forest_transfer.md) covered 37 declarations. The axiom audit reported only `propext`, `Classical.choice` and `Quot.sound` and `leanchecker-paranoid` accepted the export. An independent reader checked the quantifiers against this statement without inspecting the proofs.
