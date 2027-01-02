# Rank of transferred triangle planes

Let $G$ have parameters $(99,14,1,2)$. Order the vertices of each triangle arbitrarily. Choose any set $U$ of at least $27$ triangles and, independently for each $L$, a set $s_L$ of triangles assigned negative signs. Concatenate the paired integral columns from [plane transfer](archive/plane_transfer.md),
```math
 Y_U=[Y(s_L,L)]_{L\in U},\qquad C_U=[H(s_L,L)X(s_L,L)]_{L\in U}.
```
[`Corners.transfer_binary_rank`, `Corners.transfer_rational_rank` and `Corners.crossing_rational_rank`](../lean/Conway99/TransferDimension.lean) give
```math
 \mathop{\mathrm{rank}}\nolimits_{\mathbb F_2}(Y_U\bmod2)\ge12,\quad
 \mathop{\mathrm{rank}}\nolimits_{\mathbb Q}Y_U\ge12,\quad
 \mathop{\mathrm{rank}}\nolimits_{\mathbb Q}C_U\ge12.
```
This applies in particular to the triangles at a [single orientation with simultaneous crossings](archive/simultaneous_crossings.md). The bound does not require the flips to be pivotal or the source columns to be independent.

## Proof

It suffices to treat $27$ triangles. Write $T=A+I$ over $\mathbb F_2$. By [`Corners.transfer_parity`](../lean/Conway99/PlaneImage.lean), the reduction of each block is $TB_L$, independent of the chosen signs, where $B_L$ is the pair of binary endpoint differences. Let $W$ be the resulting column space. Form the graph of all edges in the selected triangles on their $n$ vertices and write $k$ for its component count. Walking inside a component shows that $W$ contains $T\mathbf 1_P$ for each internal pair $P$. It also contains $T\mathbf 1_Q$ whenever a four-set $Q$ is contained in one component or splits into pairs in two components.

[`BinarySupport`](../lean/Conway99/BinarySupport.lean) and [`DualSupport`](../lean/Conway99/DualSupport.lean) use the neighbor-count second moment. Nonzero kernel words for $T$ or $A$ have weight at least eight. At weight eight the support induces a matching for $T$ and an independent set for $A$. Every fiber on four-sets has size at most four for each operator.

- If $n-k\le52$, let $p,q$ count the pairs and four-sets above. Let $j$ count the four-sets among them with an internal degree at least two in $G$. Such a four-set is alone in its $T$-fiber. The other four-sets have at most four preimages, and all pairs have distinct images. Hence $4|W|\ge4+4p+q+3j$. [`primal_count_bound_twelve`](../lean/Conway99/ComponentDensity.lean) proves that the right side exceeds $8192$ by bounding internal triangle incidences, cross-component edges and the number of neighbors outside the union.
- If $n-k\ge53$, restrict $A$ to vectors constant on each of the [components](../lean/Conway99/TriangleComponents.lean) and arbitrary outside their union. Pairing against $W$ and using [binary rank](archive/binary_bases.md) $`54`$ bounds the image dimension by $\dim W+54-(n-k)$. Counting images of small supports on the outside vertices and the three-vertex components yields [`dual_rank_ge_twelve`](../lean/Conway99/DualSupport.lean).

A [nonzero minor modulo two](../lean/Conway99/ModularRank.lean) stays nonzero over $\mathbb Q$. Finally, $77H(s_L,L)X(s_L,L)=u_{s_L,L}Y(s_L,L)$ and the turn $u_{s_L,L}$ is odd. This preserves rank over $\mathbb Q$.

## Verification

```sh
lake build +Conway99.TransferDimension
lake env lean --stdin <<'LEAN'
import Conway99.TransferDimension
#print axioms Conway99.Transport.Corners.transfer_binary_rank
#print axioms Conway99.Transport.Corners.transfer_rational_rank
#print axioms Conway99.Transport.Corners.crossing_rational_rank
#print axioms Conway99.Transport.dual_rank_ge_twelve
#print axioms Conway99.Transport.primal_count_bound_twelve
#print axioms Conway99.Transport.fiber_card_le_four
#print axioms Conway99.Transport.adjOp_rank
#print axioms Conway99.Transport.ker_weight_ge_eight
#print axioms Conway99.Transport.adj_ker_weight_ge_eight
#print axioms Conway99.Transport.rank_zmod_le_rank_rat
#print axioms Conway99.Transport.adj_fiber_card_le_four
#print axioms Conway99.Transport.ker_weight_eight_structure
#print axioms Conway99.Transport.adj_ker_weight_eight_structure
#print axioms Conway99.Transport.Corners.transferBlock_pairs_mem
#print axioms Conway99.Transport.Corners.transferBlock_quads_mem
#print axioms Conway99.Transport.dual_range_count
LEAN
```
