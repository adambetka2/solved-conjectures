# Prism partners and rank loss

Work with a finite simple graph with parameters $(99,14,1,2)$ and a triangle $L$. Over $\mathbb F_7$ put $S=I+2A-J$ and $H=BSB^\top$, where $B$ has the triangles as rows and the vertices as columns. Let $D$ consist of the triangles $P$ disjoint from $L$ with three edges to $L$. By [`prism_iff`](../../lean/Conway99/PrismRank.lean) and [`mem_bases`](../../lean/Conway99/TriangleMatching.lean), these are exactly the [prism partners](prism_rank.md) with $H_{LP}=4$. Write $R=H_{D^c,D^c}$ and $X=H_{D^c,D}$.

Join two distinct partners when an edge of the graph runs between them. A partner is saturated if each of its vertices has a neighbor on another partner. A connected component is closed if all its partners are saturated. Write $d_L=|D|$, $t_L$ for the number of closed components and $r_L=\mathop{\mathrm{rank}}(R^2)$.

[`PrismRank.square_rank_add_components`](../../lean/Conway99/PrismKernel.lean) gives
```math
r_L+\max(t_L-1,0)=d_L.
```
This computes the rank of the **square** after deletion. The [rank of $`R`$ itself](../../lean/Conway99/PrismDeletion.lean) equals $\mathop{\mathrm{rank}}S$ for every $L$.

## Proof

1. [Rank reduction](../../lean/Conway99/RankDeficit.lean). Write $K=\ker X$. The identities $H^2=0$ and $H^\top=H$ give $R^2=-XX^\top$. With the usual dot product, $\mathop{\mathrm{im}}X^\top=K^\perp$. Restriction of $X$ to this space gives $d_L-r_L=\dim K+\dim(K\cap K^\perp)$. Since the retained rows have full row-space dimension and $B^\top BS=3S$ over $\mathbb F_7$, $c\in K$ iff $SB_D^\top c=0$.
2. [Geometry](../../lean/Conway99/PartnerGeometry.lean). The partners are pairwise disjoint and $d_L\le12$. Each vertex on a partner has a unique neighbor in $L$, and its only possible neighbor on another partner is the third vertex of the resulting edge's triangle. Each closed component $C$ has even size, by the matching of these third vertices over a fixed vertex of $L$. Write $U$ for the union of the partners in $C$. The integral sum of squares in `partnerUnion_moment_sq` vanishes here because $U$ induces a cubic graph. In particular every vertex outside $L$ with no neighbor on $L$ has exactly $|C|/2$ neighbors in $U$, and $`S\mathbf 1_U=3|C|\,S\mathbf 1_L`$ modulo seven.
3. [Kernel](../../lean/Conway99/PrismKernel.lean). Evaluating $SB_D^\top c$ on the root and its partners forces $c$ to vanish off the closed components, to take a constant value $\alpha_C$ on each closed component, and to satisfy $\sum_C|C|\alpha_C=0$. The identity in step 2 proves sufficiency. Each nonempty component size and each nonempty sum of these sizes is even and at most 12, hence invertible modulo seven. The weighted zero-sum subspace therefore has dimension $\max(t_L-1,0)$ and is nondegenerate for the restricted dot product.

## Global counts

The number of closed components of size two equals the number of [induced three-by-three grids](../../lean/Conway99/GridRecognition.lean) through $L$. Each grid contains six lines. If $P$ counts prisms, $g$ counts grids, and $u_L$ counts unsaturated partners, then
```math
\sum_L r_L+\sum_L\max(t_L-1,0)=2P,\qquad
6P+\sum_L u_L\le4\sum_L r_L+12g,\qquad
\sum_L r_L+6g\le2P+231 .
```
The last inequality and $3P\le2079+9g$ give $\sum_L r_L\le1617$. Thus some $r_L\le6$ or every $r_L=7$. Neither alternative decides the existence problem.

## What the count implies

The identity above also gives $\sum_L r_L\le 2P$. In particular $P\le808$ would give $2P\le1616<7\cdot231$, excluding the all-seven alternative. In fact some $d_L\le6$ in this range, since $\sum_L d_L=2P$. If $P\le115$, some $d_L=0$. These are direct consequences of averaging. Neither gives a contradiction.

For $P=0$ every deletion set is empty. Then $R=H$, $H^2=0$ and $d_L=t_L=r_L=0$ for every triangle, regardless of the rank of $H$. A [smaller prism upper bound](../literature_status.md#what-a-prism-bound-can-prove) alone cannot turn this identity into a disproof.

## Verification

```sh
lake build +Conway99.PrismKernel
lake env lean --stdin <<'LEAN'
import Conway99.PrismKernel
#print axioms Conway99.PrismRank.rank_mul_transpose_add_deficit
#print axioms Conway99.PrismRank.square_rank_add_deficit
#print axioms Conway99.PrismRank.ker_cross_eq_ker_partnerCols
#print axioms Conway99.PrismRank.mem_partnerKernel_iff_seidel
#print axioms Conway99.PrismRank.partners_pairwise_disjoint
#print axioms Conway99.PrismRank.card_partners_le_twelve
#print axioms Conway99.PrismRank.partner_vertex_unique_outside_neighbor
#print axioms Conway99.PrismRank.partner_mass_eq_three_of_ge_two
#print axioms Conway99.PrismRank.closedComp_even_card
#print axioms Conway99.PrismRank.partnerUnion_moment_sq
#print axioms Conway99.PrismRank.closedComp_int_identity
#print axioms Conway99.PrismRank.closedComp_exterior_hit
#print axioms Conway99.PrismRank.closedComp_seidel_eq
#print axioms Conway99.PrismRank.closedComp_card_two_iff_grid
#print axioms Conway99.PrismRank.closedComps_card_two_eq_gridCount
#print axioms Conway99.PrismRank.grid_line_count
#print axioms Conway99.PrismRank.mem_partnerKernel_iff
#print axioms Conway99.PrismRank.mem_partnerKernel_iff_components
#print axioms Conway99.PrismRank.finrank_partnerKernel
#print axioms Conway99.PrismRank.partnerKernel_inf_dotOrth_eq_bot
#print axioms Conway99.PrismRank.square_rank_add_components
#print axioms Conway99.PrismRank.full_partner_rank_iff
#print axioms Conway99.PrismRank.four_mul_closedComps_le
#print axioms Conway99.PrismRank.four_mul_square_rank_lower
#print axioms Conway99.PrismRank.global_square_rank_identity
#print axioms Conway99.PrismRank.global_square_rank_grid_lower
#print axioms Conway99.PrismRank.global_square_rank_grid_bound
#print axioms Conway99.PrismRank.global_square_rank_le_1617
#print axioms Conway99.PrismRank.all_eq_seven_or_exists_le_six
LEAN
```
