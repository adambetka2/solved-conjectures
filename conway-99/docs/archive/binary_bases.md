# Binary triangle bases

For a graph with parameters $(99,14,1,2)$, let $A$ be the adjacency matrix over $\mathbb F_2$. It satisfies $A^2=A$. For each triangle $L$ order its vertices as $(x,y,z)$ and put $B_L=[e_x+e_z,e_y+e_z]$. A [binary triangle basis](../../lean/Conway99/BinaryImage.lean) is a set of $27$ triangles for which the $54$ columns of the blocks $AB_L$ form a basis of $\mathop{\mathrm{im}}A$. The property is [independent of the orderings](../../lean/Conway99/BasisParity.lean).

## Counts

Write $N,N(L),N(L,M)$ for the total number of bases and the numbers containing a given triangle or pair. [`binary_basis_parity_theorem`](../../lean/Conway99/BinaryBases.lean) gives $\dim\mathop{\mathrm{im}} A=54$, $N$ and every $N(L)$ odd, and for distinct $L,M$,
```math
 N(L,M)\equiv 1+\det(B_L^T A B_M)\pmod 2.
```
By [`odd_card_pairTriangleBases_iff_graph`](../../lean/Conway99/PairInteraction.lean), this is odd exactly when the two triangles intersect in one vertex or are disjoint with at most one edge between them. Even parity alone does not determine whether the count vanishes.

Every binary basis lifts to a rational basis of $\ker(A_{\mathbb Q}-3I)$ by taking the differences $[e_x-e_z,e_y-e_z]$ and projecting with [`projE`](../../lean/Conway99/RationalProjector.lean). Thus a rational projected basis exists through each triangle and through each pair with odd inclusion count. See [`exists_rationalTriangleBasis_mem` and `exists_rationalTriangleBasis_pair`](../../lean/Conway99/BinaryBases.lean).

## Argument

The integral matrix $R=11A_{\mathbb Z}+44I-2J_{99}$ has $R^2=77R$ and trace $77\cdot54$. The [integral factorization](../../lean/Conway99/KernelBasis.lean) reduces to $A=BX$ and $XB=I_{54}$ over $\mathbb F_2$. With $J_2$ the two-coordinate swap, the unique triangle through each edge gives $\sum_L B_LJ_2 B_L^T=A$. In coordinates $C_L=XB_L$, the sum of $C_LJ_2 C_L^T$ is $XX^T=(B^TB)^{-1}$.

[Rectangular Cauchy–Binet](../../lean/Conway99/CauchyBinet.lean) expands the determinant of a partial sum in these coordinates. Terms splitting a two-column block cancel in characteristic two. The remaining minors count bases supported on the chosen set of triangles modulo two. Removing one or two blocks gives the inclusion identities in [`BasisParity`](../../lean/Conway99/BasisParity.lean).

For an ordered set of paired differences $D$ from a binary basis, $\det(D^T R D)$ is odd by [`isBinaryTriangleBasis_iff_odd_integralGram_det`](../../lean/Conway99/BinaryBases.lean). Over $\mathbb Q$ the Gram matrix of the projected columns is $D^T R D/77$, so the columns are independent.

## Forests through a triangle or pair

Write $D$ for the matrix of paired differences, denoted $B$ in [triangle forests](triangle_forest.md), and $P$ for the orthogonal projector onto the rational $3$-eigenspace. For **every** binary basis $U$, every choice of orderings and every bijection from $`\mathrm{Fin}\,27`$ onto $U$, [`binary_basis_forest`](../../lean/Conway99/BasisForest.lean) gives a selection with $\mathop{\mathrm{rank}}(PD)=54$ and $\det(D^T(A_{\mathbb Z}+4I)D)$ odd. Its two-edge graph is a forest with $45$ odd components, at least $18$ of them isolated. For every indexing of the components,
```math
  \det M=121k,\qquad
  \det(D^T(A_{\mathbb Z}+4I)D)=11\cdot7^{10}k,\qquad
  k>0,\quad k\equiv1\pmod4.
```

The rational projected columns are the earlier basis after reindexing. Modulo two the edge Gram matrix becomes the binary Gram matrix up to the same permutation of rows and columns. Its determinant is one, forcing the odd branch of the forest congruence. [`forest_through_face` and `forest_through_pair`](../../lean/Conway99/BasisForest.lean) yield such a forest through any prescribed triangle or any two distinct unlinked triangles. They impose no condition on which flips are pivotal at an orientation.

## Verification

```sh
lake build +Conway99.BasisForest
lake env lean --stdin <<'LEAN'
import Conway99.BasisForest
#print axioms Conway99.Transport.det_sum_binary_blocks
#print axioms Conway99.Transport.binaryAdj_sq
#print axioms Conway99.Transport.Corners.sum_binaryBlock_form
#print axioms Conway99.Transport.Corners.sum_projected_binaryBlock_form
#print axioms Conway99.Transport.Corners.binaryBlock_interaction_self
#print axioms Conway99.Transport.dotProduct_self_eq_zero_of_mem_binaryImage
#print axioms Conway99.Transport.binaryImage_form_nondegenerate
#print axioms Conway99.Transport.finrank_binaryImage
#print axioms Conway99.Transport.isBinaryTriangleBasis_iff_exists_basis
#print axioms Conway99.Transport.isBinaryTriangleBasis_iff_gram_det
#print axioms Conway99.Transport.isBinaryTriangleBasis_congr_corners
#print axioms Conway99.Transport.binaryTriangleBases_congr_corners
#print axioms Conway99.Transport.odd_card_binaryTriangleBases
#print axioms Conway99.Transport.odd_card_singleTriangleBases
#print axioms Conway99.Transport.card_pairTriangleBases_mod_two
#print axioms Conway99.Transport.odd_card_pairTriangleBases_iff
#print axioms Conway99.Transport.even_card_pairTriangleBases_iff
#print axioms Conway99.Transport.inter_card_le_one_of_ne
#print axioms Conway99.Transport.inter_or_disjoint_of_ne
#print axioms Conway99.Transport.card_crossEdges_le_three_of_disjoint
#print axioms Conway99.Transport.linked_iff_disjoint_and_two_le_crossEdges
#print axioms Conway99.Transport.linked_iff_two_le_sdiff_crossEdges
#print axioms Conway99.Transport.interaction_det_eq_one_iff_linked
#print axioms Conway99.Transport.interaction_det_eq_one_iff_graph
#print axioms Conway99.Transport.interaction_det_eq_zero_iff_graph
#print axioms Conway99.Transport.interaction_eq_zero_of_inter
#print axioms Conway99.Transport.interaction_eq_zero_of_disjoint_zero
#print axioms Conway99.Transport.interaction_ne_zero_of_disjoint_one
#print axioms Conway99.Transport.odd_card_pairTriangleBases_iff_graph
#print axioms Conway99.Transport.even_card_pairTriangleBases_iff_graph
#print axioms Conway99.Transport.even_card_pairTriangleBases_iff_linked
#print axioms Conway99.Transport.even_card_pairTriangleBases_iff_sdiff_crossEdges
#print axioms Conway99.Transport.threeSpace_finrank
#print axioms Conway99.Transport.isBinaryTriangleBasis_iff_odd_integralGram_det
#print axioms Conway99.Transport.isRationalTriangleBasis_of_isBinaryTriangleBasis
#print axioms Conway99.Transport.exists_rationalTriangleBasis
#print axioms Conway99.Transport.exists_rationalTriangleBasis_mem
#print axioms Conway99.Transport.exists_rationalTriangleBasis_pair
#print axioms Conway99.Transport.binary_basis_parity_theorem
#print axioms Conway99.Transport.selection_entry
#print axioms Conway99.Transport.selection_rank
#print axioms Conway99.Transport.selection_gram
#print axioms Conway99.Transport.binary_basis_forest
#print axioms Conway99.Transport.forest_through_face
#print axioms Conway99.Transport.forest_through_pair
LEAN
```
