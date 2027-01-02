# Triangle forests and complementary determinants

Suppose $G$ is an $\mathop{\mathrm{srg}}(99,14,1,2)$. Let $A$ be its adjacency matrix over $\mathbb Q$. In [`RationalProjector`](../../lean/Conway99/RationalProjector.lean) the orthogonal projector onto $E=\ker(A-3I)$ is
```math
P=\tfrac17(A+4I-\tfrac{2}{11}J).
```
Its complementary space is $D=\mathbb Q\mathbf 1\oplus\ker(A+4I)$ of dimension $45$.

Choose $27$ distinct triangles with orderings $(x_i,y_i,z_i)$ and form the $54$ columns of $B$ in pairs $e_{x_i}-e_{z_i}, e_{y_i}-e_{z_i}$. Let $H$ have all $99$ vertices and the selected edges $x_i z_i, y_i z_i$. The triangles may intersect.

## Full projected rank

Assume $\mathop{\mathrm{rank}}(PB)=54$. [`triangle_forest_classification`](../../lean/Conway99/TriangleForest.lean) gives a forest $H$ with $45$ components, including isolated vertices. [A component](../../lean/Conway99/TriangleForest.lean) containing $m_i$ selected triangles has size $s_i=2m_i+1$. For any indexing of the components by $`\mathrm{Fin}\,45`$, write $Z$ for their indicator columns. Then
```math
 \mathop{\mathrm{im}}B=\ker Z^T,\qquad
 \det(B^TB)=\det(Z^TZ)=\prod_i s_i,\qquad
 \det(B^TPB)=\det(Z^T(I-P)Z).
```
The columns of $(I-P)Z$ form a basis of $D$.

Indeed, column independence of $B$ rules out a cycle by summing signed edge differences. Functions in $\ker B^T$ are constant on components, and the rank on each component is its size minus one. The two edges of every selected triangle belong to the same component. Completing $B$ with one coordinate vector per component gives an integral unimodular matrix. Replacing those vectors by the component indicators multiplies the absolute determinant by $\prod_i s_i$. Orthogonality then gives the first Gram identity. The projected columns span their respective summands. This gives the second by [`det_complementary_ratio`](../../lean/Conway99/ForestDeterminant.lean).

## Arithmetic of the partition

Let $e_{ij}$ count ordered adjacent pairs from component $i$ to component $j$ in $G$. Set $c_i=\sum_{j\ne i} e_{ij}$. The cut Laplacian $L$ has diagonal $c_i$ and off-diagonal entries $-e_{ij}$. Define $M=11\mathop{\mathrm{diag}}(s)-L$. By [`componentQuotient_map_eq` and `complementary_gram_entry`](../../lean/Conway99/ComponentArithmetic.lean),
```math
 M=Z^T(A-3I)Z,\qquad
 7Z^T(I-P)Z=-M+\tfrac{2}{11}ss^T.
```
Since $M\mathbf1=11s$ and $\sum s_i=99$, replacing the final row and column of $M$ by $s$ with corner entry $9$ gives an integer matrix of determinant $k=\det M/121$. The rank-one determinant formula, strict decrease of the Gram determinant and an [even-diagonal congruence](../../lean/Conway99/ForestDeterminant.lean) give the following consequences in [`component_partition_arithmetic`](../../lean/Conway99/ComponentArithmetic.lean).
```math
 k>0,\quad k\equiv 0,1\pmod4,\quad
 \det(B^T(A+4I)B)=11\cdot7^{10}k,\quad
 \det(B^TPB)=\frac{11k}{7^{44}}<\prod_i s_i.
```
At least $18$ components are isolated vertices and $1\le s_i\le55$. The selected triangles have disjoint edges, which gives $3(s_i-1)\le e_{ii}$. [`component_spectral_bounds`](../../lean/Conway99/ComponentArithmetic.lean) gives $2s_i^2\le 11e_{ii}+44s_i$ and $11e_{ii}<33s_i+2s_i^2$.

The [binary basis construction](binary_bases.md#forests-through-a-triangle-or-pair) supplies a full-rank selection through every triangle and forces $k\equiv1\pmod4$ for these selections. They do not assert that a family of simultaneous crossings has full rank.

## Verification

```sh
lake build +Conway99.ComponentArithmetic +Conway99.TrianglePacking
lake env lean --stdin <<'LEAN'
import Conway99.ComponentArithmetic
import Conway99.TrianglePacking
#print axioms Conway99.TriangleForest.projE_isOrthProj
#print axioms Conway99.TriangleForest.projE_eq_of_isOrthProj
#print axioms Conway99.TriangleForest.one_sub_projE_isOrthProj
#print axioms Conway99.TriangleForest.disjoint_span_ones_eigenspaceF
#print axioms Conway99.TriangleForest.finrank_eigenspaceE
#print axioms Conway99.TriangleForest.finrank_eigenspaceF
#print axioms Conway99.TriangleForest.finrank_eigenspaceD
#print axioms Conway99.TriangleForest.det_complementary_ratio
#print axioms Conway99.TriangleForest.det_gram_eq_of_unimodular_completion
#print axioms Conway99.TriangleForest.det_eq_121_mul_borderedQuotient
#print axioms Conway99.TriangleForest.det_mod_four_of_symm_even_diag
#print axioms Conway99.TriangleForest.TriangleSelection.edgeGraph_isAcyclic
#print axioms Conway99.TriangleForest.TriangleSelection.card_connectedComponent
#print axioms Conway99.TriangleForest.TriangleSelection.nonempty_equiv_connectedComponent
#print axioms Conway99.TriangleForest.TriangleSelection.componentSize_eq_two_mul_triangles_add_one
#print axioms Conway99.TriangleForest.TriangleSelection.componentSize_odd
#print axioms Conway99.TriangleForest.TriangleSelection.range_diffMatrix_eq_ker_componentMatrix_transpose
#print axioms Conway99.TriangleForest.TriangleSelection.projectedComponentVec_linearIndependent
#print axioms Conway99.TriangleForest.TriangleSelection.projectedComponentBasis
#print axioms Conway99.TriangleForest.TriangleSelection.det_gram_eq_prod_componentSize
#print axioms Conway99.TriangleForest.TriangleSelection.det_complementary_eq
#print axioms Conway99.TriangleForest.triangle_forest_classification
#print axioms Conway99.TriangleForest.complementary_gram_entry
#print axioms Conway99.TriangleForest.det_complementary_eq_componentQuotient
#print axioms Conway99.TriangleForest.det_edgeGramInt_rel
#print axioms Conway99.TriangleForest.crossEdges_diag_ge
#print axioms Conway99.TriangleForest.component_spectral_bounds
#print axioms Conway99.TriangleForest.component_partition_arithmetic
#print axioms Conway99.TriangleForest.componentQuotient_map_eq
#print axioms Conway99.TriangleForest.compSize_bounds
#print axioms Conway99.Packing.triangle_packing
LEAN
```
