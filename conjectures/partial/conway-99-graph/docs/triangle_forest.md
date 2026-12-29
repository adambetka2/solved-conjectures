# Triangle forest and complementary spectral basis

For [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) assume a finite simple graph $G$ satisfying `G.IsSRGWith 99 14 1 2` with adjacency matrix $A$. This note documents a complete structural classification for every family of $27$ distinct triangles whose projected difference matrix has full rank on the $3$-eigenspace, together with the resulting determinant identity and arithmetic constraints on the component partition. No vertex-disjointness hypothesis is assumed, and no enumeration of forests or configurations is used.

## Statement

Let $E = \ker(A - 3I)$ and $F = \ker(A + 4I)$ over $\mathbb{Q}$, and put $D = \operatorname{span}(\mathbf{1}) \oplus F$. In [`RationalProjector.lean`](../lean/Conway99/RationalProjector.lean), the rational projector
$$
  P_E = \frac{1}{7}\left(A + 4I - \frac{2}{11}J\right)
$$
is proved to be the unique rational orthogonal projection onto $E$ (`projE_isOrthProj`, `projE_eq_of_isOrthProj`), $I - P_E$ is the orthogonal projection onto $D$ (`one_sub_projE_isOrthProj`), the sum $D = \operatorname{span}(\mathbf{1}) \oplus F$ is direct (`disjoint_span_ones_eigenspaceF`), and the rational dimensions satisfy $\dim E = 54$, $\dim F = 44$, and $\dim D = 45$ (`finrank_eigenspaceE`, `finrank_eigenspaceF`, `finrank_eigenspaceD`).

Let $U$ be a selection of $27$ distinct triangles $(x_i, y_i, z_i)$ of $G$ (`TriangleSelection` in [`TriangleForest.lean`](../lean/Conway99/TriangleForest.lean), requiring only pairwise adjacency on each triple and injectivity of the $3$-element vertex sets $\{x_i, y_i, z_i\}$). Form the $99 \times 54$ matrix $B$ (`diffMatrix`) whose columns are $e_{x_i} - e_{z_i}$ and $e_{y_i} - e_{z_i}$ for $i \in \operatorname{Fin} 27$, and let $H$ (`edgeGraph`) be the simple graph on the $99$ vertices whose edges are the $54$ chosen endpoint pairs.

Assume $\operatorname{rank}(P_E B) = 54$. Then [`triangle_forest_classification`](../lean/Conway99/TriangleForest.lean) proves all six conclusions simultaneously:

1. $H$ is a forest (`TriangleSelection.edgeGraph_isAcyclic`).
2. $H$ has exactly $45$ connected components, including isolated vertices (`TriangleSelection.card_connectedComponent`, `TriangleSelection.nonempty_equiv_connectedComponent`).
3. Every connected component $c$ of $H$ has cardinality $|V_c| = 2 m_c + 1$, where $m_c$ is the number of selected triangles lying in $c$, so every component has odd cardinality (`TriangleSelection.componentSize_eq_two_mul_triangles_add_one`, `TriangleSelection.componentSize_odd`).
4. For every indexing $e : \operatorname{Fin} 45 \simeq \pi_0(H)$ and the corresponding $99 \times 45$ component indicator matrix $Z$ (`componentMatrix`),
   $$
     \operatorname{im} B = \ker Z^T
   $$
   (`TriangleSelection.range_diffMatrix_eq_ker_componentMatrix_transpose`).
5. The $45$ orthogonal projections $(I - P_E) Z e_i \in D$ form a rational basis of $D$ (`TriangleSelection.projectedComponentVec_linearIndependent`, `TriangleSelection.projectedComponentBasis`).
6. The Gram matrices satisfy
   $$
     \det(B^T B) = \det(Z^T Z) = \prod_{c \in \pi_0(H)} |V_c|
   $$
   and the complementary determinant identity holds:
   $$
     \det(B^T P_E B) = \det(Z^T (I - P_E) Z)
   $$
   (`TriangleSelection.det_gram_eq_prod_componentSize`, `TriangleSelection.det_complementary_eq`).

## Proof outline

The rank bound $\operatorname{rank}(P_E B) \le \operatorname{rank}(B) \le 54$ gives $\operatorname{rank}(B) = 54$, so $B$ has linearly independent columns.

* **Forest acyclicity.** Each edge step $u \sim_H v$ has an integral coefficient vector $w_{uv} \in \mathbb{Z}^{54}$ supported on one column with $B w_{uv} = e_u - e_v$. Summing along any walk $p$ from $a$ to $b$ produces $w_p \in \mathbb{Z}^{54}$ with $B w_p = e_a - e_b$. For a cycle $p$ starting with edge $k_0$, `Walk.IsTrail.edges_nodup` forces the tail walk to avoid edge $k_0$, so $(w_p)_{k_0} = \pm 1 \ne 0$ while $B w_p = 0$, contradicting column independence of $B$.
* **Components and image-kernel duality.** A vector $f \in \mathbb{Q}^V$ lies in $\ker B^T$ if and only if $f$ is constant on every edge of $H$, hence constant on every connected component. Thus $\ker B^T$ is spanned by the canonical component indicators, which are linearly independent. Rank-nullity on $B^T$ gives $|\pi_0(H)| = 99 - 54 = 45$. Since $Z^T B = 0$, $\operatorname{im} B \subseteq \ker Z^T$, and both subspaces have dimension $54$, so $\operatorname{im} B = \ker Z^T$.
* **Odd component sizes.** For any selected triangle $(x_i, y_i, z_i)$, both edges $x_i z_i$ and $y_i z_i$ belong to $H$, so all three vertices lie in the same component $c$. Restricting $B$ to the $|V_c|$ rows of $c$ and the $2 m_c$ columns from triangles in $c$ gives an injective matrix $B_c$ whose transpose has $1$-dimensional kernel $\operatorname{span}(\mathbf{1}_{V_c})$. Rank-nullity on $B_c^T$ yields $|V_c| = 2 m_c + 1$.
* **Projected basis of $D$.** If $(I - P_E) Z \alpha = 0$, then $Z \alpha = P_E Z \alpha \in E = \operatorname{im}(P_E B)$, so $Z \alpha = P_E B \beta$ for some $\beta \in \mathbb{Q}^{54}$. By symmetry of $P_E$ and $Z^T B = 0$,
  $$
    (Z \alpha) \cdot (Z \alpha) = (Z \alpha) \cdot (P_E B \beta) = (P_E Z \alpha) \cdot (B \beta) = (Z \alpha) \cdot (B \beta) = \alpha \cdot (Z^T B \beta) = 0,
  $$
  forcing $Z \alpha = 0$ and hence $\alpha = 0$. Since $\dim D = 45$, the $45$ projected columns form a basis of $D$.
* **Gram determinants and complementary identity.** In [`ForestDeterminant.lean`](../lean/Conway99/ForestDeterminant.lean), picking one root vertex $r_i \in V_i$ per component gives a $99 \times 45$ indicator matrix $R$ such that $Y = [B \mid R] \in \mathbb{Z}^{99 \times 99}$ has an explicit integral right inverse $S$ built from root-to-vertex walk coefficients (`det_gram_eq_of_unimodular_completion`). Thus $(\det Y)^2 = 1$. Summing walk coefficients over each component writes $[B \mid Z] = Y \begin{pmatrix} I & A_{\mathrm{col}} \\ 0 & \operatorname{diag}(s) \end{pmatrix}$, where $s_i = |V_i|$. Taking determinants of $[B \mid Z]^T [B \mid Z] = \operatorname{diag}(B^T B, Z^T Z)$ yields $\det(B^T B) \prod s_i = (\prod s_i)^2$, so $\det(B^T B) = \prod s_i = \det(Z^T Z)$. For the complementary ratio (`det_complementary_ratio`), since $\operatorname{im}(P_E B) = E$ and $\operatorname{im}((I - P_E) Z) = D$, there exist rational matrices $L, K$ with $(P_E B) L = P_E Z$ and $((I - P_E) Z) K = (I - P_E) B$. Putting $U = [B \mid Z]$ and $W = [P_E B \mid (I - P_E) Z]$, right-multiplying $W$ by unit-determinant triangular block matrices $\begin{pmatrix} I & 0 \\ K & I \end{pmatrix}$ and $\begin{pmatrix} I & L \\ 0 & I \end{pmatrix}$ yields $V_1 = [B \mid (I - P_E) Z]$ and $V_2 = [P_E B \mid Z]$. Because $Z^T B = 0$, both $U^T V_1$ and $U^T V_2$ are block triangular with determinant equal to $\det(U^T W)$, giving
  $$
    \det(B^T B) \det(Z^T (I - P_E) Z) = \det(B^T P_E B) \det(Z^T Z).
  $$
  Canceling the nonzero common value $\prod s_i$ establishes $\det(B^T P_E B) = \det(Z^T (I - P_E) Z)$.

## Graph-specific determinant identity and arithmetic constraints

In [`ComponentArithmetic.lean`](../lean/Conway99/ComponentArithmetic.lean), for an indexing $e : \operatorname{Fin} 45 \simeq \pi_0(H)$, write $s_i = |V_{e(i)}|$ (`compSize`), $e_{ij} = |\{(u,v) \in V_{e(i)} \times V_{e(j)} : u \sim_G v\}|$ (`crossEdges`), and $\operatorname{cut}(i) = \sum_{j \ne i} e_{ij}$ (`componentCut`). Let $L \in \mathbb{Z}^{45 \times 45}$ (`componentLaplacian`) be the component cut Laplacian with entries $L_{ii} = \operatorname{cut}(i)$ and $L_{ij} = -e_{ij}$ for $i \ne j$, and set
$$
  M = 11 \operatorname{diag}(s) - L \in \mathbb{Z}^{45 \times 45}
$$
(`componentQuotient`). Both $L$ and $M$ depend exclusively on the component sizes $s_i$ and the cross-component edge counts $e_{ij}$ ($i \ne j$).

Using $I - P_E = \frac{1}{7}(3I - A + \frac{2}{11} J)$ and $e_{ii} + \operatorname{cut}(i) = 14 s_i$, [`complementary_gram_entry`](../lean/Conway99/ComponentArithmetic.lean) expresses every entry of $Z^T (I - P_E) Z$ purely through $s$ and $L$:
$$
  (Z^T (I - P_E) Z)_{ij} = \frac{1}{7}\left(L_{ij} - 11 s_i \delta_{ij} + \frac{2}{11} s_i s_j\right).
$$
With $N = 7 Z^T (I - P_E) Z$, we have $N \mathbf{1} = 7 s$, so $-M = N\left(I - \frac{2}{77} \mathbf{1} s^T\right)$. Since $1 - \frac{2}{77}\sum_{i=1}^{45} s_i = 1 - \frac{198}{77} = -\frac{11}{7}$, the rank-one determinant formula yields [`det_complementary_eq_componentQuotient`](../lean/Conway99/ComponentArithmetic.lean):
$$
  \det(B^T P_E B) = \det(Z^T (I - P_E) Z) = \frac{\det(11 \operatorname{diag}(s) - L)}{11 \cdot 7^{44}}.
$$
Moreover, since $J B = 0$, $7 B^T P_E B = B^T (A + 4I) B$ (`edgeGramInt`), so [`det_edgeGramInt_rel`](../lean/Conway99/ComponentArithmetic.lean) gives the exact integer identity
$$
  11 \det(B^T (A + 4I) B) = 7^{10} \det(11 \operatorname{diag}(s) - L).
$$

Because $M$ is symmetric with row sums $M \mathbf{1} = 11 s$ and $\sum_{i=1}^{45} s_i = 99 = 9 \cdot 11$, congruence by a unit-determinant upper-triangular integer matrix extracts a factor $11^2 = 121$ (`det_eq_121_mul_borderedQuotient` in [`ForestDeterminant.lean`](../lean/Conway99/ForestDeterminant.lean)):
$$
  \det(11 \operatorname{diag}(s) - L) = 121 k,
$$
where $k = \det(H_Z) \in \mathbb{Z}$ is the determinant of the $45 \times 45$ integer matrix $H_Z$ (`borderedQuotient M s`) obtained by replacing the last row and column of $M$ by $s$ and the corner entry by $9$.

Combining this factorization with positive-definiteness of $B^T P_E B$, strict monotonicity of Gram determinants under a non-trivial orthogonal projection (`det_gram_lt_of_proj`), and Schur-complement mod-$4$ induction for symmetric even-diagonal integer matrices (`det_mod_four_of_symm_even_diag`, applied to the $54 \times 54$ matrix $B^T(A+4I)B$ whose diagonal entries are all $6$), [`component_partition_arithmetic`](../lean/Conway99/ComponentArithmetic.lean) proves the following necessary arithmetic constraints on the component partition and cross-component edge counts:

* $\sum_{i=1}^{45} s_i = 99$, every $s_i$ is odd, $1 \le s_i \le 55$, and at least $18$ components are isolated vertices ($s_i = 1$).
* $k = \det(H_Z) > 0$, $\det(11 \operatorname{diag}(s) - L) = 121 k$, and $\det(B^T (A + 4I) B) = 11 \cdot 7^{10} k$.
* $\det(B^T P_E B) = \det(Z^T (I - P_E) Z) = \dfrac{11 k}{7^{44}}$.
* $\det(11 \operatorname{diag}(s) - L) < 11 \cdot 7^{44} \prod_{i=1}^{45} s_i$, equivalently $11 k < 7^{44} \prod_{i=1}^{45} s_i$.
* $k \equiv 0 \text{ or } 1 \pmod 4$ and $\det(11 \operatorname{diag}(s) - L) \equiv 0 \text{ or } 1 \pmod 4$.

In addition, for every component $i$, [`crossEdges_diag_ge`](../lean/Conway99/ComponentArithmetic.lean) (using $\lambda = 1$ edge-disjointness of distinct triangles in $G$) and [`component_spectral_bounds`](../lean/Conway99/ComponentArithmetic.lean) (from $(Z^T(I-P_E)Z)_{ii} > 0$ and $(Z^T P_E Z)_{ii} \ge 0$) establish:
$$
  3(s_i - 1) \le e_{ii}, \qquad \operatorname{cut}(i) \le 11 s_i + 3,
$$
$$
  11 e_{ii} < 33 s_i + 2 s_i^2, \qquad 121 s_i < 11 \operatorname{cut}(i) + 2 s_i^2,
$$
$$
  2 s_i^2 \le 11 e_{ii} + 44 s_i, \qquad 11 \operatorname{cut}(i) + 2 s_i^2 \le 198 s_i.
$$

## Scope

This work proves the full structural classification and arithmetic constraints for every selection of $27$ distinct triangles satisfying $\operatorname{rank}(P_E B) = 54$, without assuming vertex-disjointness or enumerating configurations. Existence of such a triangle family in an $\operatorname{srg}(99,14,1,2)$ and existence of the graph itself are separate questions and remain open.

## Verification

A fresh reviewer audited all definitions and theorem statements without reading the proofs and confirmed quantifier-by-quantifier fidelity to the target theorem. All four modules compile cleanly with `-DwarningAsError=true` and zero `sorry`. Every audited root depends only on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and the 22,084-declaration joint export was accepted by the Lean default kernel, the Lean paranoid kernel (`leanchecker-paranoid`), `con-leche`, and `con-ron`.

```sh
lake build +Conway99.ComponentArithmetic
for f in RationalProjector ForestDeterminant TriangleForest ComponentArithmetic; do
  lake env lean -DwarningAsError=true "conjectures/partial/conway-99-graph/lean/Conway99/$f.lean"
done
lake env lean --stdin <<'LEAN'
import Conway99.ComponentArithmetic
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
LEAN
lake env "$(lean --print-prefix)/bin/leanexport" Conway99.ComponentArithmetic -- \
  Conway99.TriangleForest.projE_isOrthProj \
  Conway99.TriangleForest.projE_eq_of_isOrthProj \
  Conway99.TriangleForest.one_sub_projE_isOrthProj \
  Conway99.TriangleForest.disjoint_span_ones_eigenspaceF \
  Conway99.TriangleForest.finrank_eigenspaceE \
  Conway99.TriangleForest.finrank_eigenspaceF \
  Conway99.TriangleForest.finrank_eigenspaceD \
  Conway99.TriangleForest.det_complementary_ratio \
  Conway99.TriangleForest.det_gram_eq_of_unimodular_completion \
  Conway99.TriangleForest.det_eq_121_mul_borderedQuotient \
  Conway99.TriangleForest.det_mod_four_of_symm_even_diag \
  Conway99.TriangleForest.TriangleSelection.edgeGraph_isAcyclic \
  Conway99.TriangleForest.TriangleSelection.card_connectedComponent \
  Conway99.TriangleForest.TriangleSelection.nonempty_equiv_connectedComponent \
  Conway99.TriangleForest.TriangleSelection.componentSize_eq_two_mul_triangles_add_one \
  Conway99.TriangleForest.TriangleSelection.componentSize_odd \
  Conway99.TriangleForest.TriangleSelection.range_diffMatrix_eq_ker_componentMatrix_transpose \
  Conway99.TriangleForest.TriangleSelection.projectedComponentVec_linearIndependent \
  Conway99.TriangleForest.TriangleSelection.projectedComponentBasis \
  Conway99.TriangleForest.TriangleSelection.det_gram_eq_prod_componentSize \
  Conway99.TriangleForest.TriangleSelection.det_complementary_eq \
  Conway99.TriangleForest.triangle_forest_classification \
  Conway99.TriangleForest.complementary_gram_entry \
  Conway99.TriangleForest.det_complementary_eq_componentQuotient \
  Conway99.TriangleForest.det_edgeGramInt_rel \
  Conway99.TriangleForest.crossEdges_diag_ge \
  Conway99.TriangleForest.component_spectral_bounds \
  Conway99.TriangleForest.component_partition_arithmetic > /tmp/triangle_forest.export
lake env "$(lean --print-prefix)/bin/leanchecker-paranoid" --from-export /tmp/triangle_forest.export
lake check --from-export /tmp/triangle_forest.export --paranoid
```

