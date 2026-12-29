# Binary triangle basis parity

The target remains [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf), with the same locked setting as in [Reversal on the 3-eigenspace](plane_transfer.md). Existence of an $\operatorname{srg}(99,14,1,2)$ remains open. The theorems below are unconditional structural parity laws proved purely by symbolic algebra, with no automorphism hypothesis and no exhaustive search or enumeration.

## Definitions and statement

Let $G$ be a finite simple graph with `G.IsSRGWith 99 14 1 2`, let $A$ be its adjacency matrix over $\mathbb{F}_2$, and let $T = \mathrm{Face}(G)$ be its 231 triangles (`FaceWeights.face_count`). Over $\mathbb{F}_2$,
$$
  A^2 = A
$$
([`binaryAdj_sq`](../lean/Conway99/BinaryImage.lean)). Put $E_2 = \operatorname{im} A \subseteq \mathbb{F}_2^{99}$ (`binaryImage G`). Choose an ordering $(x,y,z)$ of the vertices of each triangle $L \in T$ (`c : Corners G`, unconditionally nonempty by `corners_exist`), and put
$$
  B_L = [e_x + e_z,\ e_y + e_z] \in M_{99 \times 2}(\mathbb{F}_2), \qquad
  J = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix} \in M_{2 \times 2}(\mathbb{F}_2).
$$
Call $U \subseteq T$ a *binary triangle basis* (`IsBinaryTriangleBasis c U`) when $|U| = 27$ and the 54 columns of $A B_L$ ($L \in U$) are $\mathbb{F}_2$-linearly independent and span $E_2$. Both membership and the set of binary triangle bases are invariant under the choice of vertex ordering `c` ([`isBinaryTriangleBasis_congr_corners`](../lean/Conway99/BasisParity.lean), [`binaryTriangleBases_congr_corners`](../lean/Conway99/BasisParity.lean)). Write $N$, $N(L)$, and $N(L, M)$ for the cardinalities of `binaryTriangleBases c`, `singleTriangleBases c L`, and `pairTriangleBases c L M`.

The combined theorem [`binary_basis_parity_theorem`](../lean/Conway99/BinaryBases.lean) and its component results prove:

1. **Dimension of $E_2$.**
   $$
     \dim_{\mathbb{F}_2} E_2 = 54
   $$
   ([`finrank_binaryImage`](../lean/Conway99/BinaryImage.lean)).
2. **Total parity.** $N$ is odd:
   $$
     N \equiv 1 \pmod 2
   $$
   ([`odd_card_binaryTriangleBases`](../lean/Conway99/BasisParity.lean)).
3. **Single-triangle inclusion parity.** For every triangle $L \in T$, $N(L)$ is odd:
   $$
     N(L) \equiv 1 \pmod 2
   $$
   ([`odd_card_singleTriangleBases`](../lean/Conway99/BasisParity.lean)).
4. **Algebraic pair inclusion parity.** For any distinct triangles $L \neq M$,
   $$
     N(L, M) \equiv 1 + \det(B_L^\top A B_M) \pmod 2
   $$
   ([`card_pairTriangleBases_mod_two`](../lean/Conway99/BasisParity.lean)). Equivalently, $N(L, M)$ is odd iff $\det(B_L^\top A B_M) = 0$, and even iff $\det(B_L^\top A B_M) = 1$ ([`odd_card_pairTriangleBases_iff`](../lean/Conway99/BasisParity.lean), [`even_card_pairTriangleBases_iff`](../lean/Conway99/BasisParity.lean)).
5. **Graph-theoretic pair criterion.** Since $\lambda = 1$, distinct triangles $L \neq M$ satisfy either $|L \cap M| = 1$ or $L \cap M = \emptyset$, and in the disjoint case the cross-edge set `crossEdges G L M` $= \{(u,v) \in L \times M : u \sim v\}$ has cardinality $e(L,M) \in \{0,1,2,3\}$ ([`inter_or_disjoint_of_ne`](../lean/Conway99/PairInteraction.lean), [`card_crossEdges_le_three_of_disjoint`](../lean/Conway99/PairInteraction.lean)). The exact classification is:

| Relation between $L \neq M$ | $B_L^\top A B_M$ | $\det(B_L^\top A B_M)$ | $N(L,M) \bmod 2$ | Lean theorem |
| --- | --- | --- | --- | --- |
| $|L \cap M| = 1$ | $= 0$ (rank 0) | $0$ | $1$ (odd) | [`interaction_eq_zero_of_inter`](../lean/Conway99/PairInteraction.lean), [`odd_card_pairTriangleBases_iff_graph`](../lean/Conway99/PairInteraction.lean) |
| $L \cap M = \emptyset,\ e(L,M) = 0$ | $= 0$ (rank 0) | $0$ | $1$ (odd) | [`interaction_eq_zero_of_disjoint_zero`](../lean/Conway99/PairInteraction.lean), [`odd_card_pairTriangleBases_iff_graph`](../lean/Conway99/PairInteraction.lean) |
| $L \cap M = \emptyset,\ e(L,M) = 1$ | $\neq 0$ (rank 1) | $0$ | $1$ (odd) | [`interaction_ne_zero_of_disjoint_one`](../lean/Conway99/PairInteraction.lean), [`odd_card_pairTriangleBases_iff_graph`](../lean/Conway99/PairInteraction.lean) |
| $L \cap M = \emptyset,\ e(L,M) \in \{2,3\}$ | invertible (rank 2) | $1$ | $0$ (even) | [`interaction_det_eq_one_iff_graph`](../lean/Conway99/PairInteraction.lean), [`even_card_pairTriangleBases_iff_graph`](../lean/Conway99/PairInteraction.lean) |

In particular, for all $L \neq M$:
- $N(L, M)$ is odd iff $|L \cap M| = 1$ or ($L \cap M = \emptyset$ and $e(L, M) \le 1$) ([`odd_card_pairTriangleBases_iff_graph`](../lean/Conway99/PairInteraction.lean)).
- $N(L, M)$ is even iff $L \cap M = \emptyset$ and $e(L, M) \ge 2$, equivalently `linked L M`, equivalently there are at least $2$ edges between $L \setminus M$ and $M \setminus L$ ([`even_card_pairTriangleBases_iff_graph`](../lean/Conway99/PairInteraction.lean), [`even_card_pairTriangleBases_iff_linked`](../lean/Conway99/PairInteraction.lean), [`even_card_pairTriangleBases_iff_sdiff_crossEdges`](../lean/Conway99/PairInteraction.lean)).

6. **Rational lifting to the 3-eigenspace.** Let $E_{\mathbb{Q}} = \ker_{\mathbb{Q}}(A - 3I)$ (`rationalThreeEigenspace G`), $R = 11 A + 44 I - 2 J_{99}$ (`liftThree G`), $P_{\mathbb{Q}} = \frac{1}{77} R$ (`rationalProjection G`), and $D_L = [e_x - e_z,\ e_y - e_z]$ (`c.directions L`). Then $\dim_{\mathbb{Q}} E_{\mathbb{Q}} = 54$ ([`finrank_rationalThreeEigenspace`](../lean/Conway99/BinaryBases.lean)), and for any $U \subseteq T$ with $|U| = 27$,
   $$
     U \text{ is a binary triangle basis} \iff \det\!\left(\big(D_L^\top R D_M\big)_{L,M \in U}\right) \text{ is odd}
   $$
   ([`isBinaryTriangleBasis_iff_odd_integralGram_det`](../lean/Conway99/BinaryBases.lean)). Because $P_{\mathbb{Q}}^2 = P_{\mathbb{Q}} = P_{\mathbb{Q}}^\top$ and $77$ is odd, every binary triangle basis $U$ lifts to a 54-vector rational basis $\{P_{\mathbb{Q}} D_L : L \in U\}$ of $E_{\mathbb{Q}}$ ([`isRationalTriangleBasis_of_isBinaryTriangleBasis`](../lean/Conway99/BinaryBases.lean)), giving unconditional existence of rational projected triangle bases overall, containing any given $L$, and containing any unlinked pair $L \neq M$ ([`exists_rationalTriangleBasis`](../lean/Conway99/BinaryBases.lean), [`exists_rationalTriangleBasis_mem`](../lean/Conway99/BinaryBases.lean), [`exists_rationalTriangleBasis_pair`](../lean/Conway99/BinaryBases.lean)).

## Symbolic proof outline

1. **Integral factorization and alternating form on $E_2$ ([`BinaryImage.lean`](../lean/Conway99/BinaryImage.lean)).**
   The integral projection multiple $R = 11 A + 44 I - 2 J_{99}$ satisfies $R^2 = 77 R$ (`lift_square`) and $\operatorname{tr}(R) = 99 \cdot 42 = 77 \cdot 54$. Applying [`exists_kernel_basis`](../lean/Conway99/KernelBasis.lean) yields integer matrices $B \in M_{99 \times 54}(\mathbb{Z})$ and $X \in M_{54 \times 99}(\mathbb{Z})$ with $R = B X$ and $X B = 77 I_{54}$. Reducing modulo $2$ (using $R \equiv A \pmod 2$ and $77 \equiv 1 \pmod 2$) gives a binary frame $B_2 X_2 = A$, $X_2 B_2 = I_{54}$, proving $\dim_{\mathbb{F}_2} E_2 = 54$ directly. Since every edge belongs to a unique triangle (`FaceWeights`), summing $B_L J B_L^\top$ over $L \in T$ gives $\sum_L B_L J B_L^\top = A$ and hence $\sum_L (A B_L) J (A B_L)^\top = A$ ([`Corners.sum_binaryBlock_form`](../lean/Conway99/BinaryImage.lean), [`Corners.sum_projected_binaryBlock_form`](../lean/Conway99/BinaryImage.lean)). On $E_2$, the dot product is alternating ($u \cdot u = 0$) and nondegenerate ([`dotProduct_self_eq_zero_of_mem_binaryImage`](../lean/Conway99/BinaryImage.lean), [`binaryImage_form_nondegenerate`](../lean/Conway99/BinaryImage.lean)), represented in $B_2$-coordinates by $\Omega = B_2^\top B_2$ with explicit inverse $\Psi = X_2 X_2^\top$ ($\Omega \Psi = I_{54}$, $\det \Omega = \det \Psi = 1$). Also $B_L^\top A B_L = J$ for every triangle $L$ ([`Corners.binaryBlock_interaction_self`](../lean/Conway99/BinaryImage.lean)).

2. **Cauchy–Binet parity reduction ([`CauchyBinet.lean`](../lean/Conway99/CauchyBinet.lean), [`BasisParity.lean`](../lean/Conway99/BasisParity.lean)).**
   In coordinates $C_L = X_2 B_L \in M_{54 \times 2}(\mathbb{F}_2)$, the frame identity becomes $\sum_{L \in T} C_L J C_L^\top = \Psi$. For any subset $S \subseteq T$, expanding $\det\!\left(\sum_{L \in S} C_L J C_L^\top\right)$ by rectangular Cauchy–Binet (`det_mul_rectangular`) sums over 54-element subsets $I \subseteq S \times \{0,1\}$. Pairing any $I$ that splits some triangle block $L$ (taking one of $(L,0),(L,1)$ and not the other) via the involution flipping $(L,0) \leftrightarrow (L,1)$ on the smallest split block cancels all split terms modulo $2$ ([`det_sum_binary_blocks`](../lean/Conway99/CauchyBinet.lean)). Only complete 27-triangle selections survive, yielding the master parity identity
   $$
     \det\!\left(\sum_{L \in S} C_L J C_L^\top\right) = \big|\{U \subseteq S : U \text{ is a binary triangle basis}\}\big| \bmod 2
   $$
   ([`card_bases_subset_zmod2`](../lean/Conway99/BasisParity.lean)).

3. **Total, single, and pair determinant updates ([`BasisParity.lean`](../lean/Conway99/BasisParity.lean)).**
   - Setting $S = T$ gives $N \equiv \det(\Psi) = 1 \pmod 2$.
   - Setting $S = T \setminus \{L\}$ gives $N - N(L) \equiv \det(\Psi + C_L J C_L^\top) = \det(\Psi)\det(I_2 + J C_L^\top \Omega C_L) \pmod 2$. Since $C_L^\top \Omega C_L = B_L^\top A B_L = J$ and $J^2 = I_2$, we get $I_2 + J^2 = 0$, so $\det(\Psi + C_L J C_L^\top) = 0$ and $N(L) \equiv N \equiv 1 \pmod 2$.
   - Setting $S = T \setminus \{L, M\}$ for $L \neq M$ and applying inclusion–exclusion modulo $2$,
     $$
       N(L, M) \equiv N + (N - N(L)) + (N - N(M)) + \big|\{U \subseteq T \setminus \{L, M\}\}\big| \equiv 1 + \det(\Psi + C_L J C_L^\top + C_M J C_M^\top) \pmod 2.
     $$
     Writing $K = B_L^\top A B_M = C_L^\top \Omega C_M$, the rank-4 Sylvester determinant identity reduces the $54 \times 54$ determinant to a $4 \times 4$ off-diagonal block determinant:
     $$
       \det(\Psi + C_L J C_L^\top + C_M J C_M^\top) = \det\begin{pmatrix} 0 & J K \\ J K^\top & 0 \end{pmatrix} = (\det K)^2 = \det K \in \mathbb{F}_2.
     $$
     Hence $N(L, M) \equiv 1 + \det(B_L^\top A B_M) \pmod 2$.

4. **Graph-theoretic translation ([`PairInteraction.lean`](../lean/Conway99/PairInteraction.lean)).**
   Reducing [`Corners.area`](../lean/Conway99/TriangleArea.lean) modulo $2$ identifies $\det(B_L^\top A B_M)$ with the parity of `c.area M (A D_L)`, which by [`Corners.ExteriorRows.area_link`](../lean/Conway99/LinkedArea.lean) equals $1$ iff `linked L M`. Using $\lambda = 1$ (`same_face`, `lone_contact`, `contacts_link`), `linked L M` is equivalent to $L \cap M = \emptyset$ and $e(L, M) \ge 2$ (and also to at least $2$ edges between $L \setminus M$ and $M \setminus L$). The exterior-row values of $A D_L$ modulo $2$ further classify $B_L^\top A B_M$ completely across the rank-0 ($|L \cap M| = 1$ or $e = 0$) and rank-1 ($e = 1$) cases.

5. **Rational lifting ([`BinaryBases.lean`](../lean/Conway99/BinaryBases.lean)).**
   Over $\mathbb{F}_2$, $U$ ($|U| = 27$) is a binary triangle basis iff $\det\big((B_L^\top A B_M)_{L,M \in U}\big) = 1$ ([`isBinaryTriangleBasis_iff_gram_det`](../lean/Conway99/BasisParity.lean)), which is the mod-$2$ reduction of the integer Gram determinant $\det\big((D_L^\top R D_M)_{L,M \in U}\big)$. Since the rational Gram matrix of $\{P_{\mathbb{Q}} D_L : L \in U\}$ is $77^{-1}$ times this integer matrix, an odd determinant forces a nonzero rational Gram determinant, hence linear independence of all 54 projected columns inside the 54-dimensional 3-eigenspace $E_{\mathbb{Q}}$.

## Modules

- [`CauchyBinet.lean`](../lean/Conway99/CauchyBinet.lean): general rectangular Cauchy–Binet, mod-$2$ paired-block determinant expansion `det_sum_binary_blocks`, and off-diagonal block determinant over $\mathbb{F}_2$.
- [`BinaryImage.lean`](../lean/Conway99/BinaryImage.lean): $E_2 = \operatorname{im} A$, triangle blocks $B_L$, frame sums, alternating nondegeneracy on $E_2$, `finrank_binaryImage`, and `IsBinaryTriangleBasis`.
- [`BasisParity.lean`](../lean/Conway99/BasisParity.lean): binary frame $(\Omega, \Psi)$, master subset parity identity, total/single/pair algebraic parity theorems, Gram criterion, and corner-order invariance.
- [`PairInteraction.lean`](../lean/Conway99/PairInteraction.lean): cross-edge structure, complete rank/determinant classification of $B_L^\top A B_M$, and graph-theoretic pair parity theorems.
- [`BinaryBases.lean`](../lean/Conway99/BinaryBases.lean): rational 3-eigenspace projection, integral/rational Gram lift, existence corollaries, and unified `binary_basis_parity_theorem`.

## Verification

All five modules compile cleanly with `-DwarningAsError=true` and are imported by [`Conway99.lean`](../lean/Conway99.lean). An independent statement auditor translated all definitions and theorem signatures back to mathematical English quantifier by quantifier without inspecting the proofs and confirmed exact agreement with the specification. All 39 audited theorem roots use only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and the joint kernel export was accepted by `leanchecker-paranoid`.

```sh
lake build +Conway99.BinaryBases
for f in CauchyBinet BinaryImage BasisParity PairInteraction BinaryBases; do
  lake env lean -DwarningAsError=true "conjectures/partial/conway-99-graph/lean/Conway99/$f.lean"
done
ROOTS="
Conway99.Transport.det_sum_binary_blocks
Conway99.Transport.binaryAdj_sq
Conway99.Transport.Corners.sum_binaryBlock_form
Conway99.Transport.Corners.sum_projected_binaryBlock_form
Conway99.Transport.Corners.binaryBlock_interaction_self
Conway99.Transport.dotProduct_self_eq_zero_of_mem_binaryImage
Conway99.Transport.binaryImage_form_nondegenerate
Conway99.Transport.finrank_binaryImage
Conway99.Transport.isBinaryTriangleBasis_iff_exists_basis
Conway99.Transport.isBinaryTriangleBasis_iff_gram_det
Conway99.Transport.isBinaryTriangleBasis_congr_corners
Conway99.Transport.binaryTriangleBases_congr_corners
Conway99.Transport.odd_card_binaryTriangleBases
Conway99.Transport.odd_card_singleTriangleBases
Conway99.Transport.card_pairTriangleBases_mod_two
Conway99.Transport.odd_card_pairTriangleBases_iff
Conway99.Transport.even_card_pairTriangleBases_iff
Conway99.Transport.inter_card_le_one_of_ne
Conway99.Transport.inter_or_disjoint_of_ne
Conway99.Transport.card_crossEdges_le_three_of_disjoint
Conway99.Transport.linked_iff_disjoint_and_two_le_crossEdges
Conway99.Transport.linked_iff_two_le_sdiff_crossEdges
Conway99.Transport.interaction_det_eq_one_iff_linked
Conway99.Transport.interaction_det_eq_one_iff_graph
Conway99.Transport.interaction_det_eq_zero_iff_graph
Conway99.Transport.interaction_eq_zero_of_inter
Conway99.Transport.interaction_eq_zero_of_disjoint_zero
Conway99.Transport.interaction_ne_zero_of_disjoint_one
Conway99.Transport.odd_card_pairTriangleBases_iff_graph
Conway99.Transport.even_card_pairTriangleBases_iff_graph
Conway99.Transport.even_card_pairTriangleBases_iff_linked
Conway99.Transport.even_card_pairTriangleBases_iff_sdiff_crossEdges
Conway99.Transport.finrank_rationalThreeEigenspace
Conway99.Transport.isBinaryTriangleBasis_iff_odd_integralGram_det
Conway99.Transport.isRationalTriangleBasis_of_isBinaryTriangleBasis
Conway99.Transport.exists_rationalTriangleBasis
Conway99.Transport.exists_rationalTriangleBasis_mem
Conway99.Transport.exists_rationalTriangleBasis_pair
Conway99.Transport.binary_basis_parity_theorem
"
{ echo "import Conway99.BinaryBases"; for r in $ROOTS; do echo "#print axioms $r"; done; } | lake env lean --stdin > /tmp/binary_bases_axioms.txt
uv run python scripts/audit.py list /tmp/binary_bases_axioms.txt $ROOTS
lake env "$(lean --print-prefix)/bin/leanexport" Conway99.BinaryBases -- $ROOTS > /tmp/binary_bases.export
uv run python scripts/audit.py export /tmp/binary_bases.export $ROOTS
lake env leanchecker-paranoid --from-export /tmp/binary_bases.export
```
