# Dimension of transferred triangle planes

The target is [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf), using the integral plane-transfer construction in [plane transfer](plane_transfer.md) and [TriangleFrame](../lean/Conway99/TriangleFrame.lean). The following gives an unconditional lower bound on the rank of the transferred triangle planes over $\mathbb{F}_2$ and $\mathbb{Q}$, with no hypothesis on automorphisms, no common orientation, no source-plane independence, and no configuration enumeration.

## Statement

Let $G$ be any $\operatorname{srg}(99,14,1,2)$ (`G.IsSRGWith 99 14 1 2`) with any ordering of triangle vertices `c : Corners G` (which exists unconditionally by [corners_exist](../lean/Conway99/FaceWeights.lean)). Let $U$ be any set of at least $27$ distinct triangles of $G$, and independently choose an orientation $s_L \subseteq \operatorname{Face}(G)$ for each $L \in U$. Concatenate the two-column integral transfer matrices $Y(s_L, L)$ and crossing-response matrices $H(s_L, L) X(s_L, L)$ of [PlaneImage](../lean/Conway99/PlaneImage.lean) and [SingularPlane](../lean/Conway99/SingularPlane.lean) into the $99 \times 2|U|$ integer matrices
$$
  Y_U = [Y(s_L, L)]_{L \in U},\qquad
  C_U = [H(s_L, L) X(s_L, L)]_{L \in U},
$$
defined in [Corners.transferBlock](../lean/Conway99/TransferDimension.lean#L21) and [Corners.crossingBlock](../lean/Conway99/TransferDimension.lean#L25). Then:

* $\operatorname{rank}_{\mathbb{F}_2}(Y_U \bmod 2) \ge 12$. See [Corners.transfer_binary_rank](../lean/Conway99/TransferDimension.lean#L387).
* $\operatorname{rank}_{\mathbb{Q}}(Y_U) \ge 12$. See [Corners.transfer_rational_rank](../lean/Conway99/TransferDimension.lean#L397).
* $\operatorname{rank}_{\mathbb{Q}}(C_U) \ge 12$. See [Corners.crossing_rational_rank](../lean/Conway99/TransferDimension.lean#L402).

This unconditionally establishes and strengthens the target bound $\operatorname{rank}_{\mathbb{Q}} Y_U \ge 11$.

## Reduction modulo two and component span

By [Corners.transfer_parity](../lean/Conway99/PlaneImage.lean), for every orientation $s$ and triangle $L$,
$$
  Y(s, L) \equiv (A - I) B_L \equiv (A + I) B_L \pmod 2,
$$
where $B_L = [e_{x(L)} - e_{z(L)},\ e_{y(L)} - e_{z(L)}]$. The right-hand side is independent of $s$. Thus the column space $W \subseteq \mathbb{F}_2^{99}$ of $Y_U \bmod 2$ contains $T(e_x + e_y)$ for every edge $xy$ of every triangle $L \in U$, where $T = A + I$ (`binaryOp G`). See [Corners.transferBlock_face_pair](../lean/Conway99/TransferDimension.lean#L90).

Pass to a $27$-triangle subset $U' \subseteq U$ (taking a column submatrix does not increase rank). Let $H_U$ ([subGraph](../lean/Conway99/TriangleComponents.lean#L14)) be the graph formed by the edges of triangles in $U'$, let $V_U = \bigcup_{L \in U'} L$ ([vertexUnion](../lean/Conway99/TriangleComponents.lean#L19)) have size $n = |V_U|$, and let $\mathcal{K} = \operatorname{comps}(U')$ be the connected components of $H_U$ on $V_U$, with $k = |\mathcal{K}|$.

Telescoping along walks in $H_U$ shows $T\mathbf{1}_P \in W$ for every $2$-subset $P$ contained in a single component $K \in \mathcal{K}$ (`pairsIn`, [Corners.transferBlock_pairs_mem](../lean/Conway99/TransferDimension.lean#L144)). Adding two disjoint pairs yields $T\mathbf{1}_Q \in W$ for every $4$-subset $Q$ that either lies in one component (`quadsSame`) or splits $2 + 2$ across two distinct components (`quadsSplit`, forming `quads`, [Corners.transferBlock_quads_mem](../lean/Conway99/TransferDimension.lean#L159)).

Each component $K$ of size $s_K$ containing $t_K$ triangles satisfies $s_K \le 2 t_K + 1$ ([comp_card_le_two_mul_faces_add_one](../lean/Conway99/TriangleComponents.lean#L547)), so summing over $\mathcal{K}$ gives $n - k \le 2|U'| = 54$. Since distinct triangles share at most one vertex ([face_inter_le_one](../lean/Conway99/TriangleComponents.lean#L508)) and $\lambda = 1, \mu = 2$ rule out three triangles on six vertices ([no_three_triangles_on_six](../lean/Conway99/TriangleComponents.lean#L617)), every component satisfies $s_K \ge 3$ and $s_K \notin \{4, 6\}$ ([comp_card_ne_four](../lean/Conway99/TriangleComponents.lean#L610), [comp_card_ne_six](../lean/Conway99/TriangleComponents.lean#L668)).

## Small-support separation and weight-four fibers

In [BinarySupport](../lean/Conway99/BinarySupport.lean), let $S \subseteq V$ satisfy $T\mathbf{1}_S = 0$ over $\mathbb{F}_2$. Then the neighborhood count $h_S(v) = |N(v) \cap S|$ is odd for $v \in S$ and even for $v \notin S$. Using $a^2 \ge 4a - 3$ for odd $a$ and $a^2 \ge 2a$ for even $a$ inside the SRG second-moment identity $\sum_v h_S(v)^2 = 12|S| + 2|S|^2 - \operatorname{mass}(S, S)$ gives
$$
  |S|(2|S| - 13) \ge 3\operatorname{mass}(S, S) \ge 3|S|
$$
([ker_moment_ineq](../lean/Conway99/BinarySupport.lean#L88)), so any nonempty $S$ in $\ker T$ has $|S| \ge 8$ ([ker_weight_ge_eight](../lean/Conway99/BinarySupport.lean#L117)). At equality $|S| = 8$, $S$ induces a $1$-regular matching ($h_S(x) = 1$ for $x \in S$) and every $y \notin S$ has $h_S(y) \in \{0, 2\}$ ([ker_weight_eight_structure](../lean/Conway99/BinarySupport.lean#L123)).

Consequently:

* Any two distinct subsets $A, B$ of size $\le 4$ with $T\mathbf{1}_A = T\mathbf{1}_B$ satisfy $|A| = |B| = 4$, $A \cap B = \emptyset$, and $h_{A \cup B}(x) = 1$ for every $x \in A \cup B$ ([weight_le_four_collision](../lean/Conway99/BinarySupport.lean#L166)). In particular, $\{0\}$, `pairsIn`, and `quads` have pairwise disjoint images, $T$ is injective on `pairsIn`, and every $4$-set $Q$ containing a vertex with $h_Q(x) \ge 2$ (`quadsInj`) lies in a singleton fiber of $T$.
* Every $T$-fiber of $4$-sets has cardinality at most $4$ ([fiber_card_ne_five](../lean/Conway99/BinarySupport.lean#L227), [fiber_card_le_four](../lean/Conway99/BinarySupport.lean#L954)). Five distinct $4$-sets with the same $T$-image would be pairwise disjoint with every pairwise union inducing a $1$-regular matching, forming a $20$-vertex $4$-regular induced subgraph whose triangles and common-neighbor counts contradict $\lambda = 1$ and $\mu = 2$.

The analogous moment argument for the mod-$2$ adjacency operator $A$ (`adjOp G`) in [DualSupport](../lean/Conway99/DualSupport.lean) shows that $\ker_{\mathbb{F}_2}(A)$ has minimum nonzero weight $\ge 8$ ([adj_ker_weight_ge_eight](../lean/Conway99/DualSupport.lean#L102)), weight-$8$ kernel vectors are cocliques with exterior degrees in $\{0, 2\}$ ([adj_ker_weight_eight_structure](../lean/Conway99/DualSupport.lean#L109)), and $A$-fibers of $4$-sets have size at most $4$ ([adj_fiber_card_le_four](../lean/Conway99/DualSupport.lean#L184)).

## Dual regime ($n - k \ge 53$)

Over $\mathbb{Q}$, the matrix $P = \frac{1}{77} R$ satisfies $P^2 = P$ and $\operatorname{tr}(P) = \frac{99 \cdot 42}{77} = 54$, so $\operatorname{rank}_{\mathbb{Q}}(R) = 54$ by [trace_eq_rank_of_idempotent](../lean/Conway99/ModularRank.lean#L99). Since $R \equiv A \pmod 2$, the modular minor bound [rank_zmod_le_rank_rat](../lean/Conway99/ModularRank.lean#L76) yields $\operatorname{rank}_{\mathbb{F}_2}(A) \le 54$ ([adjOp_rank_le_54](../lean/Conway99/DualSupport.lean#L45)).

Let $E_U \subseteq \mathbb{F}_2^{99}$ (`constOnFaces U`) be the subspace of functions constant on each component $K \in \mathcal{K}$, which has dimension $99 - (n - k)$ ([constOnFaces_finrank](../lean/Conway99/DualSupport.lean#L361)), and let $\psi = A|_{E_U}$. Since $A(A + I) = 0$ over $\mathbb{F}_2$ and $(A + I)^T = A + I$, pairing $W$ against $E_U$ gives
$$
  \dim(\operatorname{im}\psi) + (n - k) \le \dim W + 54
$$
([dual_dim_ineq](../lean/Conway99/DualSupport.lean#L415)). Applying separation and the weight-$4$ fiber bound for $A$ to indicators in $E_U$ built from the $r = 99 - n$ vertices outside $V_U$ and the $c_3$ components of size $3$ gives
$$
  4\left(1 + r + \binom{r}{2} + \binom{r}{3} + c_3 + c_3 r\right) + \binom{r}{4}
  \le 4 \cdot 2^{\dim(\operatorname{im}\psi)}
$$
([dual_range_count](../lean/Conway99/DualSupport.lean#L495)). When $n - k = 54$ we have $r \ge 18$ (and $r = 18$ forces $c_3 = 27$), yielding $\dim(\operatorname{im}\psi) \ge 12$. When $n - k = 53$ we have $r \ge 19$ (and $19 \le r \le 22$ forces enough $3$-vertex components), yielding $\dim(\operatorname{im}\psi) \ge 13$. In both cases $\dim W \ge 12$ ([dual_rank_ge_twelve](../lean/Conway99/DualSupport.lean#L774)).

## Primal regime ($n - k \le 52$)

When $n - k \le 52$, the fiber bound on $T$ yields
$$
  4 + 4|\mathrm{pairsIn}(U')| + |\mathrm{quads}(U')| + 3|\mathrm{quadsInj}(U')|
  \le 4|W| = 4 \cdot 2^{\dim W}.
$$
In [ComponentDensity](../lean/Conway99/ComponentDensity.lean), we bound the left-hand side strictly above $8192 = 4 \cdot 2^{11}$ by combining three structural estimates:

1. **Internal injective quads** ([internal_inj_lower](../lean/Conway99/ComponentDensity.lean#L113)): within each component $K$, vertices of triangle degree $d$ generate injective internal $4$-sets bounded via the degree second moment ([facesIn_degree_moment](../lean/Conway99/TriangleComponents.lean#L675)) and the $K_4$-free edge cap of $4$ on any $4$-vertex set ([edges_in_four_le_four](../lean/Conway99/ComponentDensity.lean#L56)).
2. **Cross-component injective quads** ([weighted_cross_inj_core](../lean/Conway99/ComponentDensity.lean#L361)): every graph edge between distinct components $K_1, K_2$ produces injective $2 + 2$ quads weighted by $(s_{K_1} - 3)$ and $(s_{K_2} - 3)$, plus an extra contribution `extraSum` at a chosen component $K_0$.
3. **Outside variance bound on cross edges** ([deltaOut_upper](../lean/Conway99/ComponentDensity.lean#L1102), [crossOut_lower_k](../lean/Conway99/ComponentDensity.lean#L1177)): bounding edges from $K$ to $V \setminus V_U$ using the SRG second moment of $h_K$ on $V \setminus V_U$ forces a lower bound on edges from $K$ to $V_U \setminus K$.

Combining these estimates in [master_lower_bound](../lean/Conway99/ComponentDensity.lean#L1384) and checking five structural regimes for the largest component sizes ($s_1 \ge 17$; $10 \le s_1 \le 16$; two components of size $\ge 8$; a unique component of size $9$ with $t_1 = 6$; a unique component of size $9$ with $t_1 = 5$ or all components of size $\le 8$) proves
$$
  8192 < 4 + 4|\mathrm{pairsIn}(U')| + |\mathrm{quads}(U')| + 3|\mathrm{quadsInj}(U')|
$$
([primal_count_bound_twelve](../lean/Conway99/ComponentDensity.lean#L1407)). Therefore $|W| > 2048$ and $\dim W \ge 12$.

## Lift to rational rank and crossing block

In [ModularRank](../lean/Conway99/ModularRank.lean), any matrix $M$ over $\mathbb{Z}$ whose reduction modulo a prime $p$ has rank $r$ has an $r \times r$ submatrix with nonzero determinant modulo $p$ ([exists_square_det_ne_zero](../lean/Conway99/ModularRank.lean#L14)). That submatrix has nonzero integer and hence nonzero rational determinant, giving $\operatorname{rank}_{\mathbb{F}_p}(M \bmod p) \le \operatorname{rank}_{\mathbb{Q}}(M)$ ([rank_zmod_le_rank_rat](../lean/Conway99/ModularRank.lean#L76)). Applied to $Y_U$ at $p = 2$, this yields $\operatorname{rank}_{\mathbb{Q}}(Y_U) \ge 12$ ([Corners.transfer_rational_rank](../lean/Conway99/TransferDimension.lean#L397)).

By [Corners.hinge_action](../lean/Conway99/PlaneImage.lean) and [Corners.odd_pivot](../lean/Conway99/PlaneParity.lean), each block obeys $77 H(s_L, L) X(s_L, L) = a(s_L, L) Y(s_L, L)$ with $a(s_L, L)$ odd and hence nonzero. Writing $Y_U = C_U D^{-1}$ for the diagonal rational matrix with entries $77 / a(s_L, L)$ gives $\operatorname{rank}_{\mathbb{Q}}(C_U) \ge \operatorname{rank}_{\mathbb{Q}}(Y_U) \ge 12$ ([Corners.crossing_rational_rank](../lean/Conway99/TransferDimension.lean#L402)).

## Scope

The bound holds for arbitrary independently chosen orientations per triangle, so it applies directly to collections of singular crossing planes from distinct orientations. Conway's 99-graph existence problem remains open.

## Verification

A fresh agent checked the definitions and theorem statements quantifier-by-quantifier against the specification without reading the proofs. All eleven exported roots depend only on `[propext, Classical.choice, Quot.sound]`, and `leanchecker-paranoid` accepted the joint export.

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
#print axioms Conway99.Transport.adjOp_rank_le_54
#print axioms Conway99.Transport.ker_weight_ge_eight
#print axioms Conway99.Transport.adj_ker_weight_ge_eight
#print axioms Conway99.Transport.rank_zmod_le_rank_rat
#print axioms Conway99.Transport.trace_eq_rank_of_idempotent
LEAN
lake env "$(lean --print-prefix)/bin/leanexport" Conway99.TransferDimension -- \
  Conway99.Transport.Corners.transfer_binary_rank \
  Conway99.Transport.Corners.transfer_rational_rank \
  Conway99.Transport.Corners.crossing_rational_rank \
  Conway99.Transport.dual_rank_ge_twelve \
  Conway99.Transport.primal_count_bound_twelve \
  Conway99.Transport.fiber_card_le_four \
  Conway99.Transport.adjOp_rank_le_54 \
  Conway99.Transport.ker_weight_ge_eight \
  Conway99.Transport.adj_ker_weight_ge_eight \
  Conway99.Transport.rank_zmod_le_rank_rat \
  Conway99.Transport.trace_eq_rank_of_idempotent > /tmp/transfer_dimension.export
lake env "$(lean --print-prefix)/bin/leanchecker-paranoid" --from-export /tmp/transfer_dimension.export
```
